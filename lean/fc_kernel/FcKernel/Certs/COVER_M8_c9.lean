import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c1
import FcKernel.Certs.COVER_M8_c2
import FcKernel.Certs.COVER_M8_c3
import FcKernel.Certs.COVER_M8_c4
import FcKernel.Certs.COVER_M8_c5
import FcKernel.Certs.COVER_M8_c6
import FcKernel.Certs.COVER_M8_c7
import FcKernel.Certs.COVER_M8_c8

namespace FcKernel.Certs

theorem s_COVER_M8_2250 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]]) 7 :=
  have hn : isNormCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 false = [[5], [8], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 true = [[5, 6], [6, 7], [7, 8]] := rfl
  have hn1_4 : isNormCNF [[5, 6], [6, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 false = [[4], [6], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 true = [[4, 8], [6, 7], [7, 8]] := rfl
  have hr0_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 false = [[5], [7], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 true = [[4, 5], [4, 8], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[4, 5], [4, 8], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 false = [[6], [8], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 true = [[4, 5], [4, 8], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[4, 5], [4, 8], [5, 6]] = true := rfl
  have hr0_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 false = [[4], [7], [5, 6]] := rfl
  have hn0_8 : isNormCNF [[4], [7], [5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 true = [[4, 5], [5, 6], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[4, 5], [5, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2249 rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2246)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2248 rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1031)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1926 rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2248 rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1031) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1031)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2249 rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2246)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2249 rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2246)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2249 rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2246)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1926 rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1927 rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1926 rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1451)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2251 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2250

theorem s_COVER_M8_2252 : FcLB (evalCNF [[4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2251

theorem s_COVER_M8_2253 : FcLB (evalCNF [[4, 5], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1965 s_COVER_M8_2252

theorem s_COVER_M8_2254 : FcLB (evalCNF [[1], [4, 5], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2253

theorem s_COVER_M8_2255 : FcLB (evalCNF [[8], [0, 1], [1, 2], [2, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2088

theorem s_COVER_M8_2256 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2255 s_COVER_M8_1811

theorem s_COVER_M8_2257 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2256

theorem s_COVER_M8_2258 : FcLB (evalCNF [[1, 2], [2, 11], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2259 : FcLB (evalCNF [[5], [1, 2], [2, 11], [6, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2258

theorem s_COVER_M8_2260 : FcLB (evalCNF [[1, 2], [2, 11], [4, 5], [5, 6], [6, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2259 s_COVER_M8_630

theorem s_COVER_M8_2261 : FcLB (evalCNF [[1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2260

theorem s_COVER_M8_2262 : FcLB (evalCNF [[11], [0, 1], [0, 8], [1, 2]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_375

theorem s_COVER_M8_2263 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [6, 11]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2262 s_COVER_M8_2235

theorem s_COVER_M8_2264 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [5, 6], [6, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2263

theorem s_COVER_M8_2265 : FcLB (evalCNF [[4], [0, 1], [0, 8], [1, 2]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_403

theorem s_COVER_M8_2266 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2265 s_COVER_M8_1818

theorem s_COVER_M8_2267 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2266

theorem s_COVER_M8_2268 : FcLB (evalCNF [[0, 1], [0, 8], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2269 : FcLB (evalCNF [[5], [0, 1], [0, 8], [4, 8]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2268

theorem s_COVER_M8_2270 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2271 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2269 s_COVER_M8_2270

theorem s_COVER_M8_2272 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6], [6, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2271

theorem s_COVER_M8_2273 : FcLB (evalCNF [[6], [0, 1], [1, 2], [2, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1350

theorem s_COVER_M8_2274 : FcLB (evalCNF [[0, 1], [1, 2], [2, 11], [5, 6], [6, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2273 s_COVER_M8_2240

theorem s_COVER_M8_2275 : FcLB (evalCNF [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2274

theorem s_COVER_M8_2276 : FcLB (evalCNF [[6], [0, 1], [0, 8], [4, 5], [4, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2270

theorem s_COVER_M8_2277 : FcLB (evalCNF [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2276

theorem s_COVER_M8_2278 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 0 false = [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 0 true = [[1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 1 false = [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 1 true = [[0, 8], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 2 false = [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 2 true = [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 4 false = [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 4 true = [[0, 1], [0, 8], [1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 5 false = [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 5 true = [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8], [6, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8], [6, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 6 false = [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 6 true = [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8]] := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 8 false = [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn0_8 : isNormCNF [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 8 true = [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 11 false = [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 11 true = [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2261)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2261)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2261)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2239 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2261)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2277 rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2232 rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2272)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1813 rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2239 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1810 rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1856)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2277 rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2232 rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2272)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2239 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2232 rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2272)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2277 rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2239 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2239 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1813 rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1861)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2277 rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2239 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2239 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2277 rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2279 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [4, 5], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2278

theorem s_COVER_M8_2280 : FcLB (evalCNF [[1], [3, 11], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1923

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_2281 : FcLB (evalCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 0 false = [[1], [4, 5], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [4, 5], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 0 true = [[1, 2], [4, 5], [5, 6], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [4, 5], [5, 6], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 1 false = [[0], [2], [4, 5], [5, 6], [3, 4, 8], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [4, 5], [5, 6], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 1 true = [[4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 2 false = [[1], [3, 11], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hr1_2 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 2 true = [[0, 1], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 3 false = [[0, 1], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 1], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 3 true = [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 4 false = [[5], [0, 1], [1, 2], [3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [0, 1], [1, 2], [3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 4 true = [[0, 1], [1, 2], [5, 6], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 2], [5, 6], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 5 false = [[4], [6], [0, 1], [1, 2], [0, 7, 8], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 1], [1, 2], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 5 true = [[0, 1], [1, 2], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [1, 2], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 6 false = [[5], [0, 1], [1, 2], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 1], [1, 2], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 6 true = [[0, 1], [1, 2], [4, 5], [0, 7, 8], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [1, 2], [4, 5], [0, 7, 8], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 7 false = [[0, 1], [0, 8], [1, 2], [4, 5], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_7 : isNormCNF [[0, 1], [0, 8], [1, 2], [4, 5], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 7 true = [[0, 1], [1, 2], [4, 5], [5, 6], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [4, 5], [5, 6], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 8 false = [[0, 1], [0, 7], [1, 2], [3, 4], [4, 5], [5, 6], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 1], [0, 7], [1, 2], [3, 4], [4, 5], [5, 6], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 8 true = [[0, 1], [1, 2], [4, 5], [5, 6], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [4, 5], [5, 6], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 11 false = [[0, 1], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]] := rfl
  have hn0_11 : isNormCNF [[0, 1], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 11 true = [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2200) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2200)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2198) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2198)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2200) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2200) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2200)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2245) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2245) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2200) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2200)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2227) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2227) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2200)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2200)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2198) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2198)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km4 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1924)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2229) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1924) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1924)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1924) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2230) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1924) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1924)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2245) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2245) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km3 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1924) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1924) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1924)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2227) (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2227) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2227) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1924)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1924)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2198) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2198) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2198) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2198) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2198) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2198) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2280) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2198) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2198)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km3 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2245) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2227) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2244)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2244) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km4 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2229) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2229)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2245) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2245) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2229) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2229)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2227) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2227) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2229)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2229)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2245) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2245) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km3 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2230) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2230) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2230)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2227) (fg_km4 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2227) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2227) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2230)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km4 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2230)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2245) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2245) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2196) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2245) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2245) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2196) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2245) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2227) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2227) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2227)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2227) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2282 : FcLB (evalCNF [[1, 2], [4, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1850

theorem s_COVER_M8_2283 : FcLB (evalCNF [[6], [1, 2], [4, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 13 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2282

theorem s_COVER_M8_2284 : FcLB (evalCNF [[3, 11], [5, 6], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2079

theorem s_COVER_M8_2285 : FcLB (evalCNF [[1], [3, 11], [5, 6], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2284

theorem s_COVER_M8_2286 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]]) 7 :=
  have hn : isNormCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 false = [[5], [8], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 true = [[5, 6], [6, 7], [7, 8]] := rfl
  have hn1_4 : isNormCNF [[5, 6], [6, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 false = [[4], [6], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 true = [[4, 8], [6, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[4, 8], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 false = [[5], [7], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 true = [[4, 5], [4, 8], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[4, 5], [4, 8], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 false = [[6], [8], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 true = [[4, 5], [4, 8], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[4, 5], [4, 8], [5, 6]] = true := rfl
  have hr0_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 false = [[4], [7], [5, 6]] := rfl
  have hn0_8 : isNormCNF [[4], [7], [5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 true = [[4, 5], [5, 6], [6, 7]] := rfl
  cnf_first_gate (vs := [4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1459 rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1050)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1457 rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1459 rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1050)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1458 rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1457 rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1454 rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1450)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1458 rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1457 rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1448)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1458 rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1458 rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2287 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2286

theorem s_COVER_M8_2288 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [0, 7, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2287

theorem s_COVER_M8_2289 : FcLB (evalCNF [[4, 8], [5, 6], [0, 7, 8], [4, 5, 9], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2288

theorem s_COVER_M8_2290 : FcLB (evalCNF [[2, 11], [4, 8], [5, 6], [0, 7, 8], [4, 5, 9], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2289

theorem s_COVER_M8_2291 : FcLB (evalCNF [[4, 8], [5, 6], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2292 : FcLB (evalCNF [[5], [1, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1433

theorem s_COVER_M8_2293 : FcLB (evalCNF [[1, 9], [5, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2292

theorem s_COVER_M8_2294 : FcLB (evalCNF [[4], [1, 9], [5, 6]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2293

theorem s_COVER_M8_2295 : FcLB (evalCNF [[5], [4, 8]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1455

theorem s_COVER_M8_2296 : FcLB (evalCNF [[4, 8], [5, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2295

theorem s_COVER_M8_2297 : FcLB (evalCNF [[9], [4, 8], [5, 6]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2296

theorem s_COVER_M8_2298 : FcLB (evalCNF [[4], [9], [5, 6]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_992

theorem s_COVER_M8_2299 : FcLB (evalCNF [[1, 9], [4, 8], [5, 6], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2102 s_COVER_M8_2291 s_COVER_M8_2294 s_COVER_M8_2297 s_COVER_M8_2298

theorem s_COVER_M8_2300 : FcLB (evalCNF [[2], [1, 9], [4, 8], [5, 6], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2299

theorem s_COVER_M8_2301 : FcLB (evalCNF [[1, 2], [1, 9], [4, 8], [5, 6], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2299

theorem s_COVER_M8_2302 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [4, 8], [5, 6], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2300 s_COVER_M8_2301

theorem s_COVER_M8_2303 : FcLB (evalCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2302

theorem s_COVER_M8_2304 : FcLB (evalCNF [[0, 9], [4, 8], [0, 7, 8], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1617 s_COVER_M8_1524

theorem s_COVER_M8_2305 : FcLB (evalCNF [[0, 9], [5, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_272

theorem s_COVER_M8_2306 : FcLB (evalCNF [[4], [0, 9], [5, 6]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2305

theorem s_COVER_M8_2307 : FcLB (evalCNF [[0, 9], [4, 8], [5, 6], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2112 s_COVER_M8_2291 s_COVER_M8_2306 s_COVER_M8_2297 s_COVER_M8_2298

theorem s_COVER_M8_2308 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2309 : FcLB (evalCNF [[0], [4, 5], [4, 8], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2308

theorem s_COVER_M8_2310 : FcLB (evalCNF [[4, 8], [6, 7], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2311 : FcLB (evalCNF [[4, 8], [6, 7]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1509

theorem s_COVER_M8_2312 : FcLB (evalCNF [[0], [4, 8], [6, 7]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2311

theorem s_COVER_M8_2313 : FcLB (evalCNF [[8], [0, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_271

theorem s_COVER_M8_2314 : FcLB (evalCNF [[0, 9], [4, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2313

theorem s_COVER_M8_2315 : FcLB (evalCNF [[7], [0, 9], [4, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2314

theorem s_COVER_M8_2316 : FcLB (evalCNF [[0], [7], [4, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1456

theorem s_COVER_M8_2317 : FcLB (evalCNF [[0, 9], [4, 8], [6, 7], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2310 s_COVER_M8_1498 s_COVER_M8_2312 s_COVER_M8_2315 s_COVER_M8_2316

theorem s_COVER_M8_2318 : FcLB (evalCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]]) 9 :=
  have hn : isNormCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 0 false = [[9], [4, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn0_0 : isNormCNF [[9], [4, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 0 true = [[4, 8], [5, 6], [6, 7], [4, 5, 9]] := rfl
  have hn1_0 : isNormCNF [[4, 8], [5, 6], [6, 7], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 4 false = [[8], [0, 9], [5, 6], [5, 9], [6, 7]] := rfl
  have hr1_4 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 4 true = [[0, 9], [5, 6], [6, 7], [0, 7, 8]] := rfl
  have hr0_5 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 5 false = [[6], [0, 9], [4, 8], [4, 9], [0, 7, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 9], [4, 8], [4, 9], [0, 7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 5 true = [[0, 9], [4, 8], [6, 7], [0, 7, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [4, 8], [6, 7], [0, 7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 6 false = [[5], [7], [0, 9], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 9], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 6 true = [[0, 9], [4, 8], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [4, 8], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 7 false = [[6], [0, 8], [0, 9], [4, 8], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 8], [0, 9], [4, 8], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 7 true = [[0, 9], [4, 8], [5, 6], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [4, 8], [5, 6], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 8 false = [[4], [0, 7], [0, 9], [5, 6], [6, 7]] := rfl
  have hn0_8 : isNormCNF [[4], [0, 7], [0, 9], [5, 6], [6, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 8 true = [[0, 9], [5, 6], [6, 7], [4, 5, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [5, 6], [6, 7], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 9 false = [[0], [4, 5], [4, 8], [5, 6], [6, 7]] := rfl
  have hn0_9 : isNormCNF [[0], [4, 5], [4, 8], [5, 6], [6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 9 true = [[4, 8], [5, 6], [6, 7], [0, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[4, 8], [5, 6], [6, 7], [0, 7, 8]] = true := rfl
  cnf_first_gate (vs := [0, 4, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2304) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2304)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1514) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1518) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2304) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2317) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1533) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2307) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1533) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2307)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2309) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2309) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1533) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2307) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2304) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2304) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2309) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2304) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2304)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2309) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2309) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2319 : FcLB (evalCNF [[5], [0, 8], [0, 9], [4, 8]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1831

theorem s_COVER_M8_2320 : FcLB (evalCNF [[0, 8], [0, 9], [4, 8], [5, 6], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2319 s_COVER_M8_1532

theorem s_COVER_M8_2321 : FcLB (evalCNF [[0, 9], [4, 8], [5, 6], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2320 s_COVER_M8_1531

theorem s_COVER_M8_2322 : FcLB (evalCNF [[0, 9], [4, 8], [5, 6], [0, 7, 8], [4, 5, 9], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2318 s_COVER_M8_2321

theorem s_COVER_M8_2323 : FcLB (evalCNF [[4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2322

theorem s_COVER_M8_2324 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 false = [[2], [9], [5, 6], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [5, 6], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 true = [[2, 11], [5, 6], [5, 9], [6, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 2 false = [[1], [11], [5, 6], [5, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [5, 6], [5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 2 true = [[1, 9], [5, 6], [5, 9], [6, 11]] := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 5 false = [[6], [9], [1, 2], [2, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [2, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 5 true = [[1, 2], [1, 9], [2, 11], [6, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 11], [6, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 6 false = [[5], [11], [1, 2], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [1, 2], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 6 true = [[1, 2], [1, 9], [2, 11], [5, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 9], [2, 11], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 false = [[1], [5], [2, 11], [6, 11]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 11], [6, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 true = [[1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 false = [[2], [6], [1, 9], [5, 9]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [1, 9], [5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 true = [[1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5, 6, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1100 rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1100 rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_968)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2325 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2324

theorem s_COVER_M8_2326 : FcLB (evalCNF [[1, 2], [2, 11], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2325

theorem s_COVER_M8_2327 : FcLB (evalCNF [[1, 2], [2, 11], [5, 6], [0, 1, 9], [4, 5, 9], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2326

theorem s_COVER_M8_2328 : FcLB (evalCNF [[1, 2], [2, 11], [0, 1, 9], [0, 7, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2168

theorem s_COVER_M8_2329 : FcLB (evalCNF [[1, 2], [2, 11], [5, 6], [0, 1, 9], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2328

theorem s_COVER_M8_2330 : FcLB (evalCNF [[2], [0, 8], [4, 8], [0, 1, 9], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1746

theorem s_COVER_M8_2331 : FcLB (evalCNF [[0, 8], [1, 2], [4, 8], [0, 1, 9], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1742

theorem s_COVER_M8_2332 : FcLB (evalCNF [[0, 8], [1, 2], [2, 11], [4, 8], [0, 1, 9], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2330 s_COVER_M8_2331

theorem s_COVER_M8_2333 : FcLB (evalCNF [[1, 2], [2, 11], [4, 8], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2332

theorem s_COVER_M8_2334 : FcLB (evalCNF [[0, 1], [0, 7], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2335 : FcLB (evalCNF [[0, 7], [2, 11], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2336 : FcLB (evalCNF [[2], [7], [0, 1]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_80

theorem s_COVER_M8_2337 : FcLB (evalCNF [[1], [11], [0, 7]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_511

theorem s_COVER_M8_2338 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 0 false = [[1], [7], [2, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 0 true = [[1, 2], [2, 11], [7, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 11], [7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 1 false = [[0], [2], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 1 true = [[0, 7], [2, 11], [7, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 11], [7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 2 false = [[1], [11], [0, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [0, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 2 true = [[0, 1], [0, 7], [7, 11]] := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 7 false = [[0], [11], [1, 2]] := rfl
  have hn0_7 : isNormCNF [[0], [11], [1, 2]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 7 true = [[0, 1], [1, 2], [2, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [2, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 11 false = [[2], [7], [0, 1]] := rfl
  have hn0_11 : isNormCNF [[2], [7], [0, 1]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 11 true = [[0, 1], [0, 7], [1, 2]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 7], [1, 2]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2092 rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1352)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2337 rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2334)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2092 rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1352)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2092 rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1352)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2337 rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2334)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2089 rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2336 rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2337 rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2334)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2337 rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2334)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2336 rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2339 : FcLB (evalCNF [[0, 7], [1, 2], [2, 11], [7, 11], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2338

theorem s_COVER_M8_2340 : FcLB (evalCNF [[0, 7], [1, 2], [2, 11], [0, 1, 9], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2339

theorem s_COVER_M8_2341 : FcLB (evalCNF [[1, 2], [2, 11], [0, 1, 9], [0, 7, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2340

theorem s_COVER_M8_2342 : FcLB (evalCNF [[1, 2], [2, 11], [4, 8], [0, 1, 9], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2341

theorem s_COVER_M8_2343 : FcLB (evalCNF [[4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2321

theorem s_COVER_M8_2344 : FcLB (evalCNF [[1, 2], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2343

theorem s_COVER_M8_2345 : FcLB (evalCNF [[8], [1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2325

theorem s_COVER_M8_2346 : FcLB (evalCNF [[2, 11], [7, 8], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2347 : FcLB (evalCNF [[7], [2, 11]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1935

theorem s_COVER_M8_2348 : FcLB (evalCNF [[2, 11], [7, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2347

theorem s_COVER_M8_2349 : FcLB (evalCNF [[6], [2, 11], [7, 8]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2348

theorem s_COVER_M8_2350 : FcLB (evalCNF [[7], [5, 6]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_991

theorem s_COVER_M8_2351 : FcLB (evalCNF [[5, 6], [7, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2350

theorem s_COVER_M8_2352 : FcLB (evalCNF [[11], [5, 6], [7, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2351

theorem s_COVER_M8_2353 : FcLB (evalCNF [[11], [7, 8]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2030

theorem s_COVER_M8_2354 : FcLB (evalCNF [[6], [11], [7, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2353

theorem s_COVER_M8_2355 : FcLB (evalCNF [[2, 11], [5, 6], [7, 8], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2346 s_COVER_M8_2039 s_COVER_M8_2349 s_COVER_M8_2352 s_COVER_M8_2354

theorem s_COVER_M8_2356 : FcLB (evalCNF [[1], [2, 11], [5, 6], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2355

theorem s_COVER_M8_2357 : FcLB (evalCNF [[1, 2], [2, 11], [5, 6], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2355

theorem s_COVER_M8_2358 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 6], [7, 8], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2356 s_COVER_M8_2357

theorem s_COVER_M8_2359 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [4, 8], [5, 6], [7, 8], [4, 5, 9], [6, 7, 11]]) 12 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2345 s_COVER_M8_2358

theorem s_COVER_M8_2360 : FcLB (evalCNF [[4], [1, 2], [2, 11], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_630

theorem s_COVER_M8_2361 : FcLB (evalCNF [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2360

theorem s_COVER_M8_2362 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 0 false = [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 0 true = [[1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 1 false = [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 1 true = [[0, 8], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 2 false = [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 2 true = [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 4 false = [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 4 true = [[0, 1], [0, 8], [1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 5 false = [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 5 true = [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8], [6, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8], [6, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 6 false = [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 6 true = [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 8 false = [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn0_8 : isNormCNF [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 8 true = [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 11 false = [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 11 true = [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1808 rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2261)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2272)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1815 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1808 rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2261)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2361 rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1808 rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2261)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2272)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1815 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2237 rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2361 rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2234 rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1797)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1815 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2272)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2361 rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1822 rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2272)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1815 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1815 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1815 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1815 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2361 rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2237 rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1802)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2361 rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2275)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2363 : FcLB (evalCNF [[0, 1], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [0, 7, 8], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2362

theorem s_COVER_M8_2364 : FcLB (evalCNF [[0, 9], [4, 8], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2365 : FcLB (evalCNF [[4, 8], [4, 9], [0, 1, 9]]) 5 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2364

theorem s_COVER_M8_2366 : FcLB (evalCNF [[4, 8], [4, 9], [0, 1, 9], [0, 7, 8]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1478 s_COVER_M8_2365

theorem s_COVER_M8_2367 : FcLB (evalCNF [[2], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2366

theorem s_COVER_M8_2368 : FcLB (evalCNF [[4, 8], [4, 9], [0, 7, 8]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1712

theorem s_COVER_M8_2369 : FcLB (evalCNF [[4, 8], [4, 9], [0, 1, 9], [0, 7, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1497 s_COVER_M8_2368

theorem s_COVER_M8_2370 : FcLB (evalCNF [[1, 2], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2369

theorem s_COVER_M8_2371 : FcLB (evalCNF [[1, 2], [2, 11], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2367 s_COVER_M8_2370

theorem s_COVER_M8_2372 : FcLB (evalCNF [[6], [1, 2], [2, 11], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2371

theorem s_COVER_M8_2373 : FcLB (evalCNF [[1, 2], [2, 11], [7, 11], [0, 1, 9], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1359

theorem s_COVER_M8_2374 : FcLB (evalCNF [[1, 2], [2, 11], [4, 8], [7, 11], [0, 1, 9], [0, 7, 8]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2373

theorem s_COVER_M8_2375 : FcLB (evalCNF [[5], [1, 2], [2, 11], [4, 8], [7, 11], [0, 1, 9], [0, 7, 8]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2374

theorem s_COVER_M8_2376 : FcLB (evalCNF [[5], [1, 2], [2, 11], [4, 8], [7, 11], [0, 1, 9], [0, 7, 8]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2374

theorem s_COVER_M8_2377 : FcLB (evalCNF [[0, 9], [4, 8], [0, 7, 8], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1532 s_COVER_M8_1607

theorem s_COVER_M8_2378 : FcLB (evalCNF [[4, 8], [5, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1614

theorem s_COVER_M8_2379 : FcLB (evalCNF [[9], [4, 8], [5, 6]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2378

theorem s_COVER_M8_2380 : FcLB (evalCNF [[0, 9], [4, 8], [5, 6], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2291 s_COVER_M8_2112 s_COVER_M8_2379 s_COVER_M8_2115 s_COVER_M8_2108

theorem s_COVER_M8_2381 : FcLB (evalCNF [[0, 9], [5, 6], [5, 9], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2382 : FcLB (evalCNF [[8], [0, 9], [5, 6], [5, 9], [6, 7]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2381

theorem s_COVER_M8_2383 : FcLB (evalCNF [[0, 9], [6, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_265

theorem s_COVER_M8_2384 : FcLB (evalCNF [[8], [0, 9], [6, 7]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2383

theorem s_COVER_M8_2385 : FcLB (evalCNF [[0], [4, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1595

theorem s_COVER_M8_2386 : FcLB (evalCNF [[0, 9], [4, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2385

theorem s_COVER_M8_2387 : FcLB (evalCNF [[7], [0, 9], [4, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2386

theorem s_COVER_M8_2388 : FcLB (evalCNF [[7], [8], [0, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_147

theorem s_COVER_M8_2389 : FcLB (evalCNF [[0, 9], [4, 8], [6, 7], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_421 s_COVER_M8_1591 s_COVER_M8_2384 s_COVER_M8_2387 s_COVER_M8_2388

theorem s_COVER_M8_2390 : FcLB (evalCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]]) 9 :=
  have hn : isNormCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 0 false = [[9], [4, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn0_0 : isNormCNF [[9], [4, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 0 true = [[4, 8], [5, 6], [6, 7], [4, 5, 9]] := rfl
  have hn1_0 : isNormCNF [[4, 8], [5, 6], [6, 7], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 4 false = [[8], [0, 9], [5, 6], [5, 9], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[8], [0, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 4 true = [[0, 9], [5, 6], [6, 7], [0, 7, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 9], [5, 6], [6, 7], [0, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 5 false = [[6], [0, 9], [4, 8], [4, 9], [0, 7, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 9], [4, 8], [4, 9], [0, 7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 5 true = [[0, 9], [4, 8], [6, 7], [0, 7, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [4, 8], [6, 7], [0, 7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 6 false = [[5], [7], [0, 9], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 9], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 6 true = [[0, 9], [4, 8], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [4, 8], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 7 false = [[6], [0, 8], [0, 9], [4, 8], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 8], [0, 9], [4, 8], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 7 true = [[0, 9], [4, 8], [5, 6], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [4, 8], [5, 6], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 8 false = [[4], [0, 7], [0, 9], [5, 6], [6, 7]] := rfl
  have hn0_8 : isNormCNF [[4], [0, 7], [0, 9], [5, 6], [6, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 8 true = [[0, 9], [5, 6], [6, 7], [4, 5, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [5, 6], [6, 7], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 9 false = [[0], [4, 5], [4, 8], [5, 6], [6, 7]] := rfl
  have hr1_9 : restrictCNF [[0, 9], [4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]] 9 true = [[4, 8], [5, 6], [6, 7], [0, 7, 8]] := rfl
  cnf_first_gate (vs := [0, 4, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2377) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1522) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1501) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1501)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2382) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2382) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2382) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2377) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2382) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2382) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1500) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1500)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1601) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2377) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2389) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2377)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1618) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2380) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1618) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2380)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1618) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2380) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2377) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2377)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2377) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2377)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1605) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1512)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1516) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1496)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2391 : FcLB (evalCNF [[5], [0, 8], [0, 9], [4, 8]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1744

theorem s_COVER_M8_2392 : FcLB (evalCNF [[0, 8], [0, 9], [4, 8], [5, 6], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2391 s_COVER_M8_1617

theorem s_COVER_M8_2393 : FcLB (evalCNF [[0, 9], [4, 8], [5, 6], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2392 s_COVER_M8_1616

theorem s_COVER_M8_2394 : FcLB (evalCNF [[0, 9], [4, 8], [5, 6], [0, 7, 8], [4, 5, 9], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2390 s_COVER_M8_2393

theorem s_COVER_M8_2395 : FcLB (evalCNF [[2], [0, 9], [4, 8], [5, 6], [0, 7, 8], [4, 5, 9], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2394

theorem s_COVER_M8_2396 : FcLB (evalCNF [[5], [0, 1], [0, 8], [1, 2], [4, 8]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1859

theorem s_COVER_M8_2397 : FcLB (evalCNF [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2396

theorem s_COVER_M8_2398 : FcLB (evalCNF [[1], [2, 11], [4, 5], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1795

theorem s_COVER_M8_2399 : FcLB (evalCNF [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2398

theorem s_COVER_M8_2400 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 0 false = [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [2, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 0 true = [[1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 1 false = [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 1 true = [[0, 8], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 2 false = [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 2 true = [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6], [6, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 8], [4, 5], [4, 8], [5, 6], [6, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 4 false = [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 4 true = [[0, 1], [0, 8], [1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 5 false = [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 5 true = [[0, 1], [0, 8], [1, 2], [2, 11], [4, 8], [6, 11]] := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 6 false = [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 6 true = [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 8 false = [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn0_8 : isNormCNF [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 8 true = [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 11 false = [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 11 true = [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1863 rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1856)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2399 rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2261)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1871 rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2397 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2361 rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2277 rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1863 rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1856)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1871 rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1863 rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1856)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1863 rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1856)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2277 rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1871 rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2397 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2361 rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2277 rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1871 rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2277 rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1871 rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1861)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1871 rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1861)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1871 rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1861)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2361 rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2277 rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2277 rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2401 : FcLB (evalCNF [[0, 8], [1, 2], [2, 11], [4, 8], [5, 6], [6, 11], [0, 1, 9], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2400

theorem s_COVER_M8_2402 : FcLB (evalCNF [[1, 2], [2, 11], [5, 6], [5, 9], [6, 11], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1190

theorem s_COVER_M8_2403 : FcLB (evalCNF [[1, 2], [2, 11], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2402

theorem s_COVER_M8_2404 : FcLB (evalCNF [[8], [1, 2], [2, 11], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2403

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_2405 : FcLB (evalCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]]) 14 :=
  have hn : isNormCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 0 false = [[1, 2], [1, 9], [2, 11], [4, 8], [5, 6], [7, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn0_0 : isNormCNF [[1, 2], [1, 9], [2, 11], [4, 8], [5, 6], [7, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 0 true = [[1, 2], [2, 11], [4, 8], [5, 6], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 11], [4, 8], [5, 6], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 1 false = [[2], [0, 9], [4, 8], [5, 6], [0, 7, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 9], [4, 8], [5, 6], [0, 7, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 1 true = [[2, 11], [4, 8], [5, 6], [0, 7, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 11], [4, 8], [5, 6], [0, 7, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 2 false = [[1], [11], [4, 8], [5, 6], [0, 7, 8], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [4, 8], [5, 6], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 2 true = [[4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 4 false = [[8], [1, 2], [2, 11], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[8], [1, 2], [2, 11], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 4 true = [[1, 2], [2, 11], [5, 6], [0, 1, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [2, 11], [5, 6], [0, 1, 9], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 5 false = [[6], [1, 2], [2, 11], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [1, 2], [2, 11], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 5 true = [[1, 2], [2, 11], [4, 8], [0, 1, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [2, 11], [4, 8], [0, 1, 9], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 6 false = [[5], [1, 2], [2, 11], [4, 8], [7, 11], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [1, 2], [2, 11], [4, 8], [7, 11], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 6 true = [[1, 2], [2, 11], [4, 8], [0, 1, 9], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [2, 11], [4, 8], [0, 1, 9], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 7 false = [[0, 8], [1, 2], [2, 11], [4, 8], [5, 6], [6, 11], [0, 1, 9], [4, 5, 9]] := rfl
  have hr1_7 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 7 true = [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [4, 5, 9]] := rfl
  have hr0_8 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 8 false = [[4], [0, 7], [1, 2], [2, 11], [5, 6], [0, 1, 9], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[4], [0, 7], [1, 2], [2, 11], [5, 6], [0, 1, 9], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 8 true = [[1, 2], [2, 11], [5, 6], [0, 1, 9], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [2, 11], [5, 6], [0, 1, 9], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 9 false = [[0, 1], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 9 true = [[1, 2], [2, 11], [4, 8], [5, 6], [0, 7, 8], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 11 false = [[2], [4, 8], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[2], [4, 8], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] 11 true = [[1, 2], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2359) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2359) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2395) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2359) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2359) (fg_km3 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2359) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2329) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2359) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2359) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2359) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2359) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2375) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2333)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2303) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2359) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2359) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2359) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2359) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2359)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2344) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2344)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2395) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2323) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2290) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2329) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2329)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2342) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2342)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2333) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2333)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2303) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2327) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2327)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2395) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2290)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2344) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2344)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2329) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2329)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2342) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2323) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2333) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2333)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2303) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2327) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2327)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2323)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2344) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2344)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2329) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2329) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2329)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2303) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2329) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2329) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2404) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2329) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2329)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2333) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2333)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2303) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2327) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2327)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2342)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2344) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2344)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2303) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2333) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2376) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2333) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2333)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2344) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2344)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2303) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2303) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2401) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2303) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2303)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2327)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2344) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2344)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2344) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1621) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2344)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2406 : FcLB (evalCNF [[1, 2], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_253

theorem s_COVER_M8_2407 : FcLB (evalCNF [[5], [1, 2], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 13 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2406

theorem s_COVER_M8_2408 : FcLB (evalCNF [[0, 9], [5, 6], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2394

theorem s_COVER_M8_2409 : FcLB (evalCNF [[2], [0, 9], [5, 6], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2408

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_2410 : FcLB (evalCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 16 :=
  have hn : isNormCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 0 false = [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn0_0 : isNormCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 0 true = [[1, 2], [5, 6], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [5, 6], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 1 false = [[2], [0, 9], [5, 6], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 1 true = [[5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 2 false = [[1], [3, 11], [5, 6], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 11], [5, 6], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 2 true = [[5, 6], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[5, 6], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 3 false = [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn0_3 : isNormCNF [[1, 2], [2, 11], [4, 8], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 3 true = [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 4 false = [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 4 true = [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 5 false = [[6], [1, 2], [4, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [1, 2], [4, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 5 true = [[1, 2], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 6 false = [[5], [1, 2], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [1, 2], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 6 true = [[1, 2], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 7 false = [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 7 true = [[1, 2], [5, 6], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [5, 6], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 8 false = [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 8 true = [[1, 2], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 9 false = [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 9 true = [[1, 2], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 11 false = [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 11 true = [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [5, 6], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1925) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1881)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2405) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2084)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2084)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2283) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km3 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2084)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2281) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2084)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2084) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km4 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1925) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1925) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1925) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1925) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1925) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1925) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1925) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1925) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2409) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1925) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1925)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2405) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2405) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1881)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1881)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2283) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1363) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2283) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1363)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1423) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1423)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1881)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1881)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2281) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2281) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1881)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1881)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2405) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km4 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2283) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1363) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2283) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1363)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1423) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1423)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2405) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1880)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2405) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km4 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2281) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2405) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2281) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2281)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2405) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km4 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2283) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1363) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2283) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1423)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km4 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1880)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2281) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1105) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2283) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2283) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1363) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1363)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2283) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1363)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2283) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2283) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2283) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1363) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1363)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2283) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1363)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1423)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1423) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1423)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2407) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1423)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2281) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1880)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2281) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2194)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2194) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2281) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1680)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2411 : FcLB (evalCNF [[1, 9], [2, 3], [3, 4], [4, 5, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2412 : FcLB (evalCNF [[1, 9], [1, 10], [5, 10], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2413 : FcLB (evalCNF [[1, 9], [5, 10], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2414 : FcLB (evalCNF [[1, 9], [5, 10], [1, 2, 10], [4, 5, 9]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2412 s_COVER_M8_2413

theorem s_COVER_M8_2415 : FcLB (evalCNF [[2, 3], [3, 4], [5, 10], [4, 5, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2416 : FcLB (evalCNF [[1, 9], [2, 3], [3, 4], [1, 2, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2417 : FcLB (evalCNF [[1, 9], [3, 4], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2418 : FcLB (evalCNF [[3, 4], [5, 10], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2419 : FcLB (evalCNF [[1, 9], [3, 4]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1434

theorem s_COVER_M8_2420 : FcLB (evalCNF [[5], [1, 9], [3, 4]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2419

theorem s_COVER_M8_2421 : FcLB (evalCNF [[5, 10]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_281

theorem s_COVER_M8_2422 : FcLB (evalCNF [[4], [5, 10]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2421

theorem s_COVER_M8_2423 : FcLB (evalCNF [[3, 4], [5, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2422

theorem s_COVER_M8_2424 : FcLB (evalCNF [[9], [3, 4], [5, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2423

theorem s_COVER_M8_2425 : FcLB (evalCNF [[5], [9], [3, 4]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1411

theorem s_COVER_M8_2426 : FcLB (evalCNF [[1, 9], [3, 4], [5, 10], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2417 s_COVER_M8_2418 s_COVER_M8_2420 s_COVER_M8_2424 s_COVER_M8_2425

theorem s_COVER_M8_2427 : FcLB (evalCNF [[2, 3], [3, 4], [5, 10], [1, 2, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2428 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2429 : FcLB (evalCNF [[9], [2, 3], [2, 10], [3, 4], [5, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2428

theorem s_COVER_M8_2430 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2431 : FcLB (evalCNF [[5], [1, 2], [1, 9], [2, 3], [3, 4]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2430

theorem s_COVER_M8_2432 : FcLB (evalCNF [[1, 9], [1, 10], [5, 10], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2433 : FcLB (evalCNF [[3], [1, 9], [1, 10], [5, 10], [4, 5, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2432

theorem s_COVER_M8_2434 : FcLB (evalCNF [[2, 3], [3, 4], [4, 5], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2435 : FcLB (evalCNF [[1], [2, 3], [3, 4], [4, 5], [5, 10]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2434

theorem s_COVER_M8_2436 : FcLB (evalCNF [[1, 9], [2, 3], [3, 4], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2437 : FcLB (evalCNF [[10], [1, 9], [2, 3], [3, 4], [4, 9]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2436

theorem s_COVER_M8_2438 : FcLB (evalCNF [[2, 3], [5, 10], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2439 : FcLB (evalCNF [[1, 9], [5, 10], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2440 : FcLB (evalCNF [[10], [2, 3]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_489

theorem s_COVER_M8_2441 : FcLB (evalCNF [[2, 3], [5, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2440

theorem s_COVER_M8_2442 : FcLB (evalCNF [[1], [2, 3], [5, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2441

theorem s_COVER_M8_2443 : FcLB (evalCNF [[10], [1, 9]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1433

theorem s_COVER_M8_2444 : FcLB (evalCNF [[1, 9], [5, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2443

theorem s_COVER_M8_2445 : FcLB (evalCNF [[2], [1, 9], [5, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2444

theorem s_COVER_M8_2446 : FcLB (evalCNF [[2], [5, 10]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2421

theorem s_COVER_M8_2447 : FcLB (evalCNF [[1], [2], [5, 10]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2446

theorem s_COVER_M8_2448 : FcLB (evalCNF [[1, 9], [2, 3], [5, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2438 s_COVER_M8_2439 s_COVER_M8_2442 s_COVER_M8_2445 s_COVER_M8_2447

theorem s_COVER_M8_2449 : FcLB (evalCNF [[3], [1, 9], [5, 9], [5, 10], [1, 2, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_227

theorem s_COVER_M8_2450 : FcLB (evalCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  have hn : isNormCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 1 false = [[9], [2, 3], [2, 10], [3, 4], [5, 10]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 3], [2, 10], [3, 4], [5, 10]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 1 true = [[2, 3], [3, 4], [5, 10], [4, 5, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 4], [5, 10], [4, 5, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 2 false = [[3], [1, 9], [1, 10], [5, 10], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[3], [1, 9], [1, 10], [5, 10], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 2 true = [[1, 9], [3, 4], [5, 10], [4, 5, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 4], [5, 10], [4, 5, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 3 false = [[2], [4], [1, 9], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [1, 9], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 3 true = [[1, 9], [5, 10], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [5, 10], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 4 false = [[3], [1, 9], [5, 9], [5, 10], [1, 2, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [1, 9], [5, 9], [5, 10], [1, 2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 4 true = [[1, 9], [2, 3], [5, 10], [1, 2, 10]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [2, 3], [5, 10], [1, 2, 10]] = true := rfl
  have hr0_5 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 5 false = [[10], [1, 9], [2, 3], [3, 4], [4, 9]] := rfl
  have hr1_5 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 5 true = [[1, 9], [2, 3], [3, 4], [1, 2, 10]] := rfl
  have hr0_9 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 9 false = [[1], [2, 3], [3, 4], [4, 5], [5, 10]] := rfl
  have hn0_9 : isNormCNF [[1], [2, 3], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 9 true = [[2, 3], [3, 4], [5, 10], [1, 2, 10]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [3, 4], [5, 10], [1, 2, 10]] = true := rfl
  have hr0_10 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 10 false = [[5], [1, 2], [1, 9], [2, 3], [3, 4]] := rfl
  have hn0_10 : isNormCNF [[5], [1, 2], [1, 9], [2, 3], [3, 4]] = true := rfl
  have hr1_10 : restrictCNF [[1, 9], [2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]] 10 true = [[1, 9], [2, 3], [3, 4], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[1, 9], [2, 3], [3, 4], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2414) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2429) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2415) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2415)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2433) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2414) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2426) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2433) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2433) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2426) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2426)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2435) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2435) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2449) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2448) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2414) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2414)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2435) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2414) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2414)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2414) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2414)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2435) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2435) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2427)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2437) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2416) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2416)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2431) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2411)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2451 : FcLB (evalCNF [[2, 10], [4, 5], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2452 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2453 : FcLB (evalCNF [[3, 4], [4, 5], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2454 : FcLB (evalCNF [[2, 3], [2, 10], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2455 : FcLB (evalCNF [[10], [4, 5]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1838

theorem s_COVER_M8_2456 : FcLB (evalCNF [[3], [10], [4, 5]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2455

theorem s_COVER_M8_2457 : FcLB (evalCNF [[5, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_506

theorem s_COVER_M8_2458 : FcLB (evalCNF [[4], [5, 10]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2457

theorem s_COVER_M8_2459 : FcLB (evalCNF [[2], [4], [5, 10]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2458

theorem s_COVER_M8_2460 : FcLB (evalCNF [[4], [10], [2, 3]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1484

theorem s_COVER_M8_2461 : FcLB (evalCNF [[2], [5], [3, 4]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1989

theorem s_COVER_M8_2462 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]]) 7 :=
  have hn : isNormCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 false = [[3], [10], [4, 5]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 true = [[3, 4], [4, 5], [5, 10]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 false = [[2], [4], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 true = [[2, 10], [4, 5], [5, 10]] := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 false = [[3], [5], [2, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 true = [[2, 3], [2, 10], [5, 10]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [2, 10], [5, 10]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 false = [[4], [10], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 true = [[2, 3], [2, 10], [3, 4]] := rfl
  have hn1_5 : isNormCNF [[2, 3], [2, 10], [3, 4]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 false = [[2], [5], [3, 4]] := rfl
  have hn0_10 : isNormCNF [[2], [5], [3, 4]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 true = [[2, 3], [3, 4], [4, 5]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [3, 4], [4, 5]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2459 rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2451)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2456 rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2453)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2460 rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2456 rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2453)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2459 rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2451)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2459 rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2451)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2459 rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2451)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2460 rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2461 rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2460 rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2452)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2463 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [5, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2462

theorem s_COVER_M8_2464 : FcLB (evalCNF [[2, 3], [3, 4], [5, 10], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2463

theorem s_COVER_M8_2465 : FcLB (evalCNF [[2, 3], [3, 4], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 11 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2450 s_COVER_M8_2464

theorem s_COVER_M8_2466 : FcLB (evalCNF [[2, 3], [3, 4], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2465

theorem s_COVER_M8_2467 : FcLB (evalCNF [[2, 3], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2466

theorem s_COVER_M8_2468 : FcLB (evalCNF [[0, 8], [1, 2], [2, 3], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1711 s_COVER_M8_1427

theorem s_COVER_M8_2469 : FcLB (evalCNF [[1, 2], [2, 3], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2468

theorem s_COVER_M8_2470 : FcLB (evalCNF [[2, 3], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2469

theorem s_COVER_M8_2471 : FcLB (evalCNF [[6], [8], [4, 5]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1896

theorem s_COVER_M8_2472 : FcLB (evalCNF [[5], [7], [4, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1614

theorem s_COVER_M8_2473 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]]) 7 :=
  have hn : isNormCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 false = [[5], [8], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 4 true = [[5, 6], [6, 7], [7, 8]] := rfl
  have hn1_4 : isNormCNF [[5, 6], [6, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 false = [[4], [6], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 5 true = [[4, 8], [6, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[4, 8], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 false = [[5], [7], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 6 true = [[4, 5], [4, 8], [7, 8]] := rfl
  have hr0_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 false = [[6], [8], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 7 true = [[4, 5], [4, 8], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[4, 5], [4, 8], [5, 6]] = true := rfl
  have hr0_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 false = [[4], [7], [5, 6]] := rfl
  have hn0_8 : isNormCNF [[4], [7], [5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]] 8 true = [[4, 5], [5, 6], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[4, 5], [5, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1459 rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1050)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2472 rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2247)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1459 rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1050)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1459 rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1050)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2472 rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2247)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2471 rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1458 rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2246) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2472 rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2247)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2472 rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2247) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2247)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2471 rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1449) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1770) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1770)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2474 : FcLB (evalCNF [[4, 8], [5, 6], [6, 7], [7, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2473

theorem s_COVER_M8_2475 : FcLB (evalCNF [[4, 8], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2474

theorem s_COVER_M8_2476 : FcLB (evalCNF [[5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2475

theorem s_COVER_M8_2477 : FcLB (evalCNF [[2, 3], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2476

theorem s_COVER_M8_2478 : FcLB (evalCNF [[1, 2], [2, 3], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1420

theorem s_COVER_M8_2479 : FcLB (evalCNF [[1, 2], [2, 3], [5, 6], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2478

theorem s_COVER_M8_2480 : FcLB (evalCNF [[1, 2], [2, 3], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1642

theorem s_COVER_M8_2481 : FcLB (evalCNF [[1, 2], [2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2480

theorem s_COVER_M8_2482 : FcLB (evalCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]]) 7 :=
  have hn : isNormCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 false = [[7], [9], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 true = [[5, 6], [5, 9], [6, 7]] := rfl
  have hn1_0 : isNormCNF [[5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 false = [[6], [9], [0, 7]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [0, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 true = [[0, 7], [0, 9], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [0, 9], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 false = [[5], [7], [0, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 true = [[0, 7], [0, 9], [5, 9]] := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 false = [[0], [6], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 true = [[0, 9], [5, 6], [5, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [5, 6], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 false = [[0], [5], [6, 7]] := rfl
  have hn0_9 : isNormCNF [[0], [5], [6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 true = [[0, 7], [5, 6], [6, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [5, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1069 rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_532)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_273 rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_256)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_270 rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1070 rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_273 rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_256)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_270 rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1070 rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_273 rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_256)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_273 rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_256)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1070 rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_258) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2483 : FcLB (evalCNF [[0, 7], [0, 9], [5, 6], [6, 7], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2482

theorem s_COVER_M8_2484 : FcLB (evalCNF [[0, 9], [5, 6], [6, 7], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2483

theorem s_COVER_M8_2485 : FcLB (evalCNF [[5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2484

theorem s_COVER_M8_2486 : FcLB (evalCNF [[1, 2], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2485

theorem s_COVER_M8_2487 : FcLB (evalCNF [[1, 2], [2, 3], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1643

theorem s_COVER_M8_2488 : FcLB (evalCNF [[4, 8], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 11 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2318 s_COVER_M8_2475

theorem s_COVER_M8_2489 : FcLB (evalCNF [[5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2488

theorem s_COVER_M8_2490 : FcLB (evalCNF [[0], [3, 4], [4, 5], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2202

theorem s_COVER_M8_2491 : FcLB (evalCNF [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2490

theorem s_COVER_M8_2492 : FcLB (evalCNF [[6], [0, 1], [0, 7], [1, 2], [2, 3]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1552

theorem s_COVER_M8_2493 : FcLB (evalCNF [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2492

theorem s_COVER_M8_2494 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 false = [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 true = [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 1 false = [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 1 true = [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 2 false = [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 2 true = [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 3 false = [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 3 true = [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 4 false = [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 4 true = [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 5 false = [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 5 true = [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 6 false = [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 6 true = [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 7 false = [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 7 true = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2493 rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1546)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1546)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2493 rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1546)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1672 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2493 rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1674 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1558)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2493 rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1558)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2493 rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1674 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2493 rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1541)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2495 : FcLB (evalCNF [[0, 7], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2494

theorem s_COVER_M8_2496 : FcLB (evalCNF [[0, 9], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2390 s_COVER_M8_2484

theorem s_COVER_M8_2497 : FcLB (evalCNF [[2], [0, 9], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2496

theorem s_COVER_M8_2498 : FcLB (evalCNF [[2], [4, 8], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2488

theorem s_COVER_M8_2499 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 false = [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 true = [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 1 false = [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 1 true = [[0, 7], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 2 false = [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 2 true = [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 3 false = [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 3 true = [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 7], [1, 2], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 4 false = [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [0, 1], [0, 7], [1, 2], [6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 4 true = [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [5, 6], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 5 false = [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 5 true = [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 6 false = [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 6 true = [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 7 false = [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 7 true = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2491 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1579 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2493 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1579 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2493 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1576 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2493 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2493 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

end FcKernel.Certs
