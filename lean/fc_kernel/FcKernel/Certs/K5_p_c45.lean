import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c7
import FcKernel.Certs.K5_p_c12
import FcKernel.Certs.K5_p_c14
import FcKernel.Certs.K5_p_c16
import FcKernel.Certs.K5_p_c17
import FcKernel.Certs.K5_p_c18
import FcKernel.Certs.K5_p_c20
import FcKernel.Certs.K5_p_c24
import FcKernel.Certs.K5_p_c26
import FcKernel.Certs.K5_p_c28
import FcKernel.Certs.K5_p_c29
import FcKernel.Certs.K5_p_c30
import FcKernel.Certs.K5_p_c32
import FcKernel.Certs.K5_p_c36
import FcKernel.Certs.K5_p_c37
import FcKernel.Certs.K5_p_c38
import FcKernel.Certs.K5_p_c40
import FcKernel.Certs.K5_p_c44

namespace FcKernel.Certs

theorem s_K5_p_11250 : FcLB (evalCNF [[2, 6, 12], [3, 7, 12], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11249

theorem s_K5_p_11251 : FcLB (evalCNF [[1, 5], [2, 6, 12], [3, 7, 12], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11250

theorem s_K5_p_11252 : FcLB (evalCNF [[1, 5], [2, 6, 12], [5, 6, 7], [3, 7, 12, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11251

theorem s_K5_p_11253 : FcLB (evalCNF [[1, 5], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11252

theorem s_K5_p_11254 : FcLB (evalCNF [[6, 13], [7, 14], [13, 14], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11255 : FcLB (evalCNF [[1, 5], [6, 13], [7, 14], [13, 14], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_685 s_K5_p_11254

theorem s_K5_p_11256 : FcLB (evalCNF [[1, 5], [7, 14], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11257 : FcLB (evalCNF [[5], [6, 13], [7, 14]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1206

theorem s_K5_p_11258 : FcLB (evalCNF [[1, 5], [7, 14]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1845

theorem s_K5_p_11259 : FcLB (evalCNF [[6], [1, 5], [7, 14]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11258

theorem s_K5_p_11260 : FcLB (evalCNF [[5], [6], [7, 14]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1205

theorem s_K5_p_11261 : FcLB (evalCNF [[1, 5], [6, 13], [7, 14], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_686 s_K5_p_11256 s_K5_p_11257 s_K5_p_11259 s_K5_p_11260

theorem s_K5_p_11262 : FcLB (evalCNF [[1, 5], [6, 13], [7, 14], [4, 13, 14], [5, 6, 7]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_11255 s_K5_p_11261

theorem s_K5_p_11263 : FcLB (evalCNF [[1, 5], [6, 13], [3, 7, 14], [4, 13, 14], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11262

theorem s_K5_p_11264 : FcLB (evalCNF [[1, 5], [2, 6, 13], [3, 7, 14], [4, 13, 14], [5, 6, 7]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11263

theorem s_K5_p_11265 : FcLB (evalCNF [[4, 14], [2, 6, 12], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7404

theorem s_K5_p_11266 : FcLB (evalCNF [[5], [4, 14], [2, 6, 12], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11265

theorem s_K5_p_11267 : FcLB (evalCNF [[6, 12], [5, 6, 7], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_621

theorem s_K5_p_11268 : FcLB (evalCNF [[4, 14], [6, 12], [5, 6, 7], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11267

theorem s_K5_p_11269 : FcLB (evalCNF [[4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11268

theorem s_K5_p_11270 : FcLB (evalCNF [[4, 14], [6, 7], [2, 6, 12], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4264

theorem s_K5_p_11271 : FcLB (evalCNF [[1], [4, 14], [6, 7], [2, 6, 12], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11270

theorem s_K5_p_11272 : FcLB (evalCNF [[1, 5], [4, 14], [6, 12], [5, 6, 7], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11268

theorem s_K5_p_11273 : FcLB (evalCNF [[1, 5], [4, 14], [5, 6, 7], [7, 12, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11274 : FcLB (evalCNF [[2, 6], [7, 14], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11275 : FcLB (evalCNF [[2, 6], [7, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1842

theorem s_K5_p_11276 : FcLB (evalCNF [[5], [2, 6], [7, 14]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11275

theorem s_K5_p_11277 : FcLB (evalCNF [[1, 5], [2, 6], [7, 14], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_11274 s_K5_p_11256 s_K5_p_11276 s_K5_p_11259 s_K5_p_11260

theorem s_K5_p_11278 : FcLB (evalCNF [[1, 5], [2, 6], [4, 14], [7, 14], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11277

theorem s_K5_p_11279 : FcLB (evalCNF [[1, 5], [2, 6], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11280 : FcLB (evalCNF [[1, 5], [2, 6, 12], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11279

theorem s_K5_p_11281 : FcLB (evalCNF [[14], [1, 5], [2, 6, 12], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11280

theorem s_K5_p_11282 : FcLB (evalCNF [[2, 6, 12], [5, 6, 7], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11267

theorem s_K5_p_11283 : FcLB (evalCNF [[1, 5], [2, 6, 12], [5, 6, 7], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11282

theorem s_K5_p_11284 : FcLB (evalCNF [[7, 12], [2, 6, 12], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11248

theorem s_K5_p_11285 : FcLB (evalCNF [[1, 5], [7, 12], [2, 6, 12], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11284

theorem s_K5_p_11286 : FcLB (evalCNF [[4], [1, 5], [7, 12], [2, 6, 12], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11285

theorem s_K5_p_11287 : FcLB (evalCNF [[4, 14], [6, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11288 : FcLB (evalCNF [[5], [4, 14], [6, 12], [12, 14]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11287

theorem s_K5_p_11289 : FcLB (evalCNF [[4, 14], [5, 6], [6, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11290 : FcLB (evalCNF [[1, 5], [4, 14], [5, 6], [6, 12], [12, 14]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_11288 s_K5_p_11289

theorem s_K5_p_11291 : FcLB (evalCNF [[1, 5], [4, 14], [5, 6], [12, 14], [2, 6, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11290

theorem s_K5_p_11292 : FcLB (evalCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]]) 10 :=
  have hn : isNormCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 1 false = [[5], [4, 14], [2, 6, 12], [7, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[5], [4, 14], [2, 6, 12], [7, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 1 true = [[4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] := rfl
  have hr0_2 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 2 false = [[1, 5], [4, 14], [6, 12], [5, 6, 7], [7, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[1, 5], [4, 14], [6, 12], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 2 true = [[1, 5], [4, 14], [5, 6, 7], [7, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5], [4, 14], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 4 false = [[14], [1, 5], [2, 6, 12], [5, 6, 7]] := rfl
  have hn0_4 : isNormCNF [[14], [1, 5], [2, 6, 12], [5, 6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 4 true = [[1, 5], [2, 6, 12], [5, 6, 7], [7, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[1, 5], [2, 6, 12], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 5 false = [[1], [4, 14], [6, 7], [2, 6, 12], [7, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[1], [4, 14], [6, 7], [2, 6, 12], [7, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 5 true = [[4, 14], [2, 6, 12], [7, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[4, 14], [2, 6, 12], [7, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 6 false = [[1, 5], [2, 12], [4, 14], [5, 7], [7, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[1, 5], [2, 12], [4, 14], [5, 7], [7, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 6 true = [[1, 5], [4, 14], [7, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 5], [4, 14], [7, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 7 false = [[1, 5], [4, 14], [5, 6], [12, 14], [2, 6, 12]] := rfl
  have hn0_7 : isNormCNF [[1, 5], [4, 14], [5, 6], [12, 14], [2, 6, 12]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 7 true = [[1, 5], [4, 14], [2, 6, 12]] := rfl
  have hn1_7 : isNormCNF [[1, 5], [4, 14], [2, 6, 12]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 12 false = [[1, 5], [2, 6], [4, 14], [7, 14], [5, 6, 7]] := rfl
  have hn0_12 : isNormCNF [[1, 5], [2, 6], [4, 14], [7, 14], [5, 6, 7]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 12 true = [[1, 5], [4, 14], [5, 6, 7]] := rfl
  have hn1_12 : isNormCNF [[1, 5], [4, 14], [5, 6, 7]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 14 false = [[4], [1, 5], [7, 12], [2, 6, 12], [5, 6, 7]] := rfl
  have hn0_14 : isNormCNF [[4], [1, 5], [7, 12], [2, 6, 12], [5, 6, 7]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] 14 true = [[1, 5], [2, 6, 12], [5, 6, 7]] := rfl
  have hn1_14 : isNormCNF [[1, 5], [2, 6, 12], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 6, 7, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11266) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11266) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11269) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11269)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11266) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11266) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11269) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11269)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11266) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11271) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11269) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_11269)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11266) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11266) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11269) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11269)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11266) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11266) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11269) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11269)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11266) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11266) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11269) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11269)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11266) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11266) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11269) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11269)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11272) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11272) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11273) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11272) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11272) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11273) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11272) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_11272) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11273) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11272) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11272) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11273) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11272) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_11272) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11273) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11272) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11272) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11273) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11273)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11281) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11281) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11283) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11281) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11281) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11283) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11281) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11281) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11283) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11281) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11281) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11283) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11281) (fg_km4 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11286) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11283) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_11283)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11271) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11271) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8138) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11271)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11271) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11271) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11291) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11271)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11271) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11271) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11278) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11271)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11271) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11271) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11286) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11271)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8138) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8138) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11291) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8138) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8138) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11278) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8138) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8138) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11286) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8138)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11291) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11291) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11278) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11291) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11291) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11286) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11291)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11278) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11278) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11286) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11278)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_11293 : FcLB (evalCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11292

theorem s_K5_p_11294 : FcLB (evalCNF [[4, 13], [3, 7, 12], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9484

theorem s_K5_p_11295 : FcLB (evalCNF [[5], [4, 13], [3, 7, 12], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11294

theorem s_K5_p_11296 : FcLB (evalCNF [[7, 12], [5, 6, 7], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_624

theorem s_K5_p_11297 : FcLB (evalCNF [[4, 13], [7, 12], [5, 6, 7], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11296

theorem s_K5_p_11298 : FcLB (evalCNF [[4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11297

theorem s_K5_p_11299 : FcLB (evalCNF [[4, 13], [6, 7], [3, 7, 12], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4283

theorem s_K5_p_11300 : FcLB (evalCNF [[1], [4, 13], [6, 7], [3, 7, 12], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11299

theorem s_K5_p_11301 : FcLB (evalCNF [[1, 5], [4, 13], [7, 12], [5, 6, 7], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11297

theorem s_K5_p_11302 : FcLB (evalCNF [[1, 5], [4, 13], [5, 6, 7], [6, 12, 13]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11303 : FcLB (evalCNF [[3, 7], [6, 13], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11304 : FcLB (evalCNF [[1, 5], [6, 13], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11305 : FcLB (evalCNF [[3], [6, 13]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_89

theorem s_K5_p_11306 : FcLB (evalCNF [[3, 7], [6, 13]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11305

theorem s_K5_p_11307 : FcLB (evalCNF [[5], [3, 7], [6, 13]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11306

theorem s_K5_p_11308 : FcLB (evalCNF [[1, 5], [6, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3053

theorem s_K5_p_11309 : FcLB (evalCNF [[7], [1, 5], [6, 13]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11308

theorem s_K5_p_11310 : FcLB (evalCNF [[7], [6, 13]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_89

theorem s_K5_p_11311 : FcLB (evalCNF [[5], [7], [6, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11310

theorem s_K5_p_11312 : FcLB (evalCNF [[1, 5], [3, 7], [6, 13], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_11303 s_K5_p_11304 s_K5_p_11307 s_K5_p_11309 s_K5_p_11311

theorem s_K5_p_11313 : FcLB (evalCNF [[1, 5], [3, 7], [4, 13], [6, 13], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11312

theorem s_K5_p_11314 : FcLB (evalCNF [[1, 5], [3, 7], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11315 : FcLB (evalCNF [[1, 5], [3, 7, 12], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11314

theorem s_K5_p_11316 : FcLB (evalCNF [[13], [1, 5], [3, 7, 12], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11315

theorem s_K5_p_11317 : FcLB (evalCNF [[3, 7, 12], [5, 6, 7], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11296

theorem s_K5_p_11318 : FcLB (evalCNF [[1, 5], [3, 7, 12], [5, 6, 7], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11317

theorem s_K5_p_11319 : FcLB (evalCNF [[1, 5], [6, 12], [3, 7, 12], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11249

theorem s_K5_p_11320 : FcLB (evalCNF [[4], [1, 5], [6, 12], [3, 7, 12], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11319

theorem s_K5_p_11321 : FcLB (evalCNF [[4, 13], [7, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11322 : FcLB (evalCNF [[5], [4, 13], [7, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11321

theorem s_K5_p_11323 : FcLB (evalCNF [[4, 13], [5, 7], [7, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11324 : FcLB (evalCNF [[1, 5], [4, 13], [5, 7], [7, 12], [12, 13]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_11322 s_K5_p_11323

theorem s_K5_p_11325 : FcLB (evalCNF [[1, 5], [4, 13], [5, 7], [12, 13], [3, 7, 12]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11324

theorem s_K5_p_11326 : FcLB (evalCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]]) 10 :=
  have hn : isNormCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 1 false = [[5], [4, 13], [3, 7, 12], [6, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[5], [4, 13], [3, 7, 12], [6, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 1 true = [[4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] := rfl
  have hr0_3 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 3 false = [[1, 5], [4, 13], [7, 12], [5, 6, 7], [6, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[1, 5], [4, 13], [7, 12], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 3 true = [[1, 5], [4, 13], [5, 6, 7], [6, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 5], [4, 13], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 4 false = [[13], [1, 5], [3, 7, 12], [5, 6, 7]] := rfl
  have hn0_4 : isNormCNF [[13], [1, 5], [3, 7, 12], [5, 6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 4 true = [[1, 5], [3, 7, 12], [5, 6, 7], [6, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[1, 5], [3, 7, 12], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 5 false = [[1], [4, 13], [6, 7], [3, 7, 12], [6, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[1], [4, 13], [6, 7], [3, 7, 12], [6, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 5 true = [[4, 13], [3, 7, 12], [6, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[4, 13], [3, 7, 12], [6, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 6 false = [[1, 5], [4, 13], [5, 7], [12, 13], [3, 7, 12]] := rfl
  have hn0_6 : isNormCNF [[1, 5], [4, 13], [5, 7], [12, 13], [3, 7, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 6 true = [[1, 5], [4, 13], [3, 7, 12]] := rfl
  have hn1_6 : isNormCNF [[1, 5], [4, 13], [3, 7, 12]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 7 false = [[1, 5], [3, 12], [4, 13], [5, 6], [6, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[1, 5], [3, 12], [4, 13], [5, 6], [6, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 7 true = [[1, 5], [4, 13], [6, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 5], [4, 13], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 12 false = [[1, 5], [3, 7], [4, 13], [6, 13], [5, 6, 7]] := rfl
  have hn0_12 : isNormCNF [[1, 5], [3, 7], [4, 13], [6, 13], [5, 6, 7]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 12 true = [[1, 5], [4, 13], [5, 6, 7]] := rfl
  have hn1_12 : isNormCNF [[1, 5], [4, 13], [5, 6, 7]] = true := rfl
  have hr0_13 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 13 false = [[4], [1, 5], [6, 12], [3, 7, 12], [5, 6, 7]] := rfl
  have hn0_13 : isNormCNF [[4], [1, 5], [6, 12], [3, 7, 12], [5, 6, 7]] = true := rfl
  have hr1_13 : restrictCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] 13 true = [[1, 5], [3, 7, 12], [5, 6, 7]] := rfl
  have hn1_13 : isNormCNF [[1, 5], [3, 7, 12], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 5, 6, 7, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11295) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11295) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11298) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11295) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11295) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11298) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11295) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11300) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11298) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_11298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11295) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11295) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11298) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11295) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11295) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11298) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11295) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11295) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11298) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11298)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11295) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11295) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11298) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11298)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11301) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11301) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11302) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11301) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11301) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11302) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11301) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11301) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11302) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11301) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_11301) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11302) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_10110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11301) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_11301) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11302) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11313)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11301) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11301) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11302) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11302)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11316) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11316) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11318) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11318)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11316) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11316) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11318) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11318)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11316) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11316) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11318) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11318)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11316) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11316) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11318) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11318)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11316) (fg_km4 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11320) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11318) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_11318)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11300) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11300) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11325) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11300)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11300) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11300) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_10110) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11300)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11300) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11300) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11313) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11300)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11300) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11300) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11320) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11300)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11325) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11325) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_10110) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11325)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11325) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11325) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11313) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11325)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11325) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11325) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11320) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11325)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10110) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10110) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11313) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10110) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10110) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11320) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10110)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11313) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11313) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11320) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11313)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_11327 : FcLB (evalCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11326

set_option maxHeartbeats 4000000 in
theorem s_K5_p_11328 : FcLB (evalCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]]) 13 :=
  have hn : isNormCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 1 false = [[5], [4, 13, 14], [2, 6, 12, 13], [3, 7, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[5], [4, 13, 14], [2, 6, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 1 true = [[4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] := rfl
  have hr0_2 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 2 false = [[1, 5], [4, 13, 14], [5, 6, 7], [6, 12, 13], [3, 7, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[1, 5], [4, 13, 14], [5, 6, 7], [6, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 2 true = [[1, 5], [4, 13, 14], [5, 6, 7], [3, 7, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5], [4, 13, 14], [5, 6, 7], [3, 7, 12, 14]] = true := rfl
  have hr0_3 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 3 false = [[1, 5], [4, 13, 14], [5, 6, 7], [7, 12, 14], [2, 6, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[1, 5], [4, 13, 14], [5, 6, 7], [7, 12, 14], [2, 6, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 3 true = [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 4 false = [[1, 5], [13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[1, 5], [13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 4 true = [[1, 5], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[1, 5], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 5 false = [[1], [6, 7], [4, 13, 14], [2, 6, 12, 13], [3, 7, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[1], [6, 7], [4, 13, 14], [2, 6, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 5 true = [[4, 13, 14], [2, 6, 12, 13], [3, 7, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[4, 13, 14], [2, 6, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 6 false = [[1, 5], [5, 7], [2, 12, 13], [4, 13, 14], [3, 7, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[1, 5], [5, 7], [2, 12, 13], [4, 13, 14], [3, 7, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 6 true = [[1, 5], [4, 13, 14], [3, 7, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 5], [4, 13, 14], [3, 7, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 7 false = [[1, 5], [5, 6], [3, 12, 14], [4, 13, 14], [2, 6, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[1, 5], [5, 6], [3, 12, 14], [4, 13, 14], [2, 6, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 7 true = [[1, 5], [4, 13, 14], [2, 6, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 5], [4, 13, 14], [2, 6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 12 false = [[1, 5], [2, 6, 13], [3, 7, 14], [4, 13, 14], [5, 6, 7]] := rfl
  have hn0_12 : isNormCNF [[1, 5], [2, 6, 13], [3, 7, 14], [4, 13, 14], [5, 6, 7]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 12 true = [[1, 5], [4, 13, 14], [5, 6, 7]] := rfl
  have hn1_12 : isNormCNF [[1, 5], [4, 13, 14], [5, 6, 7]] = true := rfl
  have hr0_13 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 13 false = [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [3, 7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [3, 7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 13 true = [[1, 5], [5, 6, 7], [3, 7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 5], [5, 6, 7], [3, 7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 14 false = [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [2, 6, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [2, 6, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] 14 true = [[1, 5], [5, 6, 7], [2, 6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 5], [5, 6, 7], [2, 6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11240) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11240) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11240) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11241) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11240) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_11240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11240) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11240) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11240) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11240) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11236) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11240) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11240)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11242) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11242) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11244) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11242) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11242) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11247) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11242) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11242) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11241) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11242) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_11242) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11242) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11242) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11242) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_11242) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11264) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11264)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11242) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_11242) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11293) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11293)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11242) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11242) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11327) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11242)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11244) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11244) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11247) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11244) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11244) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11241) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11244) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11244) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11244) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_11244) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_10041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11244) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_11244) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11264) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11264)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11244) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11244) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11293) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11244) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_11244) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11327) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11327)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11247) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11247) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11253) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11247) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11247) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11253) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11247) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11247) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11253) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11247) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11247) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11253) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11247) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_11247) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11253) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11293)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11247) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_11247) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11253) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11327)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11241) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11241) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11241) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11241) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11241) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11241) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11264) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11241) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11241) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11293) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11241)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11241) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11241) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11327) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11241)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11264) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11293) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11327) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8166)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11264) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11293) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11327) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10041)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11264) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11264) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11293) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11264)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11264) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11264) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11327) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11264)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11293) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11293) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11327) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11293)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_11329 : FcLB (evalCNF [[1, 5], [4, 13, 14], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11328

theorem s_K5_p_11330 : FcLB (evalCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_690

theorem s_K5_p_11331 : FcLB (evalCNF [[5, 11], [6, 13], [3, 7, 14], [5, 6, 7], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11330

theorem s_K5_p_11332 : FcLB (evalCNF [[5, 11], [2, 6, 13], [3, 7, 14], [5, 6, 7], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11331

theorem s_K5_p_11333 : FcLB (evalCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [5, 6, 7], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11332

theorem s_K5_p_11334 : FcLB (evalCNF [[11], [13], [3, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7057

theorem s_K5_p_11335 : FcLB (evalCNF [[1, 11], [2, 13], [3, 14], [11, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_6240 s_K5_p_3029 s_K5_p_6685 s_K5_p_3511 s_K5_p_11334

theorem s_K5_p_11336 : FcLB (evalCNF [[1, 11], [2, 13], [3, 14], [4, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11335

theorem s_K5_p_11337 : FcLB (evalCNF [[1, 11], [2, 13], [3, 7, 14], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11336

theorem s_K5_p_11338 : FcLB (evalCNF [[1, 11], [2, 6, 13], [3, 7, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11337

theorem s_K5_p_11339 : FcLB (evalCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11338

theorem s_K5_p_11340 : FcLB (evalCNF [[1, 11], [6, 13], [7, 14], [0, 6, 7], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4214

theorem s_K5_p_11341 : FcLB (evalCNF [[1, 11], [6, 13], [0, 6, 7], [3, 7, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11340

theorem s_K5_p_11342 : FcLB (evalCNF [[1, 11], [0, 6, 7], [2, 6, 13], [3, 7, 14], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11341

theorem s_K5_p_11343 : FcLB (evalCNF [[2, 13], [5, 11], [7, 14], [0, 5, 7], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7383

theorem s_K5_p_11344 : FcLB (evalCNF [[2, 13], [5, 11], [0, 5, 7], [3, 7, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11343

theorem s_K5_p_11345 : FcLB (evalCNF [[2, 13], [0, 5, 7], [1, 5, 11], [3, 7, 14], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11344

theorem s_K5_p_11346 : FcLB (evalCNF [[3, 14], [5, 11], [6, 13], [0, 5, 6], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9365

theorem s_K5_p_11347 : FcLB (evalCNF [[3, 14], [5, 11], [0, 5, 6], [2, 6, 13], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11346

theorem s_K5_p_11348 : FcLB (evalCNF [[3, 14], [0, 5, 6], [1, 5, 11], [2, 6, 13], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11347

theorem s_K5_p_11349 : FcLB (evalCNF [[5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11332

theorem s_K5_p_11350 : FcLB (evalCNF [[0, 6, 7], [2, 6, 13], [3, 7, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4676

theorem s_K5_p_11351 : FcLB (evalCNF [[2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11350

theorem s_K5_p_11352 : FcLB (evalCNF [[1, 5], [2, 6, 13], [3, 7, 14], [4, 13, 14], [0, 5, 6, 7]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11264

theorem s_K5_p_11353 : FcLB (evalCNF [[6, 13], [1, 5, 11], [3, 7, 14], [5, 6, 7], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11331

theorem s_K5_p_11354 : FcLB (evalCNF [[6, 13], [1, 5, 11], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11353

theorem s_K5_p_11355 : FcLB (evalCNF [[0, 5, 7], [1, 5, 11], [3, 7, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7654

theorem s_K5_p_11356 : FcLB (evalCNF [[1, 5, 11], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11355

theorem s_K5_p_11357 : FcLB (evalCNF [[5, 11], [7, 14], [11, 14], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11358 : FcLB (evalCNF [[2, 6], [5, 11], [7, 14], [11, 14], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_688 s_K5_p_11357

theorem s_K5_p_11359 : FcLB (evalCNF [[6], [5, 11], [7, 14]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6049

theorem s_K5_p_11360 : FcLB (evalCNF [[2, 6], [5, 11], [7, 14], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_689 s_K5_p_11274 s_K5_p_11359 s_K5_p_11276 s_K5_p_11260

theorem s_K5_p_11361 : FcLB (evalCNF [[2, 6], [5, 11], [7, 14], [4, 11, 14], [5, 6, 7]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_11358 s_K5_p_11360

theorem s_K5_p_11362 : FcLB (evalCNF [[2, 6], [5, 11], [3, 7, 14], [4, 11, 14], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11361

theorem s_K5_p_11363 : FcLB (evalCNF [[2, 6], [1, 5, 11], [3, 7, 14], [4, 11, 14], [5, 6, 7]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11362

theorem s_K5_p_11364 : FcLB (evalCNF [[2, 6], [1, 5, 11], [3, 7, 14], [4, 11, 14], [0, 5, 6, 7]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11363

theorem s_K5_p_11365 : FcLB (evalCNF [[5, 11], [7, 14], [2, 6, 13], [5, 6, 7], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11330

theorem s_K5_p_11366 : FcLB (evalCNF [[7, 14], [1, 5, 11], [2, 6, 13], [5, 6, 7], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11365

theorem s_K5_p_11367 : FcLB (evalCNF [[7, 14], [1, 5, 11], [2, 6, 13], [0, 5, 6, 7], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11366

theorem s_K5_p_11368 : FcLB (evalCNF [[0, 5, 6], [1, 5, 11], [2, 6, 13], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9523

theorem s_K5_p_11369 : FcLB (evalCNF [[1, 5, 11], [2, 6, 13], [0, 5, 6, 7], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11368

theorem s_K5_p_11370 : FcLB (evalCNF [[5, 11], [6, 13], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11371 : FcLB (evalCNF [[7], [5, 11], [6, 13], [11, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11370

theorem s_K5_p_11372 : FcLB (evalCNF [[5, 11], [6, 13], [11, 13], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11373 : FcLB (evalCNF [[3, 7], [5, 11], [6, 13], [11, 13], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_11371 s_K5_p_11372

theorem s_K5_p_11374 : FcLB (evalCNF [[5, 11], [6, 13], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11375 : FcLB (evalCNF [[7], [5, 11], [6, 13]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9148

theorem s_K5_p_11376 : FcLB (evalCNF [[3, 7], [5, 11], [6, 13], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_11374 s_K5_p_11303 s_K5_p_11375 s_K5_p_11307 s_K5_p_11311

theorem s_K5_p_11377 : FcLB (evalCNF [[3, 7], [5, 11], [6, 13], [4, 11, 13], [5, 6, 7]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_11373 s_K5_p_11376

theorem s_K5_p_11378 : FcLB (evalCNF [[3, 7], [5, 11], [2, 6, 13], [4, 11, 13], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11377

theorem s_K5_p_11379 : FcLB (evalCNF [[3, 7], [1, 5, 11], [2, 6, 13], [4, 11, 13], [5, 6, 7]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11378

theorem s_K5_p_11380 : FcLB (evalCNF [[3, 7], [1, 5, 11], [2, 6, 13], [4, 11, 13], [0, 5, 6, 7]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11379

theorem s_K5_p_11381 : FcLB (evalCNF [[5, 11], [6, 13], [3, 7, 14], [5, 6, 7], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_690

theorem s_K5_p_11382 : FcLB (evalCNF [[5, 11], [2, 6, 13], [3, 7, 14], [5, 6, 7], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11381

theorem s_K5_p_11383 : FcLB (evalCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [5, 6, 7], [11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11382

theorem s_K5_p_11384 : FcLB (evalCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [11, 13, 14], [0, 5, 6, 7]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11383

theorem s_K5_p_11385 : FcLB (evalCNF [[2, 6], [3, 7], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11386 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_K5_p_11387 : FcLB (evalCNF [[3, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11386

theorem s_K5_p_11388 : FcLB (evalCNF [[2], [3, 7]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11387

theorem s_K5_p_11389 : FcLB (evalCNF [[2, 6], [3, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11388

theorem s_K5_p_11390 : FcLB (evalCNF [[5], [2, 6], [3, 7]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11389

theorem s_K5_p_11391 : FcLB (evalCNF [[1], [3, 7]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11387

theorem s_K5_p_11392 : FcLB (evalCNF [[1, 5], [3, 7]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11391

theorem s_K5_p_11393 : FcLB (evalCNF [[6], [1, 5], [3, 7]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11392

theorem s_K5_p_11394 : FcLB (evalCNF [[6], [3, 7]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11387

theorem s_K5_p_11395 : FcLB (evalCNF [[5], [6], [3, 7]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11394

theorem s_K5_p_11396 : FcLB (evalCNF [[1, 5], [2, 6], [3, 7], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_11385 s_K5_p_11314 s_K5_p_11390 s_K5_p_11393 s_K5_p_11395

theorem s_K5_p_11397 : FcLB (evalCNF [[1, 5], [2, 6], [3, 7], [0, 5, 6, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11396

theorem s_K5_p_11398 : FcLB (evalCNF [[1, 5], [2, 6], [3, 7, 14], [0, 5, 6, 7]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11397

theorem s_K5_p_11399 : FcLB (evalCNF [[1, 5], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11398

theorem s_K5_p_11400 : FcLB (evalCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11399

set_option maxHeartbeats 4000000 in
theorem s_K5_p_11401 : FcLB (evalCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]]) 14 :=
  have hn : isNormCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 0 false = [[1, 5, 11], [2, 6, 13], [3, 7, 14], [5, 6, 7], [4, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 0 true = [[1, 5, 11], [2, 6, 13], [3, 7, 14], [4, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 1 false = [[5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 1 true = [[2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 2 false = [[6, 13], [1, 5, 11], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[6, 13], [1, 5, 11], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 2 true = [[1, 5, 11], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5, 11], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 3 false = [[7, 14], [1, 5, 11], [2, 6, 13], [0, 5, 6, 7], [4, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[7, 14], [1, 5, 11], [2, 6, 13], [0, 5, 6, 7], [4, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 3 true = [[1, 5, 11], [2, 6, 13], [0, 5, 6, 7], [4, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 5, 11], [2, 6, 13], [0, 5, 6, 7], [4, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 4 false = [[1, 5, 11], [2, 6, 13], [3, 7, 14], [11, 13, 14], [0, 5, 6, 7]] := rfl
  have hn0_4 : isNormCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [11, 13, 14], [0, 5, 6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 4 true = [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 5 false = [[1, 11], [0, 6, 7], [2, 6, 13], [3, 7, 14], [4, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[1, 11], [0, 6, 7], [2, 6, 13], [3, 7, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 5 true = [[2, 6, 13], [3, 7, 14], [4, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 6, 13], [3, 7, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 6 false = [[2, 13], [0, 5, 7], [1, 5, 11], [3, 7, 14], [4, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[2, 13], [0, 5, 7], [1, 5, 11], [3, 7, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 6 true = [[1, 5, 11], [3, 7, 14], [4, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 5, 11], [3, 7, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 7 false = [[3, 14], [0, 5, 6], [1, 5, 11], [2, 6, 13], [4, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[3, 14], [0, 5, 6], [1, 5, 11], [2, 6, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 7 true = [[1, 5, 11], [2, 6, 13], [4, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 5, 11], [2, 6, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 11 false = [[1, 5], [2, 6, 13], [3, 7, 14], [4, 13, 14], [0, 5, 6, 7]] := rfl
  have hn0_11 : isNormCNF [[1, 5], [2, 6, 13], [3, 7, 14], [4, 13, 14], [0, 5, 6, 7]] = true := rfl
  have hr1_11 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 11 true = [[2, 6, 13], [3, 7, 14], [0, 5, 6, 7]] := rfl
  have hn1_11 : isNormCNF [[2, 6, 13], [3, 7, 14], [0, 5, 6, 7]] = true := rfl
  have hr0_13 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 13 false = [[2, 6], [1, 5, 11], [3, 7, 14], [4, 11, 14], [0, 5, 6, 7]] := rfl
  have hn0_13 : isNormCNF [[2, 6], [1, 5, 11], [3, 7, 14], [4, 11, 14], [0, 5, 6, 7]] = true := rfl
  have hr1_13 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 13 true = [[1, 5, 11], [3, 7, 14], [0, 5, 6, 7]] := rfl
  have hn1_13 : isNormCNF [[1, 5, 11], [3, 7, 14], [0, 5, 6, 7]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 14 false = [[3, 7], [1, 5, 11], [2, 6, 13], [4, 11, 13], [0, 5, 6, 7]] := rfl
  have hn0_14 : isNormCNF [[3, 7], [1, 5, 11], [2, 6, 13], [4, 11, 13], [0, 5, 6, 7]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] 14 true = [[1, 5, 11], [2, 6, 13], [0, 5, 6, 7]] := rfl
  have hn1_14 : isNormCNF [[1, 5, 11], [2, 6, 13], [0, 5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_11339) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_11339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11339) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11339) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11339) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11339) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11339) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11339) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11339) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11339) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11333) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11339) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11339)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11351) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11351) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11351) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11351) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11351) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11351) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11351) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11352)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11351) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11349) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11351) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11351)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11356) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11356) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11356) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11356) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11356) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11356) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11356) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11354) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11356) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11356)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11367) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11367) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11369) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11367) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11367) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11369) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11367) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11367) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11369) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11367) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_11367) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11369) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11367) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11367) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11369) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11367) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11367) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11369) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11367) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_11367) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11369) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11380)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11384) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11384) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11400) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11384) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11384) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11400) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11384) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11384) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11400) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11384) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_11384) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11400) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11352)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11384) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_11384) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11400) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11384) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_11384) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11400) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11380)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11342) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11342) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11345) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11342) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11342) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11348) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11342) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11342) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11352) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11342) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11342) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11364) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11342) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11342) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11380) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11342)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11345) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11345) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11348) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11345) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11345) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11352) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11345) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11345) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11364) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11345) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11345) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11380) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11345)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11348) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11348) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11352) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11348) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11348) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11364) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11348) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11348) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11380) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11348)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11352) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11352) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11364) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11352)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11352) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11352) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11380) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11352)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11364) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11364) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11380) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11364)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_11402 : FcLB (evalCNF [[5, 11], [6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_691

theorem s_K5_p_11403 : FcLB (evalCNF [[5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11402

theorem s_K5_p_11404 : FcLB (evalCNF [[2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11269

theorem s_K5_p_11405 : FcLB (evalCNF [[1, 11], [6, 7], [2, 6, 12], [4, 11, 14], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4340

theorem s_K5_p_11406 : FcLB (evalCNF [[6, 12], [1, 5, 11], [4, 11, 14], [5, 6, 7], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11402

theorem s_K5_p_11407 : FcLB (evalCNF [[5, 11], [11, 14], [7, 12, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_687

theorem s_K5_p_11408 : FcLB (evalCNF [[5, 11], [11, 14], [5, 6, 7], [7, 12, 14]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7385 s_K5_p_11407

theorem s_K5_p_11409 : FcLB (evalCNF [[5, 11], [4, 11, 14], [5, 6, 7], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11408

theorem s_K5_p_11410 : FcLB (evalCNF [[1, 5, 11], [4, 11, 14], [5, 6, 7], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11409

theorem s_K5_p_11411 : FcLB (evalCNF [[2, 6], [7, 14], [1, 5, 11], [4, 11, 14], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11361

theorem s_K5_p_11412 : FcLB (evalCNF [[5, 11], [11, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_691

theorem s_K5_p_11413 : FcLB (evalCNF [[11, 14], [1, 5, 11], [2, 6, 12], [5, 6, 7], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11412

theorem s_K5_p_11414 : FcLB (evalCNF [[1, 5, 11], [2, 6, 12], [5, 6, 7], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11283

theorem s_K5_p_11415 : FcLB (evalCNF [[11], [6, 12], [7, 12], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11248

theorem s_K5_p_11416 : FcLB (evalCNF [[5, 11], [6, 12], [7, 12], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4343

theorem s_K5_p_11417 : FcLB (evalCNF [[4, 11], [5, 11], [6, 12], [7, 12], [5, 6, 7]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_11415 s_K5_p_11416

theorem s_K5_p_11418 : FcLB (evalCNF [[4, 11], [5, 11], [7, 12], [2, 6, 12], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11417

theorem s_K5_p_11419 : FcLB (evalCNF [[4, 11], [7, 12], [1, 5, 11], [2, 6, 12], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11418

theorem s_K5_p_11420 : FcLB (evalCNF [[5, 6], [12, 14], [1, 5, 11], [2, 6, 12], [4, 11, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9470

set_option maxHeartbeats 4000000 in
theorem s_K5_p_11421 : FcLB (evalCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]]) 12 :=
  have hn : isNormCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 1 false = [[5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] := rfl
  have hr1_1 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 1 true = [[2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 2 false = [[6, 12], [1, 5, 11], [4, 11, 14], [5, 6, 7], [7, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[6, 12], [1, 5, 11], [4, 11, 14], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 2 true = [[1, 5, 11], [4, 11, 14], [5, 6, 7], [7, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5, 11], [4, 11, 14], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 4 false = [[11, 14], [1, 5, 11], [2, 6, 12], [5, 6, 7], [7, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[11, 14], [1, 5, 11], [2, 6, 12], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 4 true = [[1, 5, 11], [2, 6, 12], [5, 6, 7], [7, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[1, 5, 11], [2, 6, 12], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 5 false = [[1, 11], [6, 7], [2, 6, 12], [4, 11, 14], [7, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[1, 11], [6, 7], [2, 6, 12], [4, 11, 14], [7, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 5 true = [[2, 6, 12], [4, 11, 14], [7, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 6, 12], [4, 11, 14], [7, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 6 false = [[2, 12], [5, 7], [1, 5, 11], [4, 11, 14], [7, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[2, 12], [5, 7], [1, 5, 11], [4, 11, 14], [7, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 6 true = [[1, 5, 11], [4, 11, 14], [7, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 5, 11], [4, 11, 14], [7, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 7 false = [[5, 6], [12, 14], [1, 5, 11], [2, 6, 12], [4, 11, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 6], [12, 14], [1, 5, 11], [2, 6, 12], [4, 11, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 7 true = [[1, 5, 11], [2, 6, 12], [4, 11, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 11 false = [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 5], [4, 14], [2, 6, 12], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 11 true = [[2, 6, 12], [5, 6, 7], [7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 6, 12], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 12 false = [[2, 6], [7, 14], [1, 5, 11], [4, 11, 14], [5, 6, 7]] := rfl
  have hn0_12 : isNormCNF [[2, 6], [7, 14], [1, 5, 11], [4, 11, 14], [5, 6, 7]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 12 true = [[1, 5, 11], [4, 11, 14], [5, 6, 7]] := rfl
  have hn1_12 : isNormCNF [[1, 5, 11], [4, 11, 14], [5, 6, 7]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 14 false = [[4, 11], [7, 12], [1, 5, 11], [2, 6, 12], [5, 6, 7]] := rfl
  have hn0_14 : isNormCNF [[4, 11], [7, 12], [1, 5, 11], [2, 6, 12], [5, 6, 7]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [7, 12, 14]] 14 true = [[1, 5, 11], [2, 6, 12], [5, 6, 7]] := rfl
  have hn1_14 : isNormCNF [[1, 5, 11], [2, 6, 12], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 6, 7, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11404) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11404) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11404) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11404) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11404) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11404) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11404) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11403) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11404) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11404)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11406) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11406) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11410) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11406) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11406) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11410) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11406) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_11406) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11410) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_7642)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11406) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11406) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11410) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11406) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11406) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11410) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11406) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_11406) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11410) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11411)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11406) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11406) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11410) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11410)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11413) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11413) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11414) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11413) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11413) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11414) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11413) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11413) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11414) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11413) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_11413) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11414) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11413) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11413) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11414) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11413) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_11413) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11414) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11419)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11405) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11405) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_7642) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11405) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11405) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11420) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11405) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11405) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11292) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11405) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11405) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11411) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11405) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11405) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11419) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11405)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7642) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7642) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11420) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7642)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7642) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7642) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11292) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7642)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7642) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7642) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11411) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7642)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7642) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7642) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11419) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7642)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11420) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11420) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11292) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11420) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11420) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11411) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11420) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11420) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11419) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11420)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11292) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11292) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11411) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11292) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11292) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11419) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11292)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11411) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11411) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11419) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11411)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_11422 : FcLB (evalCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [5, 6, 7], [3, 7, 12, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11421

theorem s_K5_p_11423 : FcLB (evalCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [0, 5, 6, 7], [3, 7, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11422

theorem s_K5_p_11424 : FcLB (evalCNF [[5, 11], [7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_692

theorem s_K5_p_11425 : FcLB (evalCNF [[5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11424

theorem s_K5_p_11426 : FcLB (evalCNF [[3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11298

theorem s_K5_p_11427 : FcLB (evalCNF [[1, 11], [6, 7], [3, 7, 12], [4, 11, 13], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4366

theorem s_K5_p_11428 : FcLB (evalCNF [[7, 12], [1, 5, 11], [4, 11, 13], [5, 6, 7], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11424

theorem s_K5_p_11429 : FcLB (evalCNF [[5, 11], [11, 13], [6, 12, 13]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11370

theorem s_K5_p_11430 : FcLB (evalCNF [[5, 11], [11, 13], [5, 6, 7], [6, 12, 13]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9210 s_K5_p_11429

theorem s_K5_p_11431 : FcLB (evalCNF [[5, 11], [4, 11, 13], [5, 6, 7], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11430

theorem s_K5_p_11432 : FcLB (evalCNF [[1, 5, 11], [4, 11, 13], [5, 6, 7], [6, 12, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11431

theorem s_K5_p_11433 : FcLB (evalCNF [[3, 7], [6, 13], [1, 5, 11], [4, 11, 13], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11377

theorem s_K5_p_11434 : FcLB (evalCNF [[5, 11], [11, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_692

theorem s_K5_p_11435 : FcLB (evalCNF [[11, 13], [1, 5, 11], [3, 7, 12], [5, 6, 7], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11434

theorem s_K5_p_11436 : FcLB (evalCNF [[1, 5, 11], [3, 7, 12], [5, 6, 7], [6, 12, 13]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11318

theorem s_K5_p_11437 : FcLB (evalCNF [[4, 11], [5, 11], [6, 12], [3, 7, 12], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11417

theorem s_K5_p_11438 : FcLB (evalCNF [[4, 11], [6, 12], [1, 5, 11], [3, 7, 12], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11437

theorem s_K5_p_11439 : FcLB (evalCNF [[5, 7], [12, 13], [1, 5, 11], [3, 7, 12], [4, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7715

set_option maxHeartbeats 4000000 in
theorem s_K5_p_11440 : FcLB (evalCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]]) 12 :=
  have hn : isNormCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 1 false = [[5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] := rfl
  have hr1_1 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 1 true = [[3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 3 false = [[7, 12], [1, 5, 11], [4, 11, 13], [5, 6, 7], [6, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[7, 12], [1, 5, 11], [4, 11, 13], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 3 true = [[1, 5, 11], [4, 11, 13], [5, 6, 7], [6, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 5, 11], [4, 11, 13], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 4 false = [[11, 13], [1, 5, 11], [3, 7, 12], [5, 6, 7], [6, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[11, 13], [1, 5, 11], [3, 7, 12], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 4 true = [[1, 5, 11], [3, 7, 12], [5, 6, 7], [6, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[1, 5, 11], [3, 7, 12], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 5 false = [[1, 11], [6, 7], [3, 7, 12], [4, 11, 13], [6, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[1, 11], [6, 7], [3, 7, 12], [4, 11, 13], [6, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 5 true = [[3, 7, 12], [4, 11, 13], [6, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 7, 12], [4, 11, 13], [6, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 6 false = [[5, 7], [12, 13], [1, 5, 11], [3, 7, 12], [4, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[5, 7], [12, 13], [1, 5, 11], [3, 7, 12], [4, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 6 true = [[1, 5, 11], [3, 7, 12], [4, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 7 false = [[3, 12], [5, 6], [1, 5, 11], [4, 11, 13], [6, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[3, 12], [5, 6], [1, 5, 11], [4, 11, 13], [6, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 7 true = [[1, 5, 11], [4, 11, 13], [6, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 5, 11], [4, 11, 13], [6, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 11 false = [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[1, 5], [4, 13], [3, 7, 12], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 11 true = [[3, 7, 12], [5, 6, 7], [6, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 7, 12], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 12 false = [[3, 7], [6, 13], [1, 5, 11], [4, 11, 13], [5, 6, 7]] := rfl
  have hn0_12 : isNormCNF [[3, 7], [6, 13], [1, 5, 11], [4, 11, 13], [5, 6, 7]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 12 true = [[1, 5, 11], [4, 11, 13], [5, 6, 7]] := rfl
  have hn1_12 : isNormCNF [[1, 5, 11], [4, 11, 13], [5, 6, 7]] = true := rfl
  have hr0_13 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 13 false = [[4, 11], [6, 12], [1, 5, 11], [3, 7, 12], [5, 6, 7]] := rfl
  have hn0_13 : isNormCNF [[4, 11], [6, 12], [1, 5, 11], [3, 7, 12], [5, 6, 7]] = true := rfl
  have hr1_13 : restrictCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [6, 12, 13]] 13 true = [[1, 5, 11], [3, 7, 12], [5, 6, 7]] := rfl
  have hn1_13 : isNormCNF [[1, 5, 11], [3, 7, 12], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 5, 6, 7, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11426) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11426)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11426) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11426)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11426) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11427)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11426) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11426)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11426) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11426)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11426) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11426) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11426)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11425) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11426) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11426)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11428) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11428) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11432) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11428) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11428) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11432) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11428) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11428) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11432) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11428) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_11428) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11432) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_9492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11428) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11428) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11432) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11432)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11428) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_11428) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11432) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11433)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11428) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11428) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11432) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11432)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11435) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11435) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11436) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11435) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11435) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11436) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11435) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11435) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11436) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11435) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_11435) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11436) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11435) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11435) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11436) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11435) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_11435) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11436) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11438)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11427) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11427) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11439) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11427)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11427) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11427) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_9492) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11427)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11427) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11427) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11326) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11427)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11427) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11427) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11433) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11427)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11427) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11427) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11438) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11427)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11439) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11439) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_9492) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11439) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11439) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11326) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11439) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11439) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11433) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11439) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11439) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11438) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11439)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9492) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9492) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11326) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9492) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9492) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11433) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9492) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9492) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11438) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9492)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11326) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11326) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11433) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11326) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11326) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11438) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11326)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11433) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11433) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11438) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11433)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_11441 : FcLB (evalCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [5, 6, 7], [2, 6, 12, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11440

theorem s_K5_p_11442 : FcLB (evalCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [0, 5, 6, 7], [2, 6, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11441

set_option maxHeartbeats 4000000 in
theorem s_K5_p_11443 : FcLB (evalCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]]) 16 :=
  have hn : isNormCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 0 false = [[1, 5, 11], [5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 0 true = [[1, 5, 11], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 5, 11], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 1 false = [[5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 1 true = [[0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 2 false = [[1, 5, 11], [6, 12, 13], [0, 5, 6, 7], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[1, 5, 11], [6, 12, 13], [0, 5, 6, 7], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 2 true = [[1, 5, 11], [0, 5, 6, 7], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5, 11], [0, 5, 6, 7], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 3 false = [[1, 5, 11], [7, 12, 14], [0, 5, 6, 7], [2, 6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[1, 5, 11], [7, 12, 14], [0, 5, 6, 7], [2, 6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 3 true = [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 4 false = [[1, 5, 11], [11, 13, 14], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[1, 5, 11], [11, 13, 14], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 4 true = [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 5 false = [[1, 11], [0, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[1, 11], [0, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 5 true = [[2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 6 false = [[0, 5, 7], [1, 5, 11], [2, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 5, 7], [1, 5, 11], [2, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 6 true = [[1, 5, 11], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 5, 11], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 7 false = [[0, 5, 6], [1, 5, 11], [3, 12, 14], [2, 6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [2, 6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 7 true = [[1, 5, 11], [2, 6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 5, 11], [2, 6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 11 false = [[1, 5], [4, 13, 14], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 5], [4, 13, 14], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 11 true = [[0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 12 false = [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[1, 5, 11], [2, 6, 13], [3, 7, 14], [0, 5, 6, 7], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 12 true = [[1, 5, 11], [0, 5, 6, 7], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 5, 11], [0, 5, 6, 7], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 13 false = [[1, 5, 11], [2, 6, 12], [4, 11, 14], [0, 5, 6, 7], [3, 7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[1, 5, 11], [2, 6, 12], [4, 11, 14], [0, 5, 6, 7], [3, 7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 13 true = [[1, 5, 11], [0, 5, 6, 7], [3, 7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 5, 11], [0, 5, 6, 7], [3, 7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 14 false = [[1, 5, 11], [3, 7, 12], [4, 11, 13], [0, 5, 6, 7], [2, 6, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 5, 11], [3, 7, 12], [4, 11, 13], [0, 5, 6, 7], [2, 6, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] 14 true = [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 5, 11], [0, 5, 6, 7], [2, 6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_11224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11233) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_11222) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_11222) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_11222) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11329) (fg_km3 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11401) (fg_km3 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km2_d2 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11423) (fg_km3 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11222) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11442) (fg_km3 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11222)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11224) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11224) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11224) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11224) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11224) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11224) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11224) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11224) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11224) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11223) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11224) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11224)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_11226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11233) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_11226) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11329) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_11226) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11401) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_11226) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11423) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11226) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11442) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11226)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11233) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_11229) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11329) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_11229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_11229) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11401) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11423) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11229) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_11229) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11442) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11442)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11233) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11233) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11233) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11233) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11233) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11233) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11233) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_11233) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11329) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11233) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11233) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11401) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11233) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_11233) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11423) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11233) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_11233) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11442) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11442)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11329) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11401) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11423) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4228) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11442) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4228)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11329) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11401) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11423) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7396)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7396) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11442) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7396)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_11329) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11401) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11423) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11442) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9377)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11329) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11329) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_11401) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_11329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11329) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11329) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11423) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11329) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11329) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11442) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11329)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11401) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11401) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_11423) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_11401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11401) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11401) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11442) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11401)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11423) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11423) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11442) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11423)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_11444 : FcLB (evalCNF [[5, 10], [4, 13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_705

theorem s_K5_p_11445 : FcLB (evalCNF [[5, 10], [4, 13, 14], [5, 6, 7], [6, 12, 13], [3, 7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11444

theorem s_K5_p_11446 : FcLB (evalCNF [[5, 10], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11445

theorem s_K5_p_11447 : FcLB (evalCNF [[1, 5, 10], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11446

theorem s_K5_p_11448 : FcLB (evalCNF [[5, 10], [4, 13, 14], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11446

theorem s_K5_p_11449 : FcLB (evalCNF [[0, 6, 7], [4, 13, 14], [2, 6, 12, 13], [3, 7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4182

theorem s_K5_p_11450 : FcLB (evalCNF [[4, 13, 14], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11449

theorem s_K5_p_11451 : FcLB (evalCNF [[1, 5, 10], [4, 13, 14], [5, 6, 7], [6, 12, 13], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11445

theorem s_K5_p_11452 : FcLB (evalCNF [[1, 5, 10], [4, 13, 14], [6, 12, 13], [0, 5, 6, 7], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11451

theorem s_K5_p_11453 : FcLB (evalCNF [[5, 10], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11444

theorem s_K5_p_11454 : FcLB (evalCNF [[1, 5, 10], [4, 13, 14], [5, 6, 7], [2, 6, 12, 13], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11453

theorem s_K5_p_11455 : FcLB (evalCNF [[1, 5, 10], [4, 13, 14], [0, 5, 6, 7], [2, 6, 12, 13], [7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11454

theorem s_K5_p_11456 : FcLB (evalCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [3, 7, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_705

theorem s_K5_p_11457 : FcLB (evalCNF [[5, 10], [13, 14], [5, 6, 7], [2, 6, 12, 13], [3, 7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11456

theorem s_K5_p_11458 : FcLB (evalCNF [[13, 14], [1, 5, 10], [5, 6, 7], [2, 6, 12, 13], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11457

theorem s_K5_p_11459 : FcLB (evalCNF [[13, 14], [1, 5, 10], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11458

theorem s_K5_p_11460 : FcLB (evalCNF [[5, 10], [2, 6, 12], [5, 6, 7], [7, 10, 12]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_11081 s_K5_p_698

theorem s_K5_p_11461 : FcLB (evalCNF [[5, 10], [2, 6, 12], [5, 6, 7], [3, 7, 10, 12]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11460

theorem s_K5_p_11462 : FcLB (evalCNF [[1, 5, 10], [2, 6, 12], [5, 6, 7], [3, 7, 10, 12]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11461

theorem s_K5_p_11463 : FcLB (evalCNF [[1, 5, 10], [2, 6, 12], [0, 5, 6, 7], [3, 7, 10, 12]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11462

theorem s_K5_p_11464 : FcLB (evalCNF [[1, 5, 10], [2, 6, 12], [0, 5, 6, 7], [3, 7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11463

theorem s_K5_p_11465 : FcLB (evalCNF [[1, 5, 10], [0, 5, 6, 7], [2, 6, 12, 13], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11464

theorem s_K5_p_11466 : FcLB (evalCNF [[5, 10], [6, 13], [4, 13, 14], [5, 6, 7], [7, 10, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_697

theorem s_K5_p_11467 : FcLB (evalCNF [[5, 10], [2, 6, 13], [4, 13, 14], [5, 6, 7], [7, 10, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11466

theorem s_K5_p_11468 : FcLB (evalCNF [[6, 13], [13, 14], [7, 10, 14]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_684

theorem s_K5_p_11469 : FcLB (evalCNF [[6, 13], [13, 14], [5, 6, 7], [7, 10, 14]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_4238 s_K5_p_11468

theorem s_K5_p_11470 : FcLB (evalCNF [[6, 13], [4, 13, 14], [5, 6, 7], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11469

theorem s_K5_p_11471 : FcLB (evalCNF [[2, 6, 13], [4, 13, 14], [5, 6, 7], [7, 10, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11470

theorem s_K5_p_11472 : FcLB (evalCNF [[1, 5], [7, 14], [2, 6, 13], [4, 13, 14], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11262

theorem s_K5_p_11473 : FcLB (evalCNF [[6, 13], [1, 5, 10], [4, 13, 14], [5, 6, 7], [7, 10, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11466

theorem s_K5_p_11474 : FcLB (evalCNF [[5, 10], [5, 6, 7], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_655

theorem s_K5_p_11475 : FcLB (evalCNF [[4, 14], [5, 10], [5, 6, 7], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11474

theorem s_K5_p_11476 : FcLB (evalCNF [[4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11475

theorem s_K5_p_11477 : FcLB (evalCNF [[1, 5, 10], [4, 13, 14], [5, 6, 7], [7, 10, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11476

theorem s_K5_p_11478 : FcLB (evalCNF [[2, 13], [5, 7], [1, 5, 10], [4, 13, 14], [7, 10, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7402

theorem s_K5_p_11479 : FcLB (evalCNF [[2, 6], [4, 14], [5, 10], [5, 6, 7], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11475

theorem s_K5_p_11480 : FcLB (evalCNF [[2, 6], [4, 14], [5, 6, 7], [7, 10, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11481 : FcLB (evalCNF [[4, 14], [1, 5, 10], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4261

theorem s_K5_p_11482 : FcLB (evalCNF [[6], [4, 14], [1, 5, 10], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11481

theorem s_K5_p_11483 : FcLB (evalCNF [[4, 14], [5, 7], [1, 5, 10], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7408

theorem s_K5_p_11484 : FcLB (evalCNF [[2], [4, 14], [5, 7], [1, 5, 10], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11483

theorem s_K5_p_11485 : FcLB (evalCNF [[2, 6], [1, 5, 10], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11279

theorem s_K5_p_11486 : FcLB (evalCNF [[14], [2, 6], [1, 5, 10], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11485

theorem s_K5_p_11487 : FcLB (evalCNF [[2, 6], [5, 10], [5, 6, 7], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11474

theorem s_K5_p_11488 : FcLB (evalCNF [[2, 6], [1, 5, 10], [5, 6, 7], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11487

theorem s_K5_p_11489 : FcLB (evalCNF [[5, 10], [7, 10], [5, 6, 7]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_654

theorem s_K5_p_11490 : FcLB (evalCNF [[2, 6], [5, 10], [7, 10], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11489

theorem s_K5_p_11491 : FcLB (evalCNF [[2, 6], [7, 10], [1, 5, 10], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11490

theorem s_K5_p_11492 : FcLB (evalCNF [[4], [2, 6], [7, 10], [1, 5, 10], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11491

theorem s_K5_p_11493 : FcLB (evalCNF [[4, 14], [5, 10], [10, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11494 : FcLB (evalCNF [[6], [4, 14], [5, 10], [10, 14]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11493

theorem s_K5_p_11495 : FcLB (evalCNF [[4, 14], [5, 6], [5, 10], [10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_11496 : FcLB (evalCNF [[2, 6], [4, 14], [5, 6], [5, 10], [10, 14]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_11494 s_K5_p_11495

theorem s_K5_p_11497 : FcLB (evalCNF [[2, 6], [4, 14], [5, 6], [10, 14], [1, 5, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_11496

theorem s_K5_p_11498 : FcLB (evalCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]]) 10 :=
  have hn : isNormCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] = true := rfl
  have hr0_1 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 1 false = [[2, 6], [4, 14], [5, 10], [5, 6, 7], [7, 10, 14]] := rfl
  have hr1_1 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 1 true = [[2, 6], [4, 14], [5, 6, 7], [7, 10, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 6], [4, 14], [5, 6, 7], [7, 10, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 2 false = [[6], [4, 14], [1, 5, 10], [7, 10, 14]] := rfl
  have hn0_2 : isNormCNF [[6], [4, 14], [1, 5, 10], [7, 10, 14]] = true := rfl
  have hr1_2 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 2 true = [[4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] := rfl
  have hn1_2 : isNormCNF [[4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] = true := rfl
  have hr0_4 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 4 false = [[14], [2, 6], [1, 5, 10], [5, 6, 7]] := rfl
  have hn0_4 : isNormCNF [[14], [2, 6], [1, 5, 10], [5, 6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 4 true = [[2, 6], [1, 5, 10], [5, 6, 7], [7, 10, 14]] := rfl
  have hn1_4 : isNormCNF [[2, 6], [1, 5, 10], [5, 6, 7], [7, 10, 14]] = true := rfl
  have hr0_5 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 5 false = [[1, 10], [2, 6], [4, 14], [6, 7], [7, 10, 14]] := rfl
  have hn0_5 : isNormCNF [[1, 10], [2, 6], [4, 14], [6, 7], [7, 10, 14]] = true := rfl
  have hr1_5 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 5 true = [[2, 6], [4, 14], [7, 10, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 6], [4, 14], [7, 10, 14]] = true := rfl
  have hr0_6 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 6 false = [[2], [4, 14], [5, 7], [1, 5, 10], [7, 10, 14]] := rfl
  have hn0_6 : isNormCNF [[2], [4, 14], [5, 7], [1, 5, 10], [7, 10, 14]] = true := rfl
  have hr1_6 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 6 true = [[4, 14], [1, 5, 10], [7, 10, 14]] := rfl
  have hn1_6 : isNormCNF [[4, 14], [1, 5, 10], [7, 10, 14]] = true := rfl
  have hr0_7 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 7 false = [[2, 6], [4, 14], [5, 6], [10, 14], [1, 5, 10]] := rfl
  have hn0_7 : isNormCNF [[2, 6], [4, 14], [5, 6], [10, 14], [1, 5, 10]] = true := rfl
  have hr1_7 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 7 true = [[2, 6], [4, 14], [1, 5, 10]] := rfl
  have hn1_7 : isNormCNF [[2, 6], [4, 14], [1, 5, 10]] = true := rfl
  have hr0_10 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 10 false = [[1, 5], [2, 6], [4, 14], [7, 14], [5, 6, 7]] := rfl
  have hn0_10 : isNormCNF [[1, 5], [2, 6], [4, 14], [7, 14], [5, 6, 7]] = true := rfl
  have hr1_10 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 10 true = [[2, 6], [4, 14], [5, 6, 7]] := rfl
  have hn1_10 : isNormCNF [[2, 6], [4, 14], [5, 6, 7]] = true := rfl
  have hr0_14 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 14 false = [[4], [2, 6], [7, 10], [1, 5, 10], [5, 6, 7]] := rfl
  have hn0_14 : isNormCNF [[4], [2, 6], [7, 10], [1, 5, 10], [5, 6, 7]] = true := rfl
  have hr1_14 : restrictCNF [[2, 6], [4, 14], [1, 5, 10], [5, 6, 7], [7, 10, 14]] 14 true = [[2, 6], [1, 5, 10], [5, 6, 7]] := rfl
  have hn1_14 : isNormCNF [[2, 6], [1, 5, 10], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 6, 7, 10, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11479) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11479) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_11480) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_11480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11479) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11479) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11480) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11479) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_11479) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11480) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_5140)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11479) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11479) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11480) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11479) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11479) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11480) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_11479) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_11479) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_11480) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_11278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11479) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11479) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11480) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11480)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11482) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11482) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_11476) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_11476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11482) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11482) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11476) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11482) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11484) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11476) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_11476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11482) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11482) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11476) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_11482) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_11482) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_11476) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_11476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11482) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11482) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11476) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11476)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11486) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11486) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_11488) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_11488)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11486) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11486) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11488) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_11488)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11486) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11486) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11488) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11488)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_11486) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_11486) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_11488) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_11488)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11486) (fg_km4 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11492) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11488) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_11488)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_5140) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_5140) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_11484) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_5140)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_5140) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_5140) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11497) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_5140)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_5140) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_5140) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_11278) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_5140)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_5140) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_5140) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11492) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_5140)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11484) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11484) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_11497) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_11484)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_11484) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_11484) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_11278) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_11484)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11484) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11484) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11492) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11484)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_11497) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_11497) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_11278) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_11497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11497) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11497) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11492) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11497)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11278) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11278) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_11492) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_11278)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_11499 : FcLB (evalCNF [[5, 10], [13, 14], [2, 6, 13], [5, 6, 7], [7, 10, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_697

end FcKernel.Certs
