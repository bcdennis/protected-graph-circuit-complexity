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
import FcKernel.Certs.K5_p_c10
import FcKernel.Certs.K5_p_c12
import FcKernel.Certs.K5_p_c17
import FcKernel.Certs.K5_p_c18
import FcKernel.Certs.K5_p_c24

namespace FcKernel.Certs

theorem s_K5_p_6250 : FcLB (evalCNF [[13], [0, 5], [3, 10, 14], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6249

theorem s_K5_p_6251 : FcLB (evalCNF [[0, 5], [3, 10, 14], [5, 10, 11], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6244

theorem s_K5_p_6252 : FcLB (evalCNF [[11, 14], [3, 10, 14], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6234

theorem s_K5_p_6253 : FcLB (evalCNF [[0, 5], [11, 14], [3, 10, 14], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6252

theorem s_K5_p_6254 : FcLB (evalCNF [[2], [0, 5], [11, 14], [3, 10, 14], [5, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6253

theorem s_K5_p_6255 : FcLB (evalCNF [[2, 13], [10, 14], [5, 10, 11], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6243

theorem s_K5_p_6256 : FcLB (evalCNF [[0, 5], [2, 13], [10, 14], [5, 10, 11], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6255

theorem s_K5_p_6257 : FcLB (evalCNF [[0, 5], [2, 13], [5, 10, 11], [11, 13, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6258 : FcLB (evalCNF [[3, 14], [5, 11], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6259 : FcLB (evalCNF [[2, 13], [5, 11], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6260 : FcLB (evalCNF [[5], [3, 14]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1502

theorem s_K5_p_6261 : FcLB (evalCNF [[3, 14], [5, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6260

theorem s_K5_p_6262 : FcLB (evalCNF [[13], [3, 14], [5, 11]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6261

theorem s_K5_p_6263 : FcLB (evalCNF [[5], [2, 13]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1422

theorem s_K5_p_6264 : FcLB (evalCNF [[2, 13], [5, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6263

theorem s_K5_p_6265 : FcLB (evalCNF [[14], [2, 13], [5, 11]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6264

theorem s_K5_p_6266 : FcLB (evalCNF [[13], [14], [5, 11]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_521

theorem s_K5_p_6267 : FcLB (evalCNF [[2, 13], [3, 14], [5, 11], [11, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_6258 s_K5_p_6259 s_K5_p_6262 s_K5_p_6265 s_K5_p_6266

theorem s_K5_p_6268 : FcLB (evalCNF [[0, 5], [2, 13], [3, 14], [5, 11], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6267

theorem s_K5_p_6269 : FcLB (evalCNF [[3, 10], [11, 13], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6270 : FcLB (evalCNF [[0, 5], [11, 13], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6271 : FcLB (evalCNF [[3, 10], [11, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3061

theorem s_K5_p_6272 : FcLB (evalCNF [[5], [3, 10], [11, 13]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6271

theorem s_K5_p_6273 : FcLB (evalCNF [[0, 5], [11, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3064

theorem s_K5_p_6274 : FcLB (evalCNF [[10], [0, 5], [11, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6273

theorem s_K5_p_6275 : FcLB (evalCNF [[5], [10], [11, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_135

theorem s_K5_p_6276 : FcLB (evalCNF [[0, 5], [3, 10], [11, 13], [5, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_6269 s_K5_p_6270 s_K5_p_6272 s_K5_p_6274 s_K5_p_6275

theorem s_K5_p_6277 : FcLB (evalCNF [[0, 5], [2, 13], [3, 10], [11, 13], [5, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6276

theorem s_K5_p_6278 : FcLB (evalCNF [[2, 13], [10, 14], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6279 : FcLB (evalCNF [[5], [2, 13], [10, 14], [13, 14]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6278

theorem s_K5_p_6280 : FcLB (evalCNF [[2, 13], [5, 10], [10, 14], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6281 : FcLB (evalCNF [[0, 5], [2, 13], [5, 10], [10, 14], [13, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6279 s_K5_p_6280

theorem s_K5_p_6282 : FcLB (evalCNF [[0, 5], [2, 13], [5, 10], [13, 14], [3, 10, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6281

theorem s_K5_p_6283 : FcLB (evalCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]]) 10 :=
  have hn : isNormCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 0 false = [[5], [2, 13], [3, 10, 14], [11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[5], [2, 13], [3, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 0 true = [[2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] := rfl
  have hr0_2 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 2 false = [[13], [0, 5], [3, 10, 14], [5, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[13], [0, 5], [3, 10, 14], [5, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 2 true = [[0, 5], [3, 10, 14], [5, 10, 11], [11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5], [3, 10, 14], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 3 false = [[0, 5], [2, 13], [10, 14], [5, 10, 11], [11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 5], [2, 13], [10, 14], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 3 true = [[0, 5], [2, 13], [5, 10, 11], [11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5], [2, 13], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 5 false = [[0], [2, 13], [10, 11], [3, 10, 14], [11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0], [2, 13], [10, 11], [3, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 5 true = [[2, 13], [3, 10, 14], [11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 13], [3, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 10 false = [[0, 5], [2, 13], [3, 14], [5, 11], [11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 5], [2, 13], [3, 14], [5, 11], [11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 10 true = [[0, 5], [2, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5], [2, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 11 false = [[0, 5], [2, 13], [5, 10], [13, 14], [3, 10, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 5], [2, 13], [5, 10], [13, 14], [3, 10, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 11 true = [[0, 5], [2, 13], [3, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5], [2, 13], [3, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 13 false = [[2], [0, 5], [11, 14], [3, 10, 14], [5, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[2], [0, 5], [11, 14], [3, 10, 14], [5, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 13 true = [[0, 5], [3, 10, 14], [5, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5], [3, 10, 14], [5, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 14 false = [[0, 5], [2, 13], [3, 10], [11, 13], [5, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 5], [2, 13], [3, 10], [11, 13], [5, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] 14 true = [[0, 5], [2, 13], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5], [2, 13], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6242) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6242) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6245) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6242) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6242) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6245) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6242) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6247) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6245) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6242) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6242) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6245) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6242) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6242) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6245) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6242) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6242) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6245) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6242) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6242) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6245) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6245)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6250) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6250) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6251) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6250) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6250) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6251) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6250) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6250) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6251) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6250) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6250) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6251) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6250) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6254) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6251) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_6251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6250) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6250) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6251) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6251)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6256) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6256) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6257) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6256) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6256) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6257) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6268)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6256) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6256) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6257) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6256) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6256) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6257) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6256) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6256) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6257) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6277)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6247) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6247) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6268) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6247)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6247) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6247) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6282) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6247)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6247) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6247) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6254) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6247)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6247) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6247) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6277) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6247)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6268) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6268) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6282) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6268)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6268) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6268) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6254) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6268)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6268) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6268) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6277) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6268)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6282) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6282) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6254) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6282)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6282) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6282) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6277) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6282)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6254) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6254) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6277) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6254)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6284 : FcLB (evalCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6283

theorem s_K5_p_6285 : FcLB (evalCNF [[2, 12], [4, 14], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6286 : FcLB (evalCNF [[2, 12], [4, 11, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6285

theorem s_K5_p_6287 : FcLB (evalCNF [[5], [2, 12], [4, 11, 14], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6286

theorem s_K5_p_6288 : FcLB (evalCNF [[11, 14], [5, 10, 11], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_445

theorem s_K5_p_6289 : FcLB (evalCNF [[4, 11, 14], [5, 10, 11], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6288

theorem s_K5_p_6290 : FcLB (evalCNF [[2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6289

theorem s_K5_p_6291 : FcLB (evalCNF [[2, 12], [10, 11], [4, 11, 14], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4347

theorem s_K5_p_6292 : FcLB (evalCNF [[0], [2, 12], [10, 11], [4, 11, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6291

theorem s_K5_p_6293 : FcLB (evalCNF [[0, 5], [4, 11], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6294 : FcLB (evalCNF [[0, 5], [4, 11, 14], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6293

theorem s_K5_p_6295 : FcLB (evalCNF [[12], [0, 5], [4, 11, 14], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6294

theorem s_K5_p_6296 : FcLB (evalCNF [[0, 5], [4, 11, 14], [5, 10, 11], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6289

theorem s_K5_p_6297 : FcLB (evalCNF [[0, 5], [10, 14], [4, 11, 14], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6235

theorem s_K5_p_6298 : FcLB (evalCNF [[2], [0, 5], [10, 14], [4, 11, 14], [5, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6297

theorem s_K5_p_6299 : FcLB (evalCNF [[2, 12], [11, 14], [5, 10, 11], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6288

theorem s_K5_p_6300 : FcLB (evalCNF [[0, 5], [2, 12], [11, 14], [5, 10, 11], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6299

theorem s_K5_p_6301 : FcLB (evalCNF [[0, 5], [2, 12], [5, 10, 11], [10, 12, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6302 : FcLB (evalCNF [[4, 14], [5, 10], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6303 : FcLB (evalCNF [[2, 12], [5, 10], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6304 : FcLB (evalCNF [[5], [4, 14]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1984

theorem s_K5_p_6305 : FcLB (evalCNF [[4, 14], [5, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6304

theorem s_K5_p_6306 : FcLB (evalCNF [[12], [4, 14], [5, 10]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6305

theorem s_K5_p_6307 : FcLB (evalCNF [[5], [2, 12]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1932

theorem s_K5_p_6308 : FcLB (evalCNF [[2, 12], [5, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6307

theorem s_K5_p_6309 : FcLB (evalCNF [[14], [2, 12], [5, 10]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6308

theorem s_K5_p_6310 : FcLB (evalCNF [[12], [14], [5, 10]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_538

theorem s_K5_p_6311 : FcLB (evalCNF [[2, 12], [4, 14], [5, 10], [10, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_6302 s_K5_p_6303 s_K5_p_6306 s_K5_p_6309 s_K5_p_6310

theorem s_K5_p_6312 : FcLB (evalCNF [[0, 5], [2, 12], [4, 14], [5, 10], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6311

theorem s_K5_p_6313 : FcLB (evalCNF [[4, 11], [10, 12], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6314 : FcLB (evalCNF [[0, 5], [10, 12], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6315 : FcLB (evalCNF [[4], [10, 12]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_461

theorem s_K5_p_6316 : FcLB (evalCNF [[4, 11], [10, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6315

theorem s_K5_p_6317 : FcLB (evalCNF [[5], [4, 11], [10, 12]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6316

theorem s_K5_p_6318 : FcLB (evalCNF [[0, 5], [10, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3111

theorem s_K5_p_6319 : FcLB (evalCNF [[11], [0, 5], [10, 12]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6318

theorem s_K5_p_6320 : FcLB (evalCNF [[5], [11], [10, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_462

theorem s_K5_p_6321 : FcLB (evalCNF [[0, 5], [4, 11], [10, 12], [5, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_6313 s_K5_p_6314 s_K5_p_6317 s_K5_p_6319 s_K5_p_6320

theorem s_K5_p_6322 : FcLB (evalCNF [[0, 5], [2, 12], [4, 11], [10, 12], [5, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6321

theorem s_K5_p_6323 : FcLB (evalCNF [[2, 12], [11, 14], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6324 : FcLB (evalCNF [[5], [2, 12], [11, 14], [12, 14]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6323

theorem s_K5_p_6325 : FcLB (evalCNF [[2, 12], [5, 11], [11, 14], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6326 : FcLB (evalCNF [[0, 5], [2, 12], [5, 11], [11, 14], [12, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6324 s_K5_p_6325

theorem s_K5_p_6327 : FcLB (evalCNF [[0, 5], [2, 12], [5, 11], [12, 14], [4, 11, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6326

theorem s_K5_p_6328 : FcLB (evalCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]]) 10 :=
  have hn : isNormCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 0 false = [[5], [2, 12], [4, 11, 14], [10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[5], [2, 12], [4, 11, 14], [10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 0 true = [[2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hr0_2 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 2 false = [[12], [0, 5], [4, 11, 14], [5, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[12], [0, 5], [4, 11, 14], [5, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 2 true = [[0, 5], [4, 11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5], [4, 11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 4 false = [[0, 5], [2, 12], [11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 5], [2, 12], [11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 4 true = [[0, 5], [2, 12], [5, 10, 11], [10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 5], [2, 12], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 5 false = [[0], [2, 12], [10, 11], [4, 11, 14], [10, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[0], [2, 12], [10, 11], [4, 11, 14], [10, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 5 true = [[2, 12], [4, 11, 14], [10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 12], [4, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 10 false = [[0, 5], [2, 12], [5, 11], [12, 14], [4, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 5], [2, 12], [5, 11], [12, 14], [4, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 10 true = [[0, 5], [2, 12], [4, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5], [2, 12], [4, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 11 false = [[0, 5], [2, 12], [4, 14], [5, 10], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 5], [2, 12], [4, 14], [5, 10], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 11 true = [[0, 5], [2, 12], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5], [2, 12], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 12 false = [[2], [0, 5], [10, 14], [4, 11, 14], [5, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[2], [0, 5], [10, 14], [4, 11, 14], [5, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 12 true = [[0, 5], [4, 11, 14], [5, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5], [4, 11, 14], [5, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 14 false = [[0, 5], [2, 12], [4, 11], [10, 12], [5, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 5], [2, 12], [4, 11], [10, 12], [5, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [10, 12, 14]] 14 true = [[0, 5], [2, 12], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5], [2, 12], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6287) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6287) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6290) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6287) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6287) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6290) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6287) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6292) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6290) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6287) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6287) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6290) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6287) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6287) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6290) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6287) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6287) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6290) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6287) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6287) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6290) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6290)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6295) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6295) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6296) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6295) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6295) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6296) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6295) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6295) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6296) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6295) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6295) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6296) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6295) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6298) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6296) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_6296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6295) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6295) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6296) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6296)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6300) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6300) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6301) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6300) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6300) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6301) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6300) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6300) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6301) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6300) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6300) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6301) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6300) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6300) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6301) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6322)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6292) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6292) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6327) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6292) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6292) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6312) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6292) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6292) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6298) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6292) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6292) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6322) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6292)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6327) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6327) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6312) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6327) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6327) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6298) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6327)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6327) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6327) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6322) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6327)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6312) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6312) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6298) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6312) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6312) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6322) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6312)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6298) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6298) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6322) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6298)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6329 : FcLB (evalCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6328

theorem s_K5_p_6330 : FcLB (evalCNF [[2, 12, 13], [5, 10, 11], [10, 12, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6201

theorem s_K5_p_6331 : FcLB (evalCNF [[0, 5], [2, 12, 13], [5, 10, 11], [10, 12, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6330

theorem s_K5_p_6332 : FcLB (evalCNF [[2, 12, 13], [5, 10, 11], [11, 13, 14], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6216

theorem s_K5_p_6333 : FcLB (evalCNF [[0, 5], [2, 12, 13], [5, 10, 11], [11, 13, 14], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6332

theorem s_K5_p_6334 : FcLB (evalCNF [[5, 11], [12, 13], [12, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_282

theorem s_K5_p_6335 : FcLB (evalCNF [[0, 5], [5, 11], [12, 13], [12, 14], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_288 s_K5_p_6334

theorem s_K5_p_6336 : FcLB (evalCNF [[0, 5], [5, 11], [12, 13], [12, 14], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6335

theorem s_K5_p_6337 : FcLB (evalCNF [[0, 5], [5, 11], [12, 13], [3, 12, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6336

theorem s_K5_p_6338 : FcLB (evalCNF [[0, 5], [5, 11], [2, 12, 13], [3, 12, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6337

theorem s_K5_p_6339 : FcLB (evalCNF [[5, 10], [12, 13], [13, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_480

theorem s_K5_p_6340 : FcLB (evalCNF [[0, 5], [5, 10], [12, 13], [13, 14], [10, 12, 14]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_644 s_K5_p_6339

theorem s_K5_p_6341 : FcLB (evalCNF [[0, 5], [5, 10], [12, 13], [4, 13, 14], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6340

theorem s_K5_p_6342 : FcLB (evalCNF [[0, 5], [5, 10], [12, 13], [4, 13, 14], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6341

theorem s_K5_p_6343 : FcLB (evalCNF [[0, 5], [5, 10], [2, 12, 13], [4, 13, 14], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6342

theorem s_K5_p_6344 : FcLB (evalCNF [[10, 12], [11, 13], [12, 13], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6345 : FcLB (evalCNF [[0, 5], [10, 12], [11, 13], [12, 13], [5, 10, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_548 s_K5_p_6344

theorem s_K5_p_6346 : FcLB (evalCNF [[5], [10, 12], [11, 13]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1063

theorem s_K5_p_6347 : FcLB (evalCNF [[0, 5], [10, 12], [11, 13], [5, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_549 s_K5_p_6270 s_K5_p_6346 s_K5_p_6274 s_K5_p_6275

theorem s_K5_p_6348 : FcLB (evalCNF [[0, 5], [10, 12], [11, 13], [2, 12, 13], [5, 10, 11]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6345 s_K5_p_6347

theorem s_K5_p_6349 : FcLB (evalCNF [[0, 5], [10, 12], [2, 12, 13], [4, 11, 13], [5, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6348

theorem s_K5_p_6350 : FcLB (evalCNF [[0, 5], [2, 12, 13], [3, 10, 12], [4, 11, 13], [5, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6349

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6351 : FcLB (evalCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]]) 13 :=
  have hn : isNormCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 0 false = [[5], [2, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[5], [2, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 0 true = [[2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hr0_2 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 2 false = [[0, 5], [12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 5], [12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 2 true = [[0, 5], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 3 false = [[0, 5], [2, 12, 13], [5, 10, 11], [10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 5], [2, 12, 13], [5, 10, 11], [10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 3 true = [[0, 5], [2, 12, 13], [5, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5], [2, 12, 13], [5, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 4 false = [[0, 5], [2, 12, 13], [5, 10, 11], [11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 5], [2, 12, 13], [5, 10, 11], [11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 4 true = [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 5 false = [[0], [10, 11], [2, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0], [10, 11], [2, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 5 true = [[2, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 10 false = [[0, 5], [5, 11], [2, 12, 13], [3, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 5], [5, 11], [2, 12, 13], [3, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 10 true = [[0, 5], [2, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5], [2, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 11 false = [[0, 5], [5, 10], [2, 12, 13], [4, 13, 14], [3, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 5], [5, 10], [2, 12, 13], [4, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 11 true = [[0, 5], [2, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5], [2, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 12 false = [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 12 true = [[0, 5], [5, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5], [5, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 13 false = [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 5], [2, 12], [4, 11, 14], [5, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 13 true = [[0, 5], [5, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5], [5, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 14 false = [[0, 5], [2, 12, 13], [3, 10, 12], [4, 11, 13], [5, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 5], [2, 12, 13], [3, 10, 12], [4, 11, 13], [5, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] 14 true = [[0, 5], [2, 12, 13], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5], [2, 12, 13], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6231) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6231) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6231) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6232) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6231) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6231) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6231) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6231) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6231) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6229) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6231) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6231)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6239) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6239) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6239) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6239) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6239) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6239) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6284)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6239) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6233) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6239) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6239)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6331) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6331) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6333) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6331) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6331) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6232) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6331) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6331) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6338)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6331) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6331) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6331) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6331) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6284) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6284)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6331) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6331) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6329) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6331) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6331) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6350) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6350)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6333) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6333) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6232) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6333) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6333) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6333) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6333) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6343)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6333) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6333) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6284) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6333) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6333) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6329) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6333) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6333) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6350) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6350)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6232) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6232) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6232) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6232) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6232) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6232) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6284) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6232) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6232) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6329) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6232) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6232) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6350) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6232)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6338)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6284) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6338)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6329) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6338)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6350) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6338)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6284) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6343)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6329) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6343)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6343) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6350) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6343)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6284) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6284) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6329) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6284)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6284) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6284) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6350) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6284)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6329) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6329) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6350) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6329)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6352 : FcLB (evalCNF [[3, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6227

theorem s_K5_p_6353 : FcLB (evalCNF [[5], [3, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6352

theorem s_K5_p_6354 : FcLB (evalCNF [[3, 12, 14], [5, 9, 11], [9, 12, 13], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6202

theorem s_K5_p_6355 : FcLB (evalCNF [[3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6354

theorem s_K5_p_6356 : FcLB (evalCNF [[0], [9, 11], [3, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2508

theorem s_K5_p_6357 : FcLB (evalCNF [[0, 5], [3, 12, 14], [5, 9, 11], [9, 12, 13], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6354

theorem s_K5_p_6358 : FcLB (evalCNF [[12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6202

theorem s_K5_p_6359 : FcLB (evalCNF [[0, 5], [12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6358

theorem s_K5_p_6360 : FcLB (evalCNF [[9, 13], [4, 11, 13], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6149

theorem s_K5_p_6361 : FcLB (evalCNF [[2, 9, 13], [4, 11, 13], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6360

theorem s_K5_p_6362 : FcLB (evalCNF [[0, 5], [2, 9, 13], [4, 11, 13], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6361

theorem s_K5_p_6363 : FcLB (evalCNF [[0, 5], [2, 9, 13], [5, 9, 11], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6362

theorem s_K5_p_6364 : FcLB (evalCNF [[0, 5], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6363

theorem s_K5_p_6365 : FcLB (evalCNF [[3, 12, 14], [5, 9, 11], [11, 13, 14], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6211

theorem s_K5_p_6366 : FcLB (evalCNF [[0, 5], [3, 12, 14], [5, 9, 11], [11, 13, 14], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6365

theorem s_K5_p_6367 : FcLB (evalCNF [[5], [12, 14], [13, 14], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_285

theorem s_K5_p_6368 : FcLB (evalCNF [[5, 9], [12, 14], [13, 14], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_285

theorem s_K5_p_6369 : FcLB (evalCNF [[0, 5], [5, 9], [12, 14], [13, 14], [9, 12, 13]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6367 s_K5_p_6368

theorem s_K5_p_6370 : FcLB (evalCNF [[0, 5], [5, 9], [12, 14], [4, 13, 14], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6369

theorem s_K5_p_6371 : FcLB (evalCNF [[0, 5], [5, 9], [3, 12, 14], [4, 13, 14], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6370

theorem s_K5_p_6372 : FcLB (evalCNF [[0, 5], [5, 9], [3, 12, 14], [4, 13, 14], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6371

theorem s_K5_p_6373 : FcLB (evalCNF [[3, 14], [2, 9, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6240

theorem s_K5_p_6374 : FcLB (evalCNF [[5], [3, 14], [2, 9, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6373

theorem s_K5_p_6375 : FcLB (evalCNF [[9, 13], [5, 9, 11], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9

theorem s_K5_p_6376 : FcLB (evalCNF [[3, 14], [9, 13], [5, 9, 11], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6375

theorem s_K5_p_6377 : FcLB (evalCNF [[3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6376

theorem s_K5_p_6378 : FcLB (evalCNF [[3, 14], [9, 11], [2, 9, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1531

theorem s_K5_p_6379 : FcLB (evalCNF [[0], [3, 14], [9, 11], [2, 9, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6378

theorem s_K5_p_6380 : FcLB (evalCNF [[0, 5], [3, 14], [9, 13], [5, 9, 11], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6376

theorem s_K5_p_6381 : FcLB (evalCNF [[0, 5], [3, 14], [5, 9, 11], [11, 13, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6382 : FcLB (evalCNF [[2, 9], [11, 14], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6383 : FcLB (evalCNF [[0, 5], [11, 14], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6384 : FcLB (evalCNF [[2, 9], [11, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1853

theorem s_K5_p_6385 : FcLB (evalCNF [[5], [2, 9], [11, 14]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6384

theorem s_K5_p_6386 : FcLB (evalCNF [[0, 5], [11, 14]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1856

theorem s_K5_p_6387 : FcLB (evalCNF [[9], [0, 5], [11, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6386

theorem s_K5_p_6388 : FcLB (evalCNF [[5], [9], [11, 14]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_145

theorem s_K5_p_6389 : FcLB (evalCNF [[0, 5], [2, 9], [11, 14], [5, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_6382 s_K5_p_6383 s_K5_p_6385 s_K5_p_6387 s_K5_p_6388

theorem s_K5_p_6390 : FcLB (evalCNF [[0, 5], [2, 9], [3, 14], [11, 14], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6389

theorem s_K5_p_6391 : FcLB (evalCNF [[0, 5], [2, 9], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6392 : FcLB (evalCNF [[0, 5], [2, 9, 13], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6391

theorem s_K5_p_6393 : FcLB (evalCNF [[14], [0, 5], [2, 9, 13], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6392

theorem s_K5_p_6394 : FcLB (evalCNF [[2, 9, 13], [5, 9, 11], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6375

theorem s_K5_p_6395 : FcLB (evalCNF [[0, 5], [2, 9, 13], [5, 9, 11], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6394

theorem s_K5_p_6396 : FcLB (evalCNF [[11, 13], [2, 9, 13], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6149

theorem s_K5_p_6397 : FcLB (evalCNF [[0, 5], [11, 13], [2, 9, 13], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6396

theorem s_K5_p_6398 : FcLB (evalCNF [[3], [0, 5], [11, 13], [2, 9, 13], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6397

theorem s_K5_p_6399 : FcLB (evalCNF [[3, 14], [9, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6400 : FcLB (evalCNF [[5], [3, 14], [9, 13], [13, 14]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6399

theorem s_K5_p_6401 : FcLB (evalCNF [[3, 14], [5, 9], [9, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6402 : FcLB (evalCNF [[0, 5], [3, 14], [5, 9], [9, 13], [13, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6400 s_K5_p_6401

theorem s_K5_p_6403 : FcLB (evalCNF [[0, 5], [3, 14], [5, 9], [13, 14], [2, 9, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6402

theorem s_K5_p_6404 : FcLB (evalCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]]) 10 :=
  have hn : isNormCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 0 false = [[5], [3, 14], [2, 9, 13], [11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[5], [3, 14], [2, 9, 13], [11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 0 true = [[3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] := rfl
  have hr0_2 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 2 false = [[0, 5], [3, 14], [9, 13], [5, 9, 11], [11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 5], [3, 14], [9, 13], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 2 true = [[0, 5], [3, 14], [5, 9, 11], [11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5], [3, 14], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 3 false = [[14], [0, 5], [2, 9, 13], [5, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[14], [0, 5], [2, 9, 13], [5, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 3 true = [[0, 5], [2, 9, 13], [5, 9, 11], [11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5], [2, 9, 13], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 5 false = [[0], [3, 14], [9, 11], [2, 9, 13], [11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0], [3, 14], [9, 11], [2, 9, 13], [11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 5 true = [[3, 14], [2, 9, 13], [11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[3, 14], [2, 9, 13], [11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 9 false = [[0, 5], [2, 13], [3, 14], [5, 11], [11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 5], [2, 13], [3, 14], [5, 11], [11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 9 true = [[0, 5], [3, 14], [11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5], [3, 14], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 11 false = [[0, 5], [3, 14], [5, 9], [13, 14], [2, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 5], [3, 14], [5, 9], [13, 14], [2, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 11 true = [[0, 5], [3, 14], [2, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 5], [3, 14], [2, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 13 false = [[0, 5], [2, 9], [3, 14], [11, 14], [5, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 5], [2, 9], [3, 14], [11, 14], [5, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 13 true = [[0, 5], [3, 14], [5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5], [3, 14], [5, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 14 false = [[3], [0, 5], [11, 13], [2, 9, 13], [5, 9, 11]] := rfl
  have hn0_14 : isNormCNF [[3], [0, 5], [11, 13], [2, 9, 13], [5, 9, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] 14 true = [[0, 5], [2, 9, 13], [5, 9, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5], [2, 9, 13], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6374) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6374) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6377) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6374) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6374) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6377) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6374) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6379) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6377) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6374) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6374) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6377) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6374) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6374) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6377) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6374) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6374) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6377) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6374) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6374) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6377) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6377)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6380) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6380) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6381) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6380) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6380) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6381) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6380) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6380) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6381) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6268)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6380) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6380) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6381) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6381)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6380) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6380) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6381) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6380) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6380) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6381) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6381)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6393) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6393) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6395) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6395)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6393) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6393) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6395) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6395)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6393) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6393) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6395) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6395)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6393) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6393) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6395) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6395)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6393) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6398) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6395) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_6395)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6379) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6379) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6268) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6379) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6379) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6403) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6379) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6379) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6390) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6379) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6379) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6398) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6379)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6268) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6268) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6403) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6268)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6268) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6268) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6390) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6268)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6268) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6268) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6398) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6268)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6403) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6403) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6390) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6403) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6403) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6398) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6403)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6390) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6390) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6398) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6390)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6405 : FcLB (evalCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6404

theorem s_K5_p_6406 : FcLB (evalCNF [[9, 12], [11, 14], [12, 14], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6407 : FcLB (evalCNF [[0, 5], [9, 12], [11, 14], [12, 14], [5, 9, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_374 s_K5_p_6406

theorem s_K5_p_6408 : FcLB (evalCNF [[5], [9, 12], [11, 14]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1056

theorem s_K5_p_6409 : FcLB (evalCNF [[0, 5], [9, 12], [11, 14], [5, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_375 s_K5_p_6383 s_K5_p_6408 s_K5_p_6387 s_K5_p_6388

theorem s_K5_p_6410 : FcLB (evalCNF [[0, 5], [9, 12], [11, 14], [3, 12, 14], [5, 9, 11]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6407 s_K5_p_6409

theorem s_K5_p_6411 : FcLB (evalCNF [[0, 5], [9, 12], [3, 12, 14], [4, 11, 14], [5, 9, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6410

theorem s_K5_p_6412 : FcLB (evalCNF [[0, 5], [2, 9, 12], [3, 12, 14], [4, 11, 14], [5, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6411

theorem s_K5_p_6413 : FcLB (evalCNF [[3, 12], [4, 13], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6414 : FcLB (evalCNF [[3, 12], [4, 11, 13], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6413

theorem s_K5_p_6415 : FcLB (evalCNF [[5], [3, 12], [4, 11, 13], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6414

theorem s_K5_p_6416 : FcLB (evalCNF [[4, 11, 13], [5, 9, 11], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6147

theorem s_K5_p_6417 : FcLB (evalCNF [[3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6416

theorem s_K5_p_6418 : FcLB (evalCNF [[3, 12], [9, 11], [4, 11, 13], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_4529

theorem s_K5_p_6419 : FcLB (evalCNF [[0], [3, 12], [9, 11], [4, 11, 13], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6418

theorem s_K5_p_6420 : FcLB (evalCNF [[0, 5], [4, 11], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6421 : FcLB (evalCNF [[0, 5], [4, 11, 13], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6420

theorem s_K5_p_6422 : FcLB (evalCNF [[12], [0, 5], [4, 11, 13], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6421

theorem s_K5_p_6423 : FcLB (evalCNF [[0, 5], [4, 11, 13], [5, 9, 11], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6416

theorem s_K5_p_6424 : FcLB (evalCNF [[0, 5], [9, 13], [4, 11, 13], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6360

theorem s_K5_p_6425 : FcLB (evalCNF [[3], [0, 5], [9, 13], [4, 11, 13], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6424

theorem s_K5_p_6426 : FcLB (evalCNF [[3, 12], [11, 13], [5, 9, 11], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6147

theorem s_K5_p_6427 : FcLB (evalCNF [[0, 5], [3, 12], [11, 13], [5, 9, 11], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6426

theorem s_K5_p_6428 : FcLB (evalCNF [[0, 5], [3, 12], [5, 9, 11], [9, 12, 13]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6429 : FcLB (evalCNF [[4, 13], [5, 9], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6430 : FcLB (evalCNF [[3, 12], [5, 9], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6431 : FcLB (evalCNF [[5], [4, 13]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1997

theorem s_K5_p_6432 : FcLB (evalCNF [[4, 13], [5, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6431

theorem s_K5_p_6433 : FcLB (evalCNF [[12], [4, 13], [5, 9]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6432

theorem s_K5_p_6434 : FcLB (evalCNF [[5], [3, 12]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3221

theorem s_K5_p_6435 : FcLB (evalCNF [[3, 12], [5, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6434

theorem s_K5_p_6436 : FcLB (evalCNF [[13], [3, 12], [5, 9]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6435

theorem s_K5_p_6437 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_K5_p_6438 : FcLB (evalCNF [[5, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6437

theorem s_K5_p_6439 : FcLB (evalCNF [[13], [5, 9]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6438

theorem s_K5_p_6440 : FcLB (evalCNF [[12], [13], [5, 9]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6439

theorem s_K5_p_6441 : FcLB (evalCNF [[3, 12], [4, 13], [5, 9], [9, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_6429 s_K5_p_6430 s_K5_p_6433 s_K5_p_6436 s_K5_p_6440

theorem s_K5_p_6442 : FcLB (evalCNF [[0, 5], [3, 12], [4, 13], [5, 9], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6441

theorem s_K5_p_6443 : FcLB (evalCNF [[4, 11], [9, 12], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6444 : FcLB (evalCNF [[0, 5], [9, 12], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6445 : FcLB (evalCNF [[4], [9, 12]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_256

theorem s_K5_p_6446 : FcLB (evalCNF [[4, 11], [9, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6445

theorem s_K5_p_6447 : FcLB (evalCNF [[5], [4, 11], [9, 12]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6446

theorem s_K5_p_6448 : FcLB (evalCNF [[0, 5], [9, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1988

theorem s_K5_p_6449 : FcLB (evalCNF [[11], [0, 5], [9, 12]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6448

theorem s_K5_p_6450 : FcLB (evalCNF [[5], [11], [9, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_257

theorem s_K5_p_6451 : FcLB (evalCNF [[0, 5], [4, 11], [9, 12], [5, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_6443 s_K5_p_6444 s_K5_p_6447 s_K5_p_6449 s_K5_p_6450

theorem s_K5_p_6452 : FcLB (evalCNF [[0, 5], [3, 12], [4, 11], [9, 12], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6451

theorem s_K5_p_6453 : FcLB (evalCNF [[3, 12], [11, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6454 : FcLB (evalCNF [[5], [3, 12], [11, 13], [12, 13]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6453

theorem s_K5_p_6455 : FcLB (evalCNF [[3, 12], [5, 11], [11, 13], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6456 : FcLB (evalCNF [[0, 5], [3, 12], [5, 11], [11, 13], [12, 13]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6454 s_K5_p_6455

theorem s_K5_p_6457 : FcLB (evalCNF [[0, 5], [3, 12], [5, 11], [12, 13], [4, 11, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6456

theorem s_K5_p_6458 : FcLB (evalCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]]) 10 :=
  have hn : isNormCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 0 false = [[5], [3, 12], [4, 11, 13], [9, 12, 13]] := rfl
  have hn0_0 : isNormCNF [[5], [3, 12], [4, 11, 13], [9, 12, 13]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 0 true = [[3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] := rfl
  have hr0_3 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 3 false = [[12], [0, 5], [4, 11, 13], [5, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[12], [0, 5], [4, 11, 13], [5, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 3 true = [[0, 5], [4, 11, 13], [5, 9, 11], [9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 5], [4, 11, 13], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 4 false = [[0, 5], [3, 12], [11, 13], [5, 9, 11], [9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[0, 5], [3, 12], [11, 13], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 4 true = [[0, 5], [3, 12], [5, 9, 11], [9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 5], [3, 12], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 5 false = [[0], [3, 12], [9, 11], [4, 11, 13], [9, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[0], [3, 12], [9, 11], [4, 11, 13], [9, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 5 true = [[3, 12], [4, 11, 13], [9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 12], [4, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 9 false = [[0, 5], [3, 12], [5, 11], [12, 13], [4, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[0, 5], [3, 12], [5, 11], [12, 13], [4, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 9 true = [[0, 5], [3, 12], [4, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[0, 5], [3, 12], [4, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 11 false = [[0, 5], [3, 12], [4, 13], [5, 9], [9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 5], [3, 12], [4, 13], [5, 9], [9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 11 true = [[0, 5], [3, 12], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 5], [3, 12], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 12 false = [[3], [0, 5], [9, 13], [4, 11, 13], [5, 9, 11]] := rfl
  have hn0_12 : isNormCNF [[3], [0, 5], [9, 13], [4, 11, 13], [5, 9, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 12 true = [[0, 5], [4, 11, 13], [5, 9, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5], [4, 11, 13], [5, 9, 11]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 13 false = [[0, 5], [3, 12], [4, 11], [9, 12], [5, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 5], [3, 12], [4, 11], [9, 12], [5, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [9, 12, 13]] 13 true = [[0, 5], [3, 12], [5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5], [3, 12], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 5, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6415) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6415) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6417) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6415) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6415) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6417) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6415) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6419) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6417) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6415) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6415) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6417) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6415) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6415) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6417) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6415) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6415) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6417) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6415) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6415) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6417) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6417)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6422) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6422) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6423) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6422) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6422) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6423) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6422) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6422) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6423) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6422) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6422) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6423) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6422) (fg_km4 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6425) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6423) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_6423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6422) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6422) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6423) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6423)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6427) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6427) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6428) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6428)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6427) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6427) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6428) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6428)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6427) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6427) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6428) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6442)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6427) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6427) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6428) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6428)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6427) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6427) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6428) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6452)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6419) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6419) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6457) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6419) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6419) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6442) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6419) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6419) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6425) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6419) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6419) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6452) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6419)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6457) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6457) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6442) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6457) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6457) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6425) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6457) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6457) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6452) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6457)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6442) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6442) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6425) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6442)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6442) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6442) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6452) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6442)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6425) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6425) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6452) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6425)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6459 : FcLB (evalCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6458

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6460 : FcLB (evalCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]]) 13 :=
  have hn : isNormCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 0 false = [[5], [3, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[5], [3, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 0 true = [[3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hr0_2 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 2 false = [[0, 5], [3, 12, 14], [5, 9, 11], [9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 5], [3, 12, 14], [5, 9, 11], [9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 2 true = [[0, 5], [3, 12, 14], [5, 9, 11], [4, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5], [3, 12, 14], [5, 9, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 3 false = [[0, 5], [12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 5], [12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 3 true = [[0, 5], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 4 false = [[0, 5], [3, 12, 14], [5, 9, 11], [11, 13, 14], [2, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[0, 5], [3, 12, 14], [5, 9, 11], [11, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 4 true = [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 5 false = [[0], [9, 11], [3, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0], [9, 11], [3, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 5 true = [[3, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[3, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 9 false = [[0, 5], [5, 11], [2, 12, 13], [3, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 5], [5, 11], [2, 12, 13], [3, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 9 true = [[0, 5], [3, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5], [3, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 11 false = [[0, 5], [5, 9], [3, 12, 14], [4, 13, 14], [2, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 5], [5, 9], [3, 12, 14], [4, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 11 true = [[0, 5], [3, 12, 14], [2, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 5], [3, 12, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 12 false = [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 12 true = [[0, 5], [5, 9, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5], [5, 9, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 13 false = [[0, 5], [2, 9, 12], [3, 12, 14], [4, 11, 14], [5, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 5], [2, 9, 12], [3, 12, 14], [4, 11, 14], [5, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 13 true = [[0, 5], [3, 12, 14], [5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5], [3, 12, 14], [5, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 14 false = [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [2, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 5], [3, 12], [4, 11, 13], [5, 9, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] 14 true = [[0, 5], [5, 9, 11], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 5], [5, 9, 11], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6355) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6355) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6355) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6356) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6355) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_6355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6355) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6355) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6355) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6355) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6355)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6353) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6355) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6355)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6357) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6357) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6359) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6357) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6357) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6366) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6357) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6357) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6356) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6357) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6357) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6338)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6357) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6357) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6357) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6357) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6405) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6357) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6357) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6412) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6412)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6357) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6357) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6459) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6357)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6359) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6359) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6364) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6359) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6359) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6364) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6359) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6359) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6364) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6359) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6359) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6364) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6359) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6359) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6364) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6359) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6359) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6364) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6364)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6359) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6359) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6364) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6459)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6366) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6366) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6356) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6366) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6366) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6366) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6366) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6366) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6366) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6405) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6366)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6366) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6366) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6412) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6412)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6366) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6366) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6459) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6459)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6356) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6356) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6356) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6356) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6356) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6356) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6405) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6356) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6356) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6412) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6356) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6356) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6459) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6356)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6338)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6405) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6338)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6412) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6338)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6338) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6459) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6338)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6405) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6412) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6372) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6459) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6372)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6405) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6405) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6412) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6405) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6405) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6459) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6405)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6412) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6412) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6459) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6412)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6461 : FcLB (evalCNF [[2, 12, 13], [4, 13, 14], [3, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6226

theorem s_K5_p_6462 : FcLB (evalCNF [[4, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6461

theorem s_K5_p_6463 : FcLB (evalCNF [[5], [4, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6462

theorem s_K5_p_6464 : FcLB (evalCNF [[4, 13, 14], [5, 9, 10], [9, 12, 13], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6196

theorem s_K5_p_6465 : FcLB (evalCNF [[4, 13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6464

theorem s_K5_p_6466 : FcLB (evalCNF [[0], [9, 10], [4, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2651

theorem s_K5_p_6467 : FcLB (evalCNF [[0, 5], [4, 13, 14], [5, 9, 10], [9, 12, 13], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6464

theorem s_K5_p_6468 : FcLB (evalCNF [[4, 13, 14], [5, 9, 10], [10, 12, 14], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6196

theorem s_K5_p_6469 : FcLB (evalCNF [[0, 5], [4, 13, 14], [5, 9, 10], [10, 12, 14], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6468

theorem s_K5_p_6470 : FcLB (evalCNF [[13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6217

theorem s_K5_p_6471 : FcLB (evalCNF [[0, 5], [13, 14], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6470

theorem s_K5_p_6472 : FcLB (evalCNF [[9, 12], [3, 10, 12], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6132

theorem s_K5_p_6473 : FcLB (evalCNF [[2, 9, 12], [3, 10, 12], [5, 9, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6472

theorem s_K5_p_6474 : FcLB (evalCNF [[0, 5], [2, 9, 12], [3, 10, 12], [5, 9, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6473

theorem s_K5_p_6475 : FcLB (evalCNF [[0, 5], [2, 9, 12], [5, 9, 10], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6474

theorem s_K5_p_6476 : FcLB (evalCNF [[0, 5], [5, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6475

theorem s_K5_p_6477 : FcLB (evalCNF [[9, 13], [10, 14], [13, 14], [5, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6478 : FcLB (evalCNF [[0, 5], [9, 13], [10, 14], [13, 14], [5, 9, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_765 s_K5_p_6477

theorem s_K5_p_6479 : FcLB (evalCNF [[0, 5], [10, 14], [5, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6480 : FcLB (evalCNF [[5], [9, 13], [10, 14]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1050

theorem s_K5_p_6481 : FcLB (evalCNF [[0, 5], [10, 14]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1388

theorem s_K5_p_6482 : FcLB (evalCNF [[9], [0, 5], [10, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6481

theorem s_K5_p_6483 : FcLB (evalCNF [[5], [9], [10, 14]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_100

theorem s_K5_p_6484 : FcLB (evalCNF [[0, 5], [9, 13], [10, 14], [5, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_766 s_K5_p_6479 s_K5_p_6480 s_K5_p_6482 s_K5_p_6483

theorem s_K5_p_6485 : FcLB (evalCNF [[0, 5], [9, 13], [10, 14], [4, 13, 14], [5, 9, 10]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6478 s_K5_p_6484

theorem s_K5_p_6486 : FcLB (evalCNF [[0, 5], [9, 13], [3, 10, 14], [4, 13, 14], [5, 9, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6485

theorem s_K5_p_6487 : FcLB (evalCNF [[0, 5], [2, 9, 13], [3, 10, 14], [4, 13, 14], [5, 9, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6486

theorem s_K5_p_6488 : FcLB (evalCNF [[4, 14], [2, 9, 12], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6285

theorem s_K5_p_6489 : FcLB (evalCNF [[5], [4, 14], [2, 9, 12], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6488

theorem s_K5_p_6490 : FcLB (evalCNF [[9, 12], [5, 9, 10], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_733

theorem s_K5_p_6491 : FcLB (evalCNF [[4, 14], [9, 12], [5, 9, 10], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6490

theorem s_K5_p_6492 : FcLB (evalCNF [[4, 14], [2, 9, 12], [5, 9, 10], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6491

theorem s_K5_p_6493 : FcLB (evalCNF [[4, 14], [9, 10], [2, 9, 12], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2055

theorem s_K5_p_6494 : FcLB (evalCNF [[0], [4, 14], [9, 10], [2, 9, 12], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6493

theorem s_K5_p_6495 : FcLB (evalCNF [[0, 5], [4, 14], [9, 12], [5, 9, 10], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6491

theorem s_K5_p_6496 : FcLB (evalCNF [[0, 5], [4, 14], [5, 9, 10], [10, 12, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6497 : FcLB (evalCNF [[2, 9], [10, 14], [5, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6498 : FcLB (evalCNF [[2, 9], [10, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1385

theorem s_K5_p_6499 : FcLB (evalCNF [[5], [2, 9], [10, 14]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6498

end FcKernel.Certs
