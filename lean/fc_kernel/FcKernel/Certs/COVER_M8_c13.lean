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
import FcKernel.Certs.COVER_M8_c9
import FcKernel.Certs.COVER_M8_c10
import FcKernel.Certs.COVER_M8_c11
import FcKernel.Certs.COVER_M8_c12

namespace FcKernel.Certs

theorem s_COVER_M8_3250 : FcLB (evalCNF [[2], [3, 4], [6, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3249

theorem s_COVER_M8_3251 : FcLB (evalCNF [[2, 10], [3, 4], [6, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3248 s_COVER_M8_1126 s_COVER_M8_3250 s_COVER_M8_1131 s_COVER_M8_1132

theorem s_COVER_M8_3252 : FcLB (evalCNF [[4], [2, 10], [6, 10], [6, 11], [2, 3, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1123

theorem s_COVER_M8_3253 : FcLB (evalCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  have hn : isNormCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 2 false = [[10], [3, 4], [3, 11], [4, 5], [6, 11]] := rfl
  have hn0_2 : isNormCNF [[10], [3, 4], [3, 11], [4, 5], [6, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 2 true = [[3, 4], [4, 5], [6, 11], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [4, 5], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 3 false = [[4], [2, 10], [2, 11], [6, 11], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[4], [2, 10], [2, 11], [6, 11], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 3 true = [[2, 10], [4, 5], [6, 11], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[2, 10], [4, 5], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 4 false = [[3], [5], [2, 10], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [2, 10], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 4 true = [[2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_4 : isNormCNF [[2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 5 false = [[4], [2, 10], [6, 10], [6, 11], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [2, 10], [6, 10], [6, 11], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 5 true = [[2, 10], [3, 4], [6, 11], [2, 3, 11]] := rfl
  have hn1_5 : isNormCNF [[2, 10], [3, 4], [6, 11], [2, 3, 11]] = true := rfl
  have hr0_6 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 6 false = [[11], [2, 10], [3, 4], [4, 5], [5, 10]] := rfl
  have hr1_6 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 6 true = [[2, 10], [3, 4], [4, 5], [2, 3, 11]] := rfl
  have hr0_10 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 10 false = [[2], [3, 4], [4, 5], [5, 6], [6, 11]] := rfl
  have hn0_10 : isNormCNF [[2], [3, 4], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr1_10 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 10 true = [[3, 4], [4, 5], [6, 11], [2, 3, 11]] := rfl
  have hn1_10 : isNormCNF [[3, 4], [4, 5], [6, 11], [2, 3, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 11 false = [[6], [2, 3], [2, 10], [3, 4], [4, 5]] := rfl
  have hn0_11 : isNormCNF [[6], [2, 3], [2, 10], [3, 4], [4, 5]] = true := rfl
  have hr1_11 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 11 true = [[2, 10], [3, 4], [4, 5], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[2, 10], [3, 4], [4, 5], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 6, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3232) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1181) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3232) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1181)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3232) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3232)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3232) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3232) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3232)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3243) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1181) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3237) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1181)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3243) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3243) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3237) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3237)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3245) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3245) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3252) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3251) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1181) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1181)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3245) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1181) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1181)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1181) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1181)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3245) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3245) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3233) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3233) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3233)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3254 : FcLB (evalCNF [[2, 10], [2, 11], [4, 5], [6, 11], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_852 s_COVER_M8_853

theorem s_COVER_M8_3255 : FcLB (evalCNF [[2, 10], [4, 5], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3256 : FcLB (evalCNF [[2, 10], [4, 5]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2455

theorem s_COVER_M8_3257 : FcLB (evalCNF [[6], [2, 10], [4, 5]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3256

theorem s_COVER_M8_3258 : FcLB (evalCNF [[2, 10], [4, 5], [6, 11], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3255 s_COVER_M8_856 s_COVER_M8_3257 s_COVER_M8_861 s_COVER_M8_862

theorem s_COVER_M8_3259 : FcLB (evalCNF [[2, 10], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3254 s_COVER_M8_3258

theorem s_COVER_M8_3260 : FcLB (evalCNF [[2, 10], [4, 5], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3253 s_COVER_M8_3259

theorem s_COVER_M8_3261 : FcLB (evalCNF [[4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3260

theorem s_COVER_M8_3262 : FcLB (evalCNF [[1, 10], [4, 5], [4, 8], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3263 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3264 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3265 : FcLB (evalCNF [[0, 8], [4, 5], [4, 8], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3266 : FcLB (evalCNF [[0, 1], [1, 10], [4, 5], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3267 : FcLB (evalCNF [[0, 1], [1, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_3268 : FcLB (evalCNF [[5], [0, 1], [1, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3267

theorem s_COVER_M8_3269 : FcLB (evalCNF [[5], [8], [0, 1], [1, 10]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3268

theorem s_COVER_M8_3270 : FcLB (evalCNF [[4, 5], [5, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_3271 : FcLB (evalCNF [[1], [4, 5], [5, 10]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3270

theorem s_COVER_M8_3272 : FcLB (evalCNF [[1], [8], [4, 5], [5, 10]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3271

theorem s_COVER_M8_3273 : FcLB (evalCNF [[0, 1], [0, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_3274 : FcLB (evalCNF [[4], [0, 1], [0, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3273

theorem s_COVER_M8_3275 : FcLB (evalCNF [[4], [10], [0, 1], [0, 8]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3274

theorem s_COVER_M8_3276 : FcLB (evalCNF [[4, 5], [4, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_3277 : FcLB (evalCNF [[0], [4, 5], [4, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3276

theorem s_COVER_M8_3278 : FcLB (evalCNF [[0], [10], [4, 5], [4, 8]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3277

theorem s_COVER_M8_3279 : FcLB (evalCNF [[0, 8], [4, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_3280 : FcLB (evalCNF [[5], [0, 8], [4, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3279

theorem s_COVER_M8_3281 : FcLB (evalCNF [[1], [5], [0, 8], [4, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3280

theorem s_COVER_M8_3282 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 0 false = [[1], [8], [4, 5], [5, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [4, 5], [5, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 0 true = [[1, 10], [4, 5], [4, 8], [5, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 1 false = [[0], [10], [4, 5], [4, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [4, 5], [4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 1 true = [[0, 8], [4, 5], [4, 8], [5, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [4, 5], [4, 8], [5, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 4 false = [[5], [8], [0, 1], [1, 10]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [0, 1], [1, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 4 true = [[0, 1], [0, 8], [1, 10], [5, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 8], [1, 10], [5, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 5 false = [[4], [10], [0, 1], [0, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [0, 1], [0, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 5 true = [[0, 1], [0, 8], [1, 10], [4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [1, 10], [4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 8 false = [[0], [4], [1, 10], [5, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [4], [1, 10], [5, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 8 true = [[0, 1], [1, 10], [4, 5], [5, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 10], [4, 5], [5, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 10 false = [[1], [5], [0, 8], [4, 8]] := rfl
  have hn0_10 : isNormCNF [[1], [5], [0, 8], [4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 10 true = [[0, 1], [0, 8], [4, 5], [4, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 8], [4, 5], [4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3281 rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3281 rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3283 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 5], [5, 10], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3282

theorem s_COVER_M8_3284 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [5, 10], [1, 2, 10], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3283

theorem s_COVER_M8_3285 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [1, 2, 10], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3284

theorem s_COVER_M8_3286 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2792

theorem s_COVER_M8_3287 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3286

theorem s_COVER_M8_3288 : FcLB (evalCNF [[2, 11], [6, 11], [1, 2, 10]]) 5 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_917

theorem s_COVER_M8_3289 : FcLB (evalCNF [[2, 11], [6, 11], [1, 2, 10], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3197 s_COVER_M8_3288

theorem s_COVER_M8_3290 : FcLB (evalCNF [[0], [2, 11], [6, 11], [1, 2, 10], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3289

theorem s_COVER_M8_3291 : FcLB (evalCNF [[2, 11], [6, 10], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3292 : FcLB (evalCNF [[2, 11], [6, 11], [5, 6, 10]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3291

theorem s_COVER_M8_3293 : FcLB (evalCNF [[2, 11], [6, 11], [1, 2, 10], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_853 s_COVER_M8_3292

theorem s_COVER_M8_3294 : FcLB (evalCNF [[0, 1], [2, 11], [6, 11], [1, 2, 10], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3293

theorem s_COVER_M8_3295 : FcLB (evalCNF [[0, 1], [0, 8], [2, 11], [6, 11], [1, 2, 10], [5, 6, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3290 s_COVER_M8_3294

theorem s_COVER_M8_3296 : FcLB (evalCNF [[0, 1], [0, 8], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3295

theorem s_COVER_M8_3297 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 0 false = [[1], [8], [2, 3]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [2, 3]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 0 true = [[1, 2], [2, 3], [3, 8]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 1 false = [[0], [2], [3, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 1 true = [[0, 8], [2, 3], [3, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 3], [3, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 2 false = [[1], [3], [0, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 2 true = [[0, 1], [0, 8], [3, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 8], [3, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 3 false = [[2], [8], [0, 1]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [0, 1]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 3 true = [[0, 1], [0, 8], [1, 2]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 8], [1, 2]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 8 false = [[0], [3], [1, 2]] := rfl
  have hn0_8 : isNormCNF [[0], [3], [1, 2]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 8 true = [[0, 1], [1, 2], [2, 3]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_491 rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_444)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_491 rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_444)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_491 rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_444)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_491 rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_444)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_381 rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_377)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_383 rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_375)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_492 rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_381 rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_377)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_381 rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_377)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_492 rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_3298 : FcLB (evalCNF [[0, 1], [0, 8], [2, 3], [3, 8], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3297

theorem s_COVER_M8_3299 : FcLB (evalCNF [[0, 1], [0, 8], [2, 3], [1, 2, 10], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3298

theorem s_COVER_M8_3300 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3299

theorem s_COVER_M8_3301 : FcLB (evalCNF [[0, 1], [0, 8], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3300

theorem s_COVER_M8_3302 : FcLB (evalCNF [[4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3259

theorem s_COVER_M8_3303 : FcLB (evalCNF [[0, 1], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3302

theorem s_COVER_M8_3304 : FcLB (evalCNF [[11], [0, 1], [0, 8], [1, 10], [4, 5], [5, 10], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3283

theorem s_COVER_M8_3305 : FcLB (evalCNF [[3], [4, 5]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1838

theorem s_COVER_M8_3306 : FcLB (evalCNF [[3, 11], [4, 5]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3305

theorem s_COVER_M8_3307 : FcLB (evalCNF [[8], [3, 11], [4, 5]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3306

theorem s_COVER_M8_3308 : FcLB (evalCNF [[0, 8], [3, 11], [4, 5], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3151 s_COVER_M8_2067 s_COVER_M8_3154 s_COVER_M8_3307 s_COVER_M8_3157

theorem s_COVER_M8_3309 : FcLB (evalCNF [[1], [0, 8], [3, 11], [4, 5], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3308

theorem s_COVER_M8_3310 : FcLB (evalCNF [[0, 1], [0, 8], [3, 11], [4, 5], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3308

theorem s_COVER_M8_3311 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [3, 11], [4, 5], [3, 4, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3309 s_COVER_M8_3310

theorem s_COVER_M8_3312 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [3, 11], [4, 5], [6, 11], [3, 4, 8], [5, 6, 10]]) 12 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3304 s_COVER_M8_3311

theorem s_COVER_M8_3313 : FcLB (evalCNF [[5], [0, 1], [0, 8], [3, 8], [6, 11], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1208

theorem s_COVER_M8_3314 : FcLB (evalCNF [[2, 10], [6, 11], [2, 3, 11], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1123 s_COVER_M8_879

theorem s_COVER_M8_3315 : FcLB (evalCNF [[2, 10], [3, 4], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3316 : FcLB (evalCNF [[3, 4], [6, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3317 : FcLB (evalCNF [[2, 10], [3, 4]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_203

theorem s_COVER_M8_3318 : FcLB (evalCNF [[11], [2, 10], [3, 4]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3317

theorem s_COVER_M8_3319 : FcLB (evalCNF [[3, 4], [6, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1160

theorem s_COVER_M8_3320 : FcLB (evalCNF [[2], [3, 4], [6, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3319

theorem s_COVER_M8_3321 : FcLB (evalCNF [[2], [11], [3, 4]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1989

theorem s_COVER_M8_3322 : FcLB (evalCNF [[2, 10], [3, 4], [6, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3315 s_COVER_M8_3316 s_COVER_M8_3318 s_COVER_M8_3320 s_COVER_M8_3321

theorem s_COVER_M8_3323 : FcLB (evalCNF [[3, 4], [4, 5], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3324 : FcLB (evalCNF [[2], [3, 4], [4, 5], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3323

theorem s_COVER_M8_3325 : FcLB (evalCNF [[4], [2, 10], [6, 10], [6, 11], [2, 3, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_876

theorem s_COVER_M8_3326 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3327 : FcLB (evalCNF [[10], [3, 4], [3, 11], [4, 5], [6, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3326

theorem s_COVER_M8_3328 : FcLB (evalCNF [[4, 5], [6, 11], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3329 : FcLB (evalCNF [[4, 5], [6, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1839

theorem s_COVER_M8_3330 : FcLB (evalCNF [[10], [4, 5], [6, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3329

theorem s_COVER_M8_3331 : FcLB (evalCNF [[2, 10], [4, 5], [6, 11], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3328 s_COVER_M8_921 s_COVER_M8_3330 s_COVER_M8_926 s_COVER_M8_927

theorem s_COVER_M8_3332 : FcLB (evalCNF [[4], [2, 10], [2, 11], [6, 11], [5, 6, 10]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_919

theorem s_COVER_M8_3333 : FcLB (evalCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  have hn : isNormCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 2 false = [[10], [3, 4], [3, 11], [4, 5], [6, 11]] := rfl
  have hn0_2 : isNormCNF [[10], [3, 4], [3, 11], [4, 5], [6, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 2 true = [[3, 4], [4, 5], [6, 11], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [4, 5], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 3 false = [[4], [2, 10], [2, 11], [6, 11], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[4], [2, 10], [2, 11], [6, 11], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 3 true = [[2, 10], [4, 5], [6, 11], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[2, 10], [4, 5], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 4 false = [[3], [5], [2, 10], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [2, 10], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 4 true = [[2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_4 : isNormCNF [[2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 5 false = [[4], [2, 10], [6, 10], [6, 11], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [2, 10], [6, 10], [6, 11], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 5 true = [[2, 10], [3, 4], [6, 11], [2, 3, 11]] := rfl
  have hn1_5 : isNormCNF [[2, 10], [3, 4], [6, 11], [2, 3, 11]] = true := rfl
  have hr0_6 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 6 false = [[11], [2, 10], [3, 4], [4, 5], [5, 10]] := rfl
  have hn0_6 : isNormCNF [[11], [2, 10], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr1_6 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 6 true = [[2, 10], [3, 4], [4, 5], [2, 3, 11]] := rfl
  have hn1_6 : isNormCNF [[2, 10], [3, 4], [4, 5], [2, 3, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 10 false = [[2], [3, 4], [4, 5], [5, 6], [6, 11]] := rfl
  have hn0_10 : isNormCNF [[2], [3, 4], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr1_10 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 10 true = [[3, 4], [4, 5], [6, 11], [2, 3, 11]] := rfl
  have hn1_10 : isNormCNF [[3, 4], [4, 5], [6, 11], [2, 3, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 11 false = [[6], [2, 3], [2, 10], [3, 4], [4, 5]] := rfl
  have hr1_11 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 11 true = [[2, 10], [3, 4], [4, 5], [5, 6, 10]] := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 6, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3327) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3327) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3232) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3327) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3314) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3232) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3314)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3327) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3327) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3232) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3232)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3332) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3314) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3331) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3314)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3325) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3322) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3325) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3322)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3325) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3322) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3314) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3314)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3314) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3314)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3314) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3314)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3247) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3334 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]]) 7 :=
  have hn : isNormCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 false = [[4], [11], [5, 6]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 true = [[4, 5], [5, 6], [6, 11]] := rfl
  have hn1_3 : isNormCNF [[4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_4 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 4 false = [[3], [5], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 4 true = [[3, 11], [5, 6], [6, 11]] := rfl
  have hr0_5 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 5 false = [[4], [6], [3, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 5 true = [[3, 4], [3, 11], [6, 11]] := rfl
  have hn1_5 : isNormCNF [[3, 4], [3, 11], [6, 11]] = true := rfl
  have hr0_6 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 6 false = [[5], [11], [3, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [3, 4]] = true := rfl
  have hr1_6 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 6 true = [[3, 4], [3, 11], [4, 5]] := rfl
  have hn1_6 : isNormCNF [[3, 4], [3, 11], [4, 5]] = true := rfl
  have hr0_11 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 11 false = [[3], [6], [4, 5]] := rfl
  have hn0_11 : isNormCNF [[3], [6], [4, 5]] = true := rfl
  have hr1_11 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 11 true = [[3, 4], [4, 5], [5, 6]] := rfl
  have hn1_11 : isNormCNF [[3, 4], [4, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3211 rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3210)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3212 rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1757 rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1755 rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3211 rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3210)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3211 rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3210)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3211 rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3210)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3212 rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1752)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1755 rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1755 rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_3335 : FcLB (evalCNF [[3, 4], [4, 5], [5, 6], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3334

theorem s_COVER_M8_3336 : FcLB (evalCNF [[3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3335

theorem s_COVER_M8_3337 : FcLB (evalCNF [[3, 4], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 11 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3333 s_COVER_M8_3336

theorem s_COVER_M8_3338 : FcLB (evalCNF [[0], [3, 4], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3337

theorem s_COVER_M8_3339 : FcLB (evalCNF [[2, 10], [6, 11], [2, 3, 11], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_853 s_COVER_M8_921

theorem s_COVER_M8_3340 : FcLB (evalCNF [[4, 5], [6, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_717

theorem s_COVER_M8_3341 : FcLB (evalCNF [[10], [4, 5], [6, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3340

theorem s_COVER_M8_3342 : FcLB (evalCNF [[2, 10], [4, 5]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1235

theorem s_COVER_M8_3343 : FcLB (evalCNF [[6], [2, 10], [4, 5]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3342

theorem s_COVER_M8_3344 : FcLB (evalCNF [[6], [10], [4, 5]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1839

theorem s_COVER_M8_3345 : FcLB (evalCNF [[2, 10], [4, 5], [6, 11], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3219 s_COVER_M8_3234 s_COVER_M8_3341 s_COVER_M8_3343 s_COVER_M8_3344

theorem s_COVER_M8_3346 : FcLB (evalCNF [[2, 10], [3, 4], [4, 5], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3347 : FcLB (evalCNF [[11], [2, 10], [3, 4], [4, 5], [5, 10]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3346

theorem s_COVER_M8_3348 : FcLB (evalCNF [[2, 10], [3, 4], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3349 : FcLB (evalCNF [[2, 10], [3, 4]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1989

theorem s_COVER_M8_3350 : FcLB (evalCNF [[11], [2, 10], [3, 4]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3349

theorem s_COVER_M8_3351 : FcLB (evalCNF [[2, 10], [3, 4], [6, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3348 s_COVER_M8_879 s_COVER_M8_3350 s_COVER_M8_884 s_COVER_M8_885

theorem s_COVER_M8_3352 : FcLB (evalCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  have hn : isNormCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 2 false = [[10], [3, 4], [3, 11], [4, 5], [6, 11]] := rfl
  have hn0_2 : isNormCNF [[10], [3, 4], [3, 11], [4, 5], [6, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 2 true = [[3, 4], [4, 5], [6, 11], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [4, 5], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 3 false = [[4], [2, 10], [2, 11], [6, 11], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[4], [2, 10], [2, 11], [6, 11], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 3 true = [[2, 10], [4, 5], [6, 11], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[2, 10], [4, 5], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 4 false = [[3], [5], [2, 10], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [2, 10], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 4 true = [[2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_4 : isNormCNF [[2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 5 false = [[4], [2, 10], [6, 10], [6, 11], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [2, 10], [6, 10], [6, 11], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 5 true = [[2, 10], [3, 4], [6, 11], [2, 3, 11]] := rfl
  have hn1_5 : isNormCNF [[2, 10], [3, 4], [6, 11], [2, 3, 11]] = true := rfl
  have hr0_6 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 6 false = [[11], [2, 10], [3, 4], [4, 5], [5, 10]] := rfl
  have hn0_6 : isNormCNF [[11], [2, 10], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr1_6 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 6 true = [[2, 10], [3, 4], [4, 5], [2, 3, 11]] := rfl
  have hn1_6 : isNormCNF [[2, 10], [3, 4], [4, 5], [2, 3, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 10 false = [[2], [3, 4], [4, 5], [5, 6], [6, 11]] := rfl
  have hr1_10 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 10 true = [[3, 4], [4, 5], [6, 11], [2, 3, 11]] := rfl
  have hr0_11 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 11 false = [[6], [2, 3], [2, 10], [3, 4], [4, 5]] := rfl
  have hn0_11 : isNormCNF [[6], [2, 3], [2, 10], [3, 4], [4, 5]] = true := rfl
  have hr1_11 : restrictCNF [[2, 10], [3, 4], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] 11 true = [[2, 10], [3, 4], [4, 5], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[2, 10], [3, 4], [4, 5], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 6, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3232) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3339) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3232) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3232) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3240) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3232) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3232)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3332) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3339) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3345) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3339)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3332) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3332) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3345) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3345)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3347) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3347) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3325) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3351) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3339) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3339)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3347) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3339) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3339)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3339) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3339)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3347) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3347) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3242) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3231)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3324) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3238) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3238)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3353 : FcLB (evalCNF [[2, 10], [2, 11], [4, 5], [6, 11], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_918 s_COVER_M8_919

theorem s_COVER_M8_3354 : FcLB (evalCNF [[2, 10], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3353 s_COVER_M8_3331

theorem s_COVER_M8_3355 : FcLB (evalCNF [[2, 10], [4, 5], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3352 s_COVER_M8_3354

theorem s_COVER_M8_3356 : FcLB (evalCNF [[0], [2, 10], [4, 5], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3355

theorem s_COVER_M8_3357 : FcLB (evalCNF [[6], [0, 1], [0, 8], [1, 2], [2, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2235

theorem s_COVER_M8_3358 : FcLB (evalCNF [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3357

theorem s_COVER_M8_3359 : FcLB (evalCNF [[2], [4, 5], [4, 8], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1772

theorem s_COVER_M8_3360 : FcLB (evalCNF [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3359

theorem s_COVER_M8_3361 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]]) 11 :=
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
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3360 rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1797)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1865 rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2272)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1867 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3358 rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2361 rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2277 rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2261) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3360 rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1797)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3360 rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1797)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3358 rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2361 rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3360 rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1797) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1797)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1867 rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3358 rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2361 rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2277 rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2272) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3358 rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1802)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2361 rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2277 rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3358 rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1802)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3358 rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1802)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3358 rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1802) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1802)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2361 rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2275)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1820 rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2257) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2257)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2361 rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2267) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2275) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2275)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3362 : FcLB (evalCNF [[0, 1], [0, 8], [2, 11], [4, 5], [4, 8], [6, 11], [1, 2, 10], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3361

theorem s_COVER_M8_3363 : FcLB (evalCNF [[1, 10], [4, 5], [4, 8], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3364 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3365 : FcLB (evalCNF [[4, 5], [5, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_3366 : FcLB (evalCNF [[8], [4, 5], [5, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3365

theorem s_COVER_M8_3367 : FcLB (evalCNF [[1], [8], [4, 5], [5, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3366

theorem s_COVER_M8_3368 : FcLB (evalCNF [[0, 1], [0, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_3369 : FcLB (evalCNF [[10], [0, 1], [0, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3368

theorem s_COVER_M8_3370 : FcLB (evalCNF [[4], [10], [0, 1], [0, 8]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3369

theorem s_COVER_M8_3371 : FcLB (evalCNF [[1, 10], [5, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_3372 : FcLB (evalCNF [[0], [1, 10], [5, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3371

theorem s_COVER_M8_3373 : FcLB (evalCNF [[0], [4], [1, 10], [5, 10]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3372

theorem s_COVER_M8_3374 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 0 false = [[1], [8], [4, 5], [5, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [4, 5], [5, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 0 true = [[1, 10], [4, 5], [4, 8], [5, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 1 false = [[0], [10], [4, 5], [4, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [4, 5], [4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 1 true = [[0, 8], [4, 5], [4, 8], [5, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [4, 5], [4, 8], [5, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 4 false = [[5], [8], [0, 1], [1, 10]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [0, 1], [1, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 4 true = [[0, 1], [0, 8], [1, 10], [5, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 8], [1, 10], [5, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 5 false = [[4], [10], [0, 1], [0, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [0, 1], [0, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 5 true = [[0, 1], [0, 8], [1, 10], [4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [1, 10], [4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 8 false = [[0], [4], [1, 10], [5, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [4], [1, 10], [5, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 8 true = [[0, 1], [1, 10], [4, 5], [5, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 10], [4, 5], [5, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 10 false = [[1], [5], [0, 8], [4, 8]] := rfl
  have hn0_10 : isNormCNF [[1], [5], [0, 8], [4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 10 true = [[0, 1], [0, 8], [4, 5], [4, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 8], [4, 5], [4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3367 rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3363)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3367 rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3363)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3367 rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3363)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3367 rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3363)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3367 rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3363)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3370 rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3364)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3373 rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3281 rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3370 rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3364)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3281 rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3370 rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3364)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3370 rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3364)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3281 rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3375 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [4, 8], [5, 10], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3374

theorem s_COVER_M8_3376 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [5, 10], [1, 2, 10], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3375

theorem s_COVER_M8_3377 : FcLB (evalCNF [[11], [0, 1], [0, 8], [4, 5], [5, 10], [1, 2, 10], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3376

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3378 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]]) 14 :=
  have hn : isNormCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 0 false = [[1], [8], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [4, 5], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 0 true = [[4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 1 false = [[0], [2, 10], [4, 5], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 10], [4, 5], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 1 true = [[0, 8], [4, 5], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [4, 5], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 2 false = [[0, 1], [0, 8], [1, 10], [3, 11], [4, 5], [6, 11], [3, 4, 8], [5, 6, 10]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [0, 8], [1, 10], [3, 11], [4, 5], [6, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 2 true = [[0, 1], [0, 8], [4, 5], [6, 11], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 8], [4, 5], [6, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 3 false = [[0, 1], [0, 8], [2, 11], [4, 5], [4, 8], [6, 11], [1, 2, 10], [5, 6, 10]] := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 3 true = [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [5, 6, 10]] := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 4 false = [[5], [0, 1], [0, 8], [3, 8], [6, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [0, 1], [0, 8], [3, 8], [6, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 4 true = [[0, 1], [0, 8], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [0, 8], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 5 false = [[4], [0, 1], [0, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [0, 1], [0, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 5 true = [[0, 1], [0, 8], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 6 false = [[11], [0, 1], [0, 8], [4, 5], [5, 10], [1, 2, 10], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[11], [0, 1], [0, 8], [4, 5], [5, 10], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 6 true = [[0, 1], [0, 8], [4, 5], [1, 2, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 8], [4, 5], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 8 false = [[0], [3, 4], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [3, 4], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 8 true = [[0, 1], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 10 false = [[0, 1], [0, 8], [1, 2], [4, 5], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_10 : isNormCNF [[0, 1], [0, 8], [1, 2], [4, 5], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 10 true = [[0, 1], [0, 8], [4, 5], [6, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 8], [4, 5], [6, 11], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 11 false = [[6], [0, 1], [0, 8], [2, 3], [4, 5], [1, 2, 10], [3, 4, 8]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 1], [0, 8], [2, 3], [4, 5], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] 11 true = [[0, 1], [0, 8], [4, 5], [1, 2, 10], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 8], [4, 5], [1, 2, 10], [3, 4, 8], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3356) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3217) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3261) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km4 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3230) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3230)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3296) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3296)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3185) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3301) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3261) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3287) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3287)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3338) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3303) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3338) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km4 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3285) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3285)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3356) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3217)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3230) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3230)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3296) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3296)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3185) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3301) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3185) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3301)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3287) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3287)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3338) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3303) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3338) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3356) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3217)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3285) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3285)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3230) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3313) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3185) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3301)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3287) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3287)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3338) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3303) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3338) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3312)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3285)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3230) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3230) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3230) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3230) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3230) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3362) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3230) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3230)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3296) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3296)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3287) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3287)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3338) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3303) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3338) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3296) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3296)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3296) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3296)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3287) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3287)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3338) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3303) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3338) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3185) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3301)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3285) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3285)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3287) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3287)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3287) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3287)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3377) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3287) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3287)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3338) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3338) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3303) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3338) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3338) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3303) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3303)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2794) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3285)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3379 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3380 : FcLB (evalCNF [[0, 8], [4, 5], [4, 8], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3381 : FcLB (evalCNF [[0, 1], [1, 10], [4, 5], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3382 : FcLB (evalCNF [[0, 8], [4, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_3383 : FcLB (evalCNF [[1], [0, 8], [4, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3382

theorem s_COVER_M8_3384 : FcLB (evalCNF [[1], [5], [0, 8], [4, 8]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3383

theorem s_COVER_M8_3385 : FcLB (evalCNF [[0, 1], [1, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_3386 : FcLB (evalCNF [[8], [0, 1], [1, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3385

theorem s_COVER_M8_3387 : FcLB (evalCNF [[5], [8], [0, 1], [1, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3386

theorem s_COVER_M8_3388 : FcLB (evalCNF [[4, 5], [4, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_3389 : FcLB (evalCNF [[10], [4, 5], [4, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3388

theorem s_COVER_M8_3390 : FcLB (evalCNF [[0], [10], [4, 5], [4, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3389

theorem s_COVER_M8_3391 : FcLB (evalCNF [[1, 10], [5, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_3392 : FcLB (evalCNF [[4], [1, 10], [5, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3391

theorem s_COVER_M8_3393 : FcLB (evalCNF [[0], [4], [1, 10], [5, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3392

theorem s_COVER_M8_3394 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 0 false = [[1], [8], [4, 5], [5, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [4, 5], [5, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 0 true = [[1, 10], [4, 5], [4, 8], [5, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [4, 5], [4, 8], [5, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 1 false = [[0], [10], [4, 5], [4, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [4, 5], [4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 1 true = [[0, 8], [4, 5], [4, 8], [5, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [4, 5], [4, 8], [5, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 4 false = [[5], [8], [0, 1], [1, 10]] := rfl
  have hn0_4 : isNormCNF [[5], [8], [0, 1], [1, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 4 true = [[0, 1], [0, 8], [1, 10], [5, 10]] := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 5 false = [[4], [10], [0, 1], [0, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [0, 1], [0, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 5 true = [[0, 1], [0, 8], [1, 10], [4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [1, 10], [4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 8 false = [[0], [4], [1, 10], [5, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [4], [1, 10], [5, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 8 true = [[0, 1], [1, 10], [4, 5], [5, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 10], [4, 5], [5, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 10 false = [[1], [5], [0, 8], [4, 8]] := rfl
  have hn0_10 : isNormCNF [[1], [5], [0, 8], [4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 10 true = [[0, 1], [0, 8], [4, 5], [4, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 8], [4, 5], [4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3390 rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3380)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3387 rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3379)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3384 rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3387 rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3379)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3390 rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3380)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3390 rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3380)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3390 rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3380)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3387 rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3379)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3387 rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3379)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3387 rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3379)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3393 rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3384 rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3384 rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3395 : FcLB (evalCNF [[0, 8], [1, 10], [4, 8], [5, 10], [0, 1, 9], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3394

theorem s_COVER_M8_3396 : FcLB (evalCNF [[0, 8], [1, 10], [5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3395

theorem s_COVER_M8_3397 : FcLB (evalCNF [[0, 8], [1, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3115

theorem s_COVER_M8_3398 : FcLB (evalCNF [[0, 8], [1, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3396 s_COVER_M8_3397

theorem s_COVER_M8_3399 : FcLB (evalCNF [[0, 8], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3398

theorem s_COVER_M8_3400 : FcLB (evalCNF [[2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3355

theorem s_COVER_M8_3401 : FcLB (evalCNF [[6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3400

theorem s_COVER_M8_3402 : FcLB (evalCNF [[5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1192 s_COVER_M8_865

theorem s_COVER_M8_3403 : FcLB (evalCNF [[6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3402

theorem s_COVER_M8_3404 : FcLB (evalCNF [[0, 8], [0, 9], [6, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1835

theorem s_COVER_M8_3405 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1145

theorem s_COVER_M8_3406 : FcLB (evalCNF [[2, 10], [3, 4], [6, 10], [6, 11], [2, 3, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_875 s_COVER_M8_876

theorem s_COVER_M8_3407 : FcLB (evalCNF [[2, 10], [3, 4], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3406 s_COVER_M8_3351

theorem s_COVER_M8_3408 : FcLB (evalCNF [[2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3407

theorem s_COVER_M8_3409 : FcLB (evalCNF [[0, 8], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3408

theorem s_COVER_M8_3410 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [6, 11], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1228

theorem s_COVER_M8_3411 : FcLB (evalCNF [[2, 10], [6, 11], [2, 3, 11], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3354

theorem s_COVER_M8_3412 : FcLB (evalCNF [[0, 9], [2, 10], [6, 11], [2, 3, 11], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3411

theorem s_COVER_M8_3413 : FcLB (evalCNF [[11], [0, 8], [0, 9], [3, 4, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1833

theorem s_COVER_M8_3414 : FcLB (evalCNF [[0, 8], [0, 9], [3, 11], [3, 4, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1829

theorem s_COVER_M8_3415 : FcLB (evalCNF [[0, 8], [0, 9], [3, 11], [6, 11], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3413 s_COVER_M8_3414

theorem s_COVER_M8_3416 : FcLB (evalCNF [[0, 8], [0, 9], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3415

theorem s_COVER_M8_3417 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3051

theorem s_COVER_M8_3418 : FcLB (evalCNF [[10], [0, 8], [0, 9], [3, 4, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1829

theorem s_COVER_M8_3419 : FcLB (evalCNF [[0, 8], [0, 9], [5, 10], [3, 4, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1833

theorem s_COVER_M8_3420 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [5, 10], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3418 s_COVER_M8_3419

theorem s_COVER_M8_3421 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3420

theorem s_COVER_M8_3422 : FcLB (evalCNF [[10], [0, 8], [0, 9], [3, 11], [6, 11], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3415

theorem s_COVER_M8_3423 : FcLB (evalCNF [[2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1134

theorem s_COVER_M8_3424 : FcLB (evalCNF [[3], [2, 10], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_912

theorem s_COVER_M8_3425 : FcLB (evalCNF [[0], [3], [2, 10], [5, 9], [6, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3424

theorem s_COVER_M8_3426 : FcLB (evalCNF [[5], [2, 10], [3, 8], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_886

theorem s_COVER_M8_3427 : FcLB (evalCNF [[0], [5], [2, 10], [3, 8], [6, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3426

theorem s_COVER_M8_3428 : FcLB (evalCNF [[8], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3314

theorem s_COVER_M8_3429 : FcLB (evalCNF [[8], [9], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3428

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3430 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]]) 12 :=
  have hn : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 0 false = [[8], [9], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[8], [9], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 0 true = [[2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 2 false = [[10], [0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]] := rfl
  have hn0_2 : isNormCNF [[10], [0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 2 true = [[0, 8], [0, 9], [3, 8], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [0, 9], [3, 8], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 3 false = [[8], [0, 9], [2, 10], [2, 11], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[8], [0, 9], [2, 10], [2, 11], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 3 true = [[0, 8], [0, 9], [2, 10], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [0, 9], [2, 10], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 5 false = [[9], [0, 8], [2, 10], [3, 8], [6, 10], [6, 11], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[9], [0, 8], [2, 10], [3, 8], [6, 10], [6, 11], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 5 true = [[0, 8], [0, 9], [2, 10], [3, 8], [6, 11], [2, 3, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [6, 11], [2, 3, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 6 false = [[11], [0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 10]] := rfl
  have hn0_6 : isNormCNF [[11], [0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 6 true = [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [2, 3, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [2, 3, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 8 false = [[0], [3], [2, 10], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hr1_8 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 8 true = [[0, 9], [2, 10], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hr0_9 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 9 false = [[0], [5], [2, 10], [3, 8], [6, 11], [2, 3, 11]] := rfl
  have hn0_9 : isNormCNF [[0], [5], [2, 10], [3, 8], [6, 11], [2, 3, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 9 true = [[0, 8], [2, 10], [3, 8], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [2, 10], [3, 8], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 10 false = [[2], [0, 8], [0, 9], [3, 8], [5, 6], [5, 9], [6, 11]] := rfl
  have hn0_10 : isNormCNF [[2], [0, 8], [0, 9], [3, 8], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 10 true = [[0, 8], [0, 9], [3, 8], [5, 9], [6, 11], [2, 3, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [0, 9], [3, 8], [5, 9], [6, 11], [2, 3, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 11 false = [[6], [0, 8], [0, 9], [2, 3], [2, 10], [3, 8], [5, 9]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 8], [0, 9], [2, 3], [2, 10], [3, 8], [5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 11 true = [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3429) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3429) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3423) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3429) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3429) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3423) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3429) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3429) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3423) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3429) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3429) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3423) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3423)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1136) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3429) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3429) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3423) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3429) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3429) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3423) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3429) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3429) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3423) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3423)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1153) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1142) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1142) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1142)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1136) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1136)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3427) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3427) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1120) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1142) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1142)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1153) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1153) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1153)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1136) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1153) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1153) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1153) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1153)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1145) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1145)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1136) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1136)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3427) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3427) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1120) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1145) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1145)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1136) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1136)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3427) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3427) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1120) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1234) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1234) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1225) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1225)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1136) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1136) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3425) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1136) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1136)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1120) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3427) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3427) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1135) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1135)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1120) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1120)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3431 : FcLB (evalCNF [[11], [0, 8], [0, 9], [2, 10], [5, 10], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3420

theorem s_COVER_M8_3432 : FcLB (evalCNF [[2, 10], [2, 11], [4, 5], [4, 8], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3353

theorem s_COVER_M8_3433 : FcLB (evalCNF [[0], [2, 10], [2, 11], [4, 5], [4, 8], [6, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3432

theorem s_COVER_M8_3434 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [2, 11], [6, 11], [5, 6, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3435 : FcLB (evalCNF [[0, 8], [2, 10], [2, 11], [4, 8], [6, 11], [5, 6, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3436 : FcLB (evalCNF [[8], [2, 10], [2, 11], [6, 11], [5, 6, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_853

theorem s_COVER_M8_3437 : FcLB (evalCNF [[0, 8], [2, 10], [2, 11], [6, 11], [5, 6, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3436

theorem s_COVER_M8_3438 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [2, 11], [4, 8], [6, 11], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 9) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1242 s_COVER_M8_3433 s_COVER_M8_3434 s_COVER_M8_3435 s_COVER_M8_3437

theorem s_COVER_M8_3439 : FcLB (evalCNF [[0, 8], [0, 9], [2, 3], [2, 10], [4, 9], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2517

theorem s_COVER_M8_3440 : FcLB (evalCNF [[6], [0, 8], [0, 9], [2, 3], [2, 10], [4, 9], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3439

theorem s_COVER_M8_3441 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [4, 9], [6, 10], [3, 4, 8]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3442 : FcLB (evalCNF [[0, 8], [0, 9], [4, 9], [6, 10], [6, 11], [3, 4, 8]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3443 : FcLB (evalCNF [[6], [0, 8], [0, 9], [4, 9], [3, 4, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1365

theorem s_COVER_M8_3444 : FcLB (evalCNF [[0, 8], [0, 9], [4, 9], [6, 10], [3, 4, 8]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3443

theorem s_COVER_M8_3445 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [4, 9], [6, 10], [6, 11], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 2) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3440 s_COVER_M8_3163 s_COVER_M8_3441 s_COVER_M8_3442 s_COVER_M8_3444

theorem s_COVER_M8_3446 : FcLB (evalCNF [[2, 10], [3, 4], [6, 11], [2, 3, 11], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3333 s_COVER_M8_3407

theorem s_COVER_M8_3447 : FcLB (evalCNF [[0], [2, 10], [3, 4], [6, 11], [2, 3, 11], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3446

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3448 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 14 :=
  have hn : isNormCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 0 false = [[8], [9], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[8], [9], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 0 true = [[2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 2 false = [[10], [0, 8], [0, 9], [3, 11], [6, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[10], [0, 8], [0, 9], [3, 11], [6, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 2 true = [[0, 8], [0, 9], [6, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [0, 9], [6, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 3 false = [[0, 8], [0, 9], [2, 10], [2, 11], [4, 8], [6, 11], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[0, 8], [0, 9], [2, 10], [2, 11], [4, 8], [6, 11], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 3 true = [[0, 8], [0, 9], [2, 10], [6, 11], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [0, 9], [2, 10], [6, 11], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 4 false = [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_4 : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 4 true = [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 5 false = [[0, 8], [0, 9], [2, 10], [4, 9], [6, 10], [6, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hr1_5 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 5 true = [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hr0_6 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 6 false = [[11], [0, 8], [0, 9], [2, 10], [5, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_6 : isNormCNF [[11], [0, 8], [0, 9], [2, 10], [5, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 6 true = [[0, 8], [0, 9], [2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [0, 9], [2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 8 false = [[0], [2, 10], [3, 4], [6, 11], [2, 3, 11], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [2, 10], [3, 4], [6, 11], [2, 3, 11], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 8 true = [[0, 9], [2, 10], [6, 11], [2, 3, 11], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [2, 10], [6, 11], [2, 3, 11], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 9 false = [[0], [2, 10], [4, 5], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]] := rfl
  have hn0_9 : isNormCNF [[0], [2, 10], [4, 5], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 9 true = [[0, 8], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 10 false = [[2], [0, 8], [0, 9], [5, 6], [6, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_10 : isNormCNF [[2], [0, 8], [0, 9], [5, 6], [6, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 10 true = [[0, 8], [0, 9], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [0, 9], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 11 false = [[6], [0, 8], [0, 9], [2, 3], [2, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 8], [0, 9], [2, 3], [2, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 11 true = [[0, 8], [0, 9], [2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3404) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3404)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3438) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3410) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3438) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3410)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_4 rfl (le_of_ble rfl) s_COVER_M8_3430) (fg_km3 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3400) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3430) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3400)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3405) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3405)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3417) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3417)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3412) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3412)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3356) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3409) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3356) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3409)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3416) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3052) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3421) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3052) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3421)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3404) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3404) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3404)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3405) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3405)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3417) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3417)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3412) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3412)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3404) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3404) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3404) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3404)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3430) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3438) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3430) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3410)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3405) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3405)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3417) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3417)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3412) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3412)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3438) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3438) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3410) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3410)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3416) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3438) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3438) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3410) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3410)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3405) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3405)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3417) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3417)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3412) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3412)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3430) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3430) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3356) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3409)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3416) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3430) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3430) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3052) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3421)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3405) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3405) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3405) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3405) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3445) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3405) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3405)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3412) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3412)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3417) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3417) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3417)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3431) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3417) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3417)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3412) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3412)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3412) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3412)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3447) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3412) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3412)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3416) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3356) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3356) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3409) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3409)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1836) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3416) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3416)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3449 : FcLB (evalCNF [[0, 8], [4, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1850

theorem s_COVER_M8_3450 : FcLB (evalCNF [[0, 8], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3449

theorem s_COVER_M8_3451 : FcLB (evalCNF [[6], [0, 8], [1, 10], [4, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3179

theorem s_COVER_M8_3452 : FcLB (evalCNF [[0, 8], [1, 10], [4, 9], [6, 10], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3179

theorem s_COVER_M8_3453 : FcLB (evalCNF [[0, 8], [1, 10], [4, 9], [6, 10], [6, 11], [0, 1, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3451 s_COVER_M8_3452

theorem s_COVER_M8_3454 : FcLB (evalCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3453

theorem s_COVER_M8_3455 : FcLB (evalCNF [[6], [4, 5]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1753

theorem s_COVER_M8_3456 : FcLB (evalCNF [[4, 5], [6, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3455

theorem s_COVER_M8_3457 : FcLB (evalCNF [[10], [4, 5], [6, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3456

theorem s_COVER_M8_3458 : FcLB (evalCNF [[1, 10], [4, 5], [6, 11], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_744 s_COVER_M8_3328 s_COVER_M8_747 s_COVER_M8_3457 s_COVER_M8_750

theorem s_COVER_M8_3459 : FcLB (evalCNF [[0], [1, 10], [4, 5], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3458

theorem s_COVER_M8_3460 : FcLB (evalCNF [[0, 1], [1, 10], [4, 5], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3458

theorem s_COVER_M8_3461 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 5], [6, 11], [5, 6, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3459 s_COVER_M8_3460

theorem s_COVER_M8_3462 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3461

theorem s_COVER_M8_3463 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [6, 11], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1153

theorem s_COVER_M8_3464 : FcLB (evalCNF [[4, 5], [6, 11], [1, 2, 10], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3331

theorem s_COVER_M8_3465 : FcLB (evalCNF [[6, 11], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3464

theorem s_COVER_M8_3466 : FcLB (evalCNF [[1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2414

theorem s_COVER_M8_3467 : FcLB (evalCNF [[1, 9], [6, 11], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3466

theorem s_COVER_M8_3468 : FcLB (evalCNF [[8], [1, 9], [6, 11], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3467

theorem s_COVER_M8_3469 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3470 : FcLB (evalCNF [[6], [0, 1], [0, 8], [1, 10]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3469

theorem s_COVER_M8_3471 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3472 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [6, 10], [6, 11]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3470 s_COVER_M8_3471

theorem s_COVER_M8_3473 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3472

theorem s_COVER_M8_3474 : FcLB (evalCNF [[0, 8], [1, 10], [6, 11], [0, 1, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3473

theorem s_COVER_M8_3475 : FcLB (evalCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3474

theorem s_COVER_M8_3476 : FcLB (evalCNF [[6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_658

theorem s_COVER_M8_3477 : FcLB (evalCNF [[5, 6], [5, 9], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3478 : FcLB (evalCNF [[0], [5, 6], [5, 9], [6, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3477

theorem s_COVER_M8_3479 : FcLB (evalCNF [[0, 9], [5, 6], [5, 9], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3480 : FcLB (evalCNF [[0, 8], [0, 9], [5, 6], [5, 9], [6, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3478 s_COVER_M8_3479

theorem s_COVER_M8_3481 : FcLB (evalCNF [[0, 8], [5, 6], [5, 9], [6, 11], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3480

theorem s_COVER_M8_3482 : FcLB (evalCNF [[0, 8], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3481

theorem s_COVER_M8_3483 : FcLB (evalCNF [[0, 8], [6, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3482

theorem s_COVER_M8_3484 : FcLB (evalCNF [[0, 8], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1111

theorem s_COVER_M8_3485 : FcLB (evalCNF [[5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2824

theorem s_COVER_M8_3486 : FcLB (evalCNF [[0, 8], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3485

theorem s_COVER_M8_3487 : FcLB (evalCNF [[11], [0, 8], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3486

theorem s_COVER_M8_3488 : FcLB (evalCNF [[0, 8], [5, 9], [0, 1, 9], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1026

theorem s_COVER_M8_3489 : FcLB (evalCNF [[0, 8], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3488

theorem s_COVER_M8_3490 : FcLB (evalCNF [[6], [0, 8], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3489

theorem s_COVER_M8_3491 : FcLB (evalCNF [[1, 10], [6, 11], [4, 5, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_751

theorem s_COVER_M8_3492 : FcLB (evalCNF [[6, 11], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3491

theorem s_COVER_M8_3493 : FcLB (evalCNF [[0], [6, 11], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3492

theorem s_COVER_M8_3494 : FcLB (evalCNF [[0, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1111

theorem s_COVER_M8_3495 : FcLB (evalCNF [[1, 10], [6, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_721

theorem s_COVER_M8_3496 : FcLB (evalCNF [[0, 8], [1, 10], [6, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3495

theorem s_COVER_M8_3497 : FcLB (evalCNF [[0, 8], [1, 10], [0, 1, 9], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3179

theorem s_COVER_M8_3498 : FcLB (evalCNF [[0, 8], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3497

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3499 : FcLB (evalCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  have hn : isNormCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 0 false = [[8], [1, 9], [6, 11], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9], [6, 11], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 0 true = [[6, 11], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[6, 11], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 1 false = [[0, 8], [0, 9], [2, 10], [6, 11], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_1 : isNormCNF [[0, 8], [0, 9], [2, 10], [6, 11], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 1 true = [[0, 8], [6, 11], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [6, 11], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 2 false = [[0, 8], [1, 10], [6, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [1, 10], [6, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 2 true = [[0, 8], [6, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [6, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 4 false = [[0, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]] := rfl
  have hn0_4 : isNormCNF [[0, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 4 true = [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 5 false = [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 5 true = [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 6 false = [[11], [0, 8], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]] := rfl
  have hn0_6 : isNormCNF [[11], [0, 8], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 6 true = [[0, 8], [0, 1, 9], [1, 2, 10], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [0, 1, 9], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 8 false = [[0], [6, 11], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [6, 11], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 8 true = [[6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hr0_9 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 9 false = [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [5, 6, 10]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 9 true = [[0, 8], [6, 11], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [6, 11], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 10 false = [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [4, 5, 9]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [4, 5, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 10 true = [[0, 8], [6, 11], [0, 1, 9], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [6, 11], [0, 1, 9], [4, 5, 9]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 11 false = [[6], [0, 8], [0, 1, 9], [1, 2, 10], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 8], [0, 1, 9], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] 11 true = [[0, 8], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3468) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3468) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3463) (fg_km4 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3463)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3496) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3483) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3496) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3483)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3475) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3454) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3468) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3454) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3454)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3468) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3468) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3487) (fg_km5 hn hn1_6 hr1_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3465 rfl (le_of_ble rfl) s_COVER_M8_3468)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3476) (fg_km5 hn hn0_8 hr1_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3465 rfl (le_of_ble rfl) s_COVER_M8_3468) (fg_km2_d1 hn hr1_8 rfl (le_of_ble rfl) s_COVER_M8_3476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3468) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462) (fg_km4 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3468) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km4 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3490) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3484) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3490) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3484)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3496) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3483) (fg_km2_d1 hn hr0_2 rfl (le_of_ble rfl) s_COVER_M8_3496) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3463)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3475) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3454) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3463) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3454) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3454)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3487) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3463) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3487) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3463)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3476) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3463) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3463) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3490) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3484) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3490) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3484)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3475) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3454) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3496) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3454) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3483)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3496) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3496) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3483) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3483)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3476) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3496) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3483)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_COVER_M8_3496) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km4 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3490) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3484) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3490) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3484)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3475) (fg_km4 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3454)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3475) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3476) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3475) (fg_km4 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3475) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3475)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3475) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3475)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3454) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3454) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3487) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3454)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3476) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3454) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3454) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3454) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3454) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3490) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3484)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3476) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3487) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3487) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3490) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3484) (fg_km5 hn hn0_11 hr1_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3498 rfl (le_of_ble rfl) s_COVER_M8_3487) (fg_km2_d1 hn hr1_11 rfl (le_of_ble rfl) s_COVER_M8_3484)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3476) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3476) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3493) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3476) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3476)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3462) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3462) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3462) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3462) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3490) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3484)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1696) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3490) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3484)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end FcKernel.Certs
