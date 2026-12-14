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
import FcKernel.Certs.COVER_M8_c13

namespace FcKernel.Certs

theorem s_COVER_M8_3500 : FcLB (evalCNF [[3, 8], [5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_865

theorem s_COVER_M8_3501 : FcLB (evalCNF [[0, 8], [1, 10], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_721

theorem s_COVER_M8_3502 : FcLB (evalCNF [[10], [3, 8], [3, 11], [6, 11]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_709

theorem s_COVER_M8_3503 : FcLB (evalCNF [[3, 8], [3, 11], [6, 10], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3504 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [6, 10], [6, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3502 s_COVER_M8_3503

theorem s_COVER_M8_3505 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3504

theorem s_COVER_M8_3506 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [3, 11], [6, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3505

theorem s_COVER_M8_3507 : FcLB (evalCNF [[0, 8], [5, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_508

theorem s_COVER_M8_3508 : FcLB (evalCNF [[1], [0, 8], [5, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3507

theorem s_COVER_M8_3509 : FcLB (evalCNF [[0, 8], [1, 10], [5, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3176 s_COVER_M8_1018 s_COVER_M8_3178 s_COVER_M8_3508 s_COVER_M8_1637

theorem s_COVER_M8_3510 : FcLB (evalCNF [[6], [0, 8], [1, 10], [5, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3509

theorem s_COVER_M8_3511 : FcLB (evalCNF [[3], [6], [0, 8], [1, 10], [5, 9], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3510

theorem s_COVER_M8_3512 : FcLB (evalCNF [[0, 1], [0, 8], [3, 8], [3, 11], [6, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_757 s_COVER_M8_758

theorem s_COVER_M8_3513 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [3, 8], [3, 11], [6, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3512

theorem s_COVER_M8_3514 : FcLB (evalCNF [[5], [0, 1], [0, 8], [1, 10], [3, 8], [3, 11], [6, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3513

theorem s_COVER_M8_3515 : FcLB (evalCNF [[0], [1, 10], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_656

theorem s_COVER_M8_3516 : FcLB (evalCNF [[0], [3], [1, 10], [5, 9], [6, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3515

theorem s_COVER_M8_3517 : FcLB (evalCNF [[11], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_301

theorem s_COVER_M8_3518 : FcLB (evalCNF [[8], [11], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3517

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3519 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]]) 12 :=
  have hn : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 0 false = [[8], [1, 9], [1, 10], [3, 11], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9], [1, 10], [3, 11], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 0 true = [[1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 1 false = [[10], [0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 1 true = [[0, 8], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 3 false = [[8], [11], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[8], [11], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 3 true = [[0, 8], [1, 10], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 10], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 5 false = [[9], [0, 8], [1, 10], [3, 8], [3, 11], [6, 10], [6, 11]] := rfl
  have hn0_5 : isNormCNF [[9], [0, 8], [1, 10], [3, 8], [3, 11], [6, 10], [6, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 5 true = [[0, 8], [1, 10], [3, 8], [3, 11], [6, 11], [0, 1, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [6, 11], [0, 1, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 6 false = [[11], [0, 8], [1, 10], [3, 8], [5, 9], [5, 10], [0, 1, 9]] := rfl
  have hn0_6 : isNormCNF [[11], [0, 8], [1, 10], [3, 8], [5, 9], [5, 10], [0, 1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 6 true = [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 8 false = [[0], [3], [1, 10], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [3], [1, 10], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 8 true = [[1, 10], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] := rfl
  have hn1_8 : isNormCNF [[1, 10], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 9 false = [[5], [0, 1], [0, 8], [1, 10], [3, 8], [3, 11], [6, 11]] := rfl
  have hn0_9 : isNormCNF [[5], [0, 1], [0, 8], [1, 10], [3, 8], [3, 11], [6, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 9 true = [[0, 8], [1, 10], [3, 8], [3, 11], [6, 11], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 10 false = [[1], [0, 8], [3, 8], [3, 11], [5, 6], [5, 9], [6, 11]] := rfl
  have hn0_10 : isNormCNF [[1], [0, 8], [3, 8], [3, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 10 true = [[0, 8], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 11 false = [[3], [6], [0, 8], [1, 10], [5, 9], [0, 1, 9]] := rfl
  have hr1_11 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 11 true = [[0, 8], [1, 10], [3, 8], [5, 9], [0, 1, 9], [5, 6, 10]] := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_714) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_714)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3518) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3501) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3518) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_732) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_732)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_678) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_678)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3516) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_722) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3516) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_732) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_732)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3518) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3501) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3518) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_714) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_714)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_678) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_714) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_714) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_714) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_714)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3518) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3518) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3501) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3518) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3518) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3501) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3518) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3518) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3501) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3518) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3518) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3501) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3518) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3518) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3501) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3501)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_678) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_678)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3516) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_722) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3516) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_722)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3514) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3506) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3514) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3506)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_678) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_678) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_678) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_678)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3516) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3516) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_722) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3516) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3516) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_722) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_722)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3511) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3520 : FcLB (evalCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 14 :=
  have hn : isNormCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 0 false = [[8], [1, 9], [5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9], [5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 0 true = [[3, 8], [5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[3, 8], [5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 1 false = [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_1 : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 1 true = [[0, 8], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 2 false = [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 2 true = [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 3 false = [[8], [2, 11], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[8], [2, 11], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 3 true = [[0, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 5 false = [[9], [0, 8], [3, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hr1_5 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 5 true = [[0, 8], [3, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]] := rfl
  have hr0_6 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 6 false = [[11], [0, 8], [3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_6 : isNormCNF [[11], [0, 8], [3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 6 true = [[0, 8], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 8 false = [[0], [3], [5, 9], [6, 11], [1, 2, 10], [5, 6, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [3], [5, 9], [6, 11], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 8 true = [[5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_8 : isNormCNF [[5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 9 false = [[5], [0, 1], [0, 8], [3, 8], [6, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_9 : isNormCNF [[5], [0, 1], [0, 8], [3, 8], [6, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 9 true = [[0, 8], [3, 8], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [3, 8], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 10 false = [[0, 8], [1, 2], [3, 8], [5, 6], [5, 9], [6, 11], [0, 1, 9], [2, 3, 11]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [1, 2], [3, 8], [5, 6], [5, 9], [6, 11], [0, 1, 9], [2, 3, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 10 true = [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [2, 3, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [2, 3, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 11 false = [[6], [0, 8], [2, 3], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 8], [2, 3], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 11 true = [[0, 8], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3430) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1193) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3430) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3500)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3519) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1193) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3519) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3500)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1194) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1194) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3494)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1193) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3402) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3500) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3402)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1193) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3500)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3519) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3430) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3519) (fg_km4 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3519)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1194) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1194) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3494)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3430) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3402) (fg_km4 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3402) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3402)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3430) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1769)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3519) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3519) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1194) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3494)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3519) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3519) (fg_km3 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3519) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3402)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3519) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3519) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3519) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3519) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3519)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1194) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3402) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3402)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1194) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1194) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3494) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3494)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1194) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3494)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3402) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3402)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km3 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3402) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3402) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3402)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1769) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1113)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3521 : FcLB (evalCNF [[0, 8], [1, 10], [3, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3397

theorem s_COVER_M8_3522 : FcLB (evalCNF [[3, 11], [4, 5], [6, 11], [3, 4, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3214

theorem s_COVER_M8_3523 : FcLB (evalCNF [[3, 11], [6, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3522

theorem s_COVER_M8_3524 : FcLB (evalCNF [[0, 8], [3, 11], [6, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3523

theorem s_COVER_M8_3525 : FcLB (evalCNF [[0, 8], [3, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3128

theorem s_COVER_M8_3526 : FcLB (evalCNF [[0, 8], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3525

theorem s_COVER_M8_3527 : FcLB (evalCNF [[1, 10], [3, 11], [6, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3495

theorem s_COVER_M8_3528 : FcLB (evalCNF [[0, 8], [1, 10], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1110

theorem s_COVER_M8_3529 : FcLB (evalCNF [[1, 10], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_657

theorem s_COVER_M8_3530 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [5, 9], [0, 1, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1110

theorem s_COVER_M8_3531 : FcLB (evalCNF [[3], [0, 8], [1, 10], [5, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_771

theorem s_COVER_M8_3532 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [5, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_771

theorem s_COVER_M8_3533 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3531 s_COVER_M8_3532

theorem s_COVER_M8_3534 : FcLB (evalCNF [[1, 10], [6, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_542

theorem s_COVER_M8_3535 : FcLB (evalCNF [[5], [1, 10], [6, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3534

theorem s_COVER_M8_3536 : FcLB (evalCNF [[1, 10], [5, 9], [6, 11], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_745 s_COVER_M8_744 s_COVER_M8_923 s_COVER_M8_3535 s_COVER_M8_927

theorem s_COVER_M8_3537 : FcLB (evalCNF [[0], [1, 10], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3536

theorem s_COVER_M8_3538 : FcLB (evalCNF [[0], [3], [1, 10], [5, 9], [6, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3537

theorem s_COVER_M8_3539 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [5, 9], [5, 10], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_706

theorem s_COVER_M8_3540 : FcLB (evalCNF [[11], [0, 8], [1, 10], [3, 8], [5, 9], [5, 10], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3539

theorem s_COVER_M8_3541 : FcLB (evalCNF [[6], [0, 8], [1, 10], [5, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_675

theorem s_COVER_M8_3542 : FcLB (evalCNF [[3], [6], [0, 8], [1, 10], [5, 9], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3541

theorem s_COVER_M8_3543 : FcLB (evalCNF [[8], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2681

theorem s_COVER_M8_3544 : FcLB (evalCNF [[8], [11], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3543

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3545 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]]) 12 :=
  have hn : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 0 false = [[8], [1, 9], [1, 10], [3, 11], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9], [1, 10], [3, 11], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 0 true = [[1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 1 false = [[10], [0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 1 true = [[0, 8], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 3 false = [[8], [11], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[8], [11], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 3 true = [[0, 8], [1, 10], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 10], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 5 false = [[9], [0, 8], [1, 10], [3, 8], [3, 11], [6, 10], [6, 11]] := rfl
  have hn0_5 : isNormCNF [[9], [0, 8], [1, 10], [3, 8], [3, 11], [6, 10], [6, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 5 true = [[0, 8], [1, 10], [3, 8], [3, 11], [6, 11], [0, 1, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [6, 11], [0, 1, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 6 false = [[11], [0, 8], [1, 10], [3, 8], [5, 9], [5, 10], [0, 1, 9]] := rfl
  have hn0_6 : isNormCNF [[11], [0, 8], [1, 10], [3, 8], [5, 9], [5, 10], [0, 1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 6 true = [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 8 false = [[0], [3], [1, 10], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 8 true = [[1, 10], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 9 false = [[5], [0, 1], [0, 8], [1, 10], [3, 8], [3, 11], [6, 11]] := rfl
  have hn0_9 : isNormCNF [[5], [0, 1], [0, 8], [1, 10], [3, 8], [3, 11], [6, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 9 true = [[0, 8], [1, 10], [3, 8], [3, 11], [6, 11], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 10 false = [[1], [0, 8], [3, 8], [3, 11], [5, 6], [5, 9], [6, 11]] := rfl
  have hn0_10 : isNormCNF [[1], [0, 8], [3, 8], [3, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 10 true = [[0, 8], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 11 false = [[3], [6], [0, 8], [1, 10], [5, 9], [0, 1, 9]] := rfl
  have hn0_11 : isNormCNF [[3], [6], [0, 8], [1, 10], [5, 9], [0, 1, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 11 true = [[0, 8], [1, 10], [3, 8], [5, 9], [0, 1, 9], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [1, 10], [3, 8], [5, 9], [0, 1, 9], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_781) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_781) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_688) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_688)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3544) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3528) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3544) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_781) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_781) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_688) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_781) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_781) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_688) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_688)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3529) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_781) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_781) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_688) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_781) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_781) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_688) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_781) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_781) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_688) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_688)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3544) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3528) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3544) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3528)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_764) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_737) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_764) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_737)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3540) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3533) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3540) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3533)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3529) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3529)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3514) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3506) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3514) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3506)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3542) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3530) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3542) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3530)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3544) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3544) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3528) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3544) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3544) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3528) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3528)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3529) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3544) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3544) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3528) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3544) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3544) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3528) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3544) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3544) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3528) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3528)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_764) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_764) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_737) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_737)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3529) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_764) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_764) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_737) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_737)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_764) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_764) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_737) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_737)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_764) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_764) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_737) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_737)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3529) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3529)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3514) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3506) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3514) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3506)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3540) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3540) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3533) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3533)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3542) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3530) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3542) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3530)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3529) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3529) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3538) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3529) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3529)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3514) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3514) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3506) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3506)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3542) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3530) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3542) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3530)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3542) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3530) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3542) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3530)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3546 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]]) 7 :=
  have hn : isNormCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 false = [[4], [11], [5, 6]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 true = [[4, 5], [5, 6], [6, 11]] := rfl
  have hn1_3 : isNormCNF [[4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_4 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 4 false = [[3], [5], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 4 true = [[3, 11], [5, 6], [6, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 11], [5, 6], [6, 11]] = true := rfl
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
  cnf_first_gate (vs := [3, 4, 5, 6, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1837 rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1784)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3212 rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1837 rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1784)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1840 rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3212 rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3211 rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3210)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1840 rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3212 rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1752)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1840 rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1840 rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_3547 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3546

theorem s_COVER_M8_3548 : FcLB (evalCNF [[3, 11], [4, 5], [6, 11], [3, 4, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3547

theorem s_COVER_M8_3549 : FcLB (evalCNF [[3, 11], [6, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3548

theorem s_COVER_M8_3550 : FcLB (evalCNF [[1, 10], [3, 11], [6, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3549

theorem s_COVER_M8_3551 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]]) 8 :=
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
  have hn1_4 : isNormCNF [[0, 1], [0, 8], [1, 10], [5, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 5 false = [[4], [10], [0, 1], [0, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [0, 1], [0, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 5 true = [[0, 1], [0, 8], [1, 10], [4, 8]] := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 8 false = [[0], [4], [1, 10], [5, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [4], [1, 10], [5, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 8 true = [[0, 1], [1, 10], [4, 5], [5, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 10], [4, 5], [5, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 10 false = [[1], [5], [0, 8], [4, 8]] := rfl
  have hn0_10 : isNormCNF [[1], [5], [0, 8], [4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 10 true = [[0, 1], [0, 8], [4, 5], [4, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 8], [4, 5], [4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3367 rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3363)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3367 rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3363)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3370 rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3364)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3367 rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3363)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3367 rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3363) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3363)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3370 rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3364)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3373 rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3370 rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3364)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3373 rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3281 rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3370 rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3364)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3370 rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3364) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3364)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3373 rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3266)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3552 : FcLB (evalCNF [[0, 8], [1, 10], [4, 8], [5, 10], [0, 1, 9], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3551

theorem s_COVER_M8_3553 : FcLB (evalCNF [[0, 8], [1, 10], [4, 8], [0, 1, 9], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3552

theorem s_COVER_M8_3554 : FcLB (evalCNF [[11], [0, 8], [1, 10], [4, 8], [0, 1, 9], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3553

theorem s_COVER_M8_3555 : FcLB (evalCNF [[0, 8], [3, 11], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3161 s_COVER_M8_3096

theorem s_COVER_M8_3556 : FcLB (evalCNF [[0, 8], [1, 10], [3, 11], [4, 9], [0, 1, 9], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3555

theorem s_COVER_M8_3557 : FcLB (evalCNF [[0, 8], [1, 10], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3173 s_COVER_M8_3179

theorem s_COVER_M8_3558 : FcLB (evalCNF [[0, 8], [1, 10], [4, 9], [6, 10], [0, 1, 9], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3557

theorem s_COVER_M8_3559 : FcLB (evalCNF [[0, 8], [3, 11], [4, 9], [6, 11], [0, 1, 9], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3555

theorem s_COVER_M8_3560 : FcLB (evalCNF [[8], [3, 11], [6, 10], [6, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3117

theorem s_COVER_M8_3561 : FcLB (evalCNF [[3, 8], [3, 11], [6, 10], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3562 : FcLB (evalCNF [[0, 8], [3, 8], [3, 11], [6, 10], [6, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3560 s_COVER_M8_3561

theorem s_COVER_M8_3563 : FcLB (evalCNF [[0, 8], [3, 11], [6, 10], [6, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3562

theorem s_COVER_M8_3564 : FcLB (evalCNF [[0, 8], [1, 10], [3, 11], [6, 10], [6, 11], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3563

theorem s_COVER_M8_3565 : FcLB (evalCNF [[0, 1], [1, 10], [3, 11], [6, 10], [6, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3165 s_COVER_M8_3166

theorem s_COVER_M8_3566 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [3, 11], [6, 10], [6, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3565

theorem s_COVER_M8_3567 : FcLB (evalCNF [[4], [0, 1], [0, 8], [1, 10], [3, 11], [6, 10], [6, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3566

theorem s_COVER_M8_3568 : FcLB (evalCNF [[1, 10], [4, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3569 : FcLB (evalCNF [[1, 10], [4, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1399

theorem s_COVER_M8_3570 : FcLB (evalCNF [[0], [1, 10], [4, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3569

theorem s_COVER_M8_3571 : FcLB (evalCNF [[0, 8], [1, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1688

theorem s_COVER_M8_3572 : FcLB (evalCNF [[9], [0, 8], [1, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3571

theorem s_COVER_M8_3573 : FcLB (evalCNF [[0], [9], [1, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3082

theorem s_COVER_M8_3574 : FcLB (evalCNF [[0, 8], [1, 10], [4, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3568 s_COVER_M8_768 s_COVER_M8_3570 s_COVER_M8_3572 s_COVER_M8_3573

theorem s_COVER_M8_3575 : FcLB (evalCNF [[3], [0, 8], [1, 10], [4, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3574

theorem s_COVER_M8_3576 : FcLB (evalCNF [[3], [6], [0, 8], [1, 10], [4, 9], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3575

theorem s_COVER_M8_3577 : FcLB (evalCNF [[0, 8], [1, 10], [4, 8], [4, 9], [6, 10], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3114

theorem s_COVER_M8_3578 : FcLB (evalCNF [[11], [0, 8], [1, 10], [4, 8], [4, 9], [6, 10], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3577

theorem s_COVER_M8_3579 : FcLB (evalCNF [[1], [0, 8], [3, 11], [4, 9], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3127

theorem s_COVER_M8_3580 : FcLB (evalCNF [[1], [6], [0, 8], [3, 11], [4, 9], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3579

theorem s_COVER_M8_3581 : FcLB (evalCNF [[11], [0, 8], [4, 9], [0, 1, 9], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1622

theorem s_COVER_M8_3582 : FcLB (evalCNF [[10], [11], [0, 8], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3581

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3583 : FcLB (evalCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]]) 12 :=
  have hn : isNormCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 0 false = [[8], [1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 0 true = [[1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [3, 4, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [3, 4, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 1 false = [[10], [0, 8], [0, 9], [3, 11], [4, 9], [6, 11], [3, 4, 8]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 8], [0, 9], [3, 11], [4, 9], [6, 11], [3, 4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 1 true = [[0, 8], [3, 11], [4, 9], [6, 10], [6, 11], [3, 4, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 11], [4, 9], [6, 10], [6, 11], [3, 4, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 3 false = [[11], [0, 8], [1, 10], [4, 8], [4, 9], [6, 10], [0, 1, 9]] := rfl
  have hn0_3 : isNormCNF [[11], [0, 8], [1, 10], [4, 8], [4, 9], [6, 10], [0, 1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 3 true = [[0, 8], [1, 10], [4, 9], [6, 10], [6, 11], [0, 1, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 10], [4, 9], [6, 10], [6, 11], [0, 1, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 4 false = [[9], [0, 8], [1, 10], [3, 8], [3, 11], [6, 10], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[9], [0, 8], [1, 10], [3, 8], [3, 11], [6, 10], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 4 true = [[0, 8], [1, 10], [3, 11], [6, 10], [6, 11], [0, 1, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 8], [1, 10], [3, 11], [6, 10], [6, 11], [0, 1, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 6 false = [[10], [11], [0, 8], [4, 9], [0, 1, 9], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[10], [11], [0, 8], [4, 9], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 6 true = [[0, 8], [1, 10], [3, 11], [4, 9], [0, 1, 9], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [1, 10], [3, 11], [4, 9], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 8 false = [[0], [1, 10], [3, 4], [3, 11], [4, 9], [6, 10], [6, 11]] := rfl
  have hn0_8 : isNormCNF [[0], [1, 10], [3, 4], [3, 11], [4, 9], [6, 10], [6, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 8 true = [[1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 9 false = [[4], [0, 1], [0, 8], [1, 10], [3, 11], [6, 10], [6, 11]] := rfl
  have hn0_9 : isNormCNF [[4], [0, 1], [0, 8], [1, 10], [3, 11], [6, 10], [6, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 9 true = [[0, 8], [1, 10], [3, 11], [6, 10], [6, 11], [3, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [1, 10], [3, 11], [6, 10], [6, 11], [3, 4, 8]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 10 false = [[1], [6], [0, 8], [3, 11], [4, 9], [3, 4, 8]] := rfl
  have hn0_10 : isNormCNF [[1], [6], [0, 8], [3, 11], [4, 9], [3, 4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 10 true = [[0, 8], [3, 11], [4, 9], [6, 11], [0, 1, 9], [3, 4, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [3, 11], [4, 9], [6, 11], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 11 false = [[3], [6], [0, 8], [1, 10], [4, 9], [0, 1, 9]] := rfl
  have hr1_11 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 11 true = [[0, 8], [1, 10], [4, 9], [6, 10], [0, 1, 9], [3, 4, 8]] := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3188) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3099) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3188) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3099)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3578) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3453) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3578) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3453)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3172) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3144) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3172) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3582) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3556) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3582) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3169) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3169) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3122) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3122)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3567) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3564) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3567) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3564)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3580) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3559) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3580) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3559)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3578) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3453) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3578) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3453)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3172) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3144) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3172) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3582) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3556) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3582) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3188) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3188) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3099) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3099)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3567) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3564) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3567) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3564)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3580) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3559) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3580) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3559)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3578) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3578) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3453) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3453)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3582) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3556) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3582) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3578) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3578) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3453) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3578) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3578) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3453) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3578) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3578) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3453) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3453)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3582) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3556) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3582) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3172) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3172) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3144) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3567) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3564) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3567) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3564)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3580) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3559) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3580) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3559)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3582) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3582) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3556) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3582) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3582) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3556) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3582) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3582) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3556) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3556)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3567) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3564) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3567) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3564)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3580) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3559) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3580) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3559)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3567) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3567) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3564) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3564)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3576) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3558)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3584 : FcLB (evalCNF [[11], [0, 8], [1, 10], [5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3396

theorem s_COVER_M8_3585 : FcLB (evalCNF [[11], [1, 9], [1, 10], [4, 5, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2966

theorem s_COVER_M8_3586 : FcLB (evalCNF [[1, 9], [1, 10], [6, 11], [4, 5, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2969

theorem s_COVER_M8_3587 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [6, 11], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3585 s_COVER_M8_3586

theorem s_COVER_M8_3588 : FcLB (evalCNF [[8], [1, 9], [1, 10], [3, 11], [6, 11], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3587

theorem s_COVER_M8_3589 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]]) 7 :=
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
  cnf_first_gate (vs := [3, 4, 5, 6, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1734 rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1722)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1733 rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1724)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1757 rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1733 rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1724)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1734 rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1722)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1734 rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1722)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1734 rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1722)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1757 rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1755 rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1757 rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1750)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_3590 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3589

theorem s_COVER_M8_3591 : FcLB (evalCNF [[3, 4], [3, 11], [6, 11], [4, 5, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3590

theorem s_COVER_M8_3592 : FcLB (evalCNF [[1, 10], [3, 4], [3, 11], [6, 11], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3591

theorem s_COVER_M8_3593 : FcLB (evalCNF [[0], [1, 10], [3, 4], [3, 11], [6, 11], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3592

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3594 : FcLB (evalCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 14 :=
  have hn : isNormCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 0 false = [[8], [1, 9], [1, 10], [3, 11], [6, 11], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9], [1, 10], [3, 11], [6, 11], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 0 true = [[1, 10], [3, 11], [6, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [3, 11], [6, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 1 false = [[10], [0, 8], [0, 9], [3, 11], [6, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 1 true = [[0, 8], [3, 11], [6, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 3 false = [[11], [0, 8], [1, 10], [4, 8], [0, 1, 9], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[11], [0, 8], [1, 10], [4, 8], [0, 1, 9], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 3 true = [[0, 8], [1, 10], [6, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 10], [6, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 4 false = [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] := rfl
  have hn0_4 : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 4 true = [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [5, 6, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 5 false = [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 5 true = [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 6 false = [[11], [0, 8], [1, 10], [5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_6 : isNormCNF [[11], [0, 8], [1, 10], [5, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 6 true = [[0, 8], [1, 10], [3, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [1, 10], [3, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 8 false = [[0], [1, 10], [3, 4], [3, 11], [6, 11], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [1, 10], [3, 4], [3, 11], [6, 11], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 8 true = [[1, 10], [3, 11], [6, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_8 : isNormCNF [[1, 10], [3, 11], [6, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 9 false = [[0, 1], [0, 8], [1, 10], [3, 11], [4, 5], [6, 11], [3, 4, 8], [5, 6, 10]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [0, 8], [1, 10], [3, 11], [4, 5], [6, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 9 true = [[0, 8], [1, 10], [3, 11], [6, 11], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [1, 10], [3, 11], [6, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 10 false = [[1], [0, 8], [3, 11], [5, 6], [6, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_10 : isNormCNF [[1], [0, 8], [3, 11], [5, 6], [6, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 10 true = [[0, 8], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 11 false = [[3], [6], [0, 8], [1, 10], [0, 1, 9], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[3], [6], [0, 8], [1, 10], [0, 1, 9], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 11 true = [[0, 8], [1, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [1, 10], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3524) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3588) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3588) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3550) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3588) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3588) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3550) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3588) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3588) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3550) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3588) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3588) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3550) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3550)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3527) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3588) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3588) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3550) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3588) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3588) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3550) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3588) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3588) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3550) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3550)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3524) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3524) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3524) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3524) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3524) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3524) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3524) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3422) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3524) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3524)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3545) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3554) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3545) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3496)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3554) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3554) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3496) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3496)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3554) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3554) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3496) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3496)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3527) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3527)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3554) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3496)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3554) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3554) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3496) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3496)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3554) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3398) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3496) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3398)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3545) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3545) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3583) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3545)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3545) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3545) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3584) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3521)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3527) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3545) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3545) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3545)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3545) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3545) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3545) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3545) (fg_km3 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3545) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3398)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3583) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3583) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3584) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3521)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3527) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3527)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3583) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3312)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3526) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3583) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3398) (fg_km4 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3398) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3398)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3527) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3527)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3584) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3521)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3526) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3584) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3398) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3521) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3398)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3527) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3527) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3593) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3527) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3527)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3312) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3398) (fg_km4 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3398) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3398)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1846) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3398) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3526) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3398)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3595 : FcLB (evalCNF [[3, 4], [6, 11], [1, 2, 10], [2, 3, 11], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3446

theorem s_COVER_M8_3596 : FcLB (evalCNF [[0], [3, 4], [6, 11], [1, 2, 10], [2, 3, 11], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3595

theorem s_COVER_M8_3597 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3598 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3599 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3600 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3601 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3602 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3603 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3604 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3605 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3606 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3607 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3608 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3609 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3610 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3611 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3612 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3613 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2401

theorem s_COVER_M8_3614 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 0 false = [[1], [8], [4, 5], [5, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [4, 5], [5, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 0 true = [[1, 10], [4, 5], [4, 8], [5, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [4, 5], [4, 8], [5, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 1 false = [[0], [10], [4, 5], [4, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [4, 5], [4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 1 true = [[0, 8], [4, 5], [4, 8], [5, 10]] := rfl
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
  cnf_first_gate (vs := [0, 1, 4, 5, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3390 rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3380)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3387 rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3379)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3393 rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3384 rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3390 rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3380)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3390 rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3380)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3390 rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3380)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3390 rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3380) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3380)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3387 rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3379)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3387 rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3379)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3387 rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3379) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3379)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3393 rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3381)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3393 rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2270) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3381) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3381)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3615 : FcLB (evalCNF [[0, 8], [1, 10], [4, 8], [5, 10], [0, 1, 9], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3614

theorem s_COVER_M8_3616 : FcLB (evalCNF [[0, 8], [4, 8], [5, 10], [0, 1, 9], [1, 2, 10], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3615

theorem s_COVER_M8_3617 : FcLB (evalCNF [[0, 8], [5, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3616

theorem s_COVER_M8_3618 : FcLB (evalCNF [[11], [0, 8], [5, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3617

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3619 : FcLB (evalCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 16 :=
  have hn : isNormCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 0 false = [[8], [1, 9], [6, 11], [1, 2, 10], [2, 3, 11], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9], [6, 11], [1, 2, 10], [2, 3, 11], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 0 true = [[6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 1 false = [[0, 8], [0, 9], [2, 10], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hr1_1 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 1 true = [[0, 8], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [6, 11], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 2 false = [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 2 true = [[0, 8], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 3 false = [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[0, 8], [2, 11], [4, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 3 true = [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 4 false = [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_4 : isNormCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 4 true = [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 5 false = [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 5 true = [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 6 false = [[11], [0, 8], [5, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_6 : isNormCNF [[11], [0, 8], [5, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 6 true = [[0, 8], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 8 false = [[0], [3, 4], [6, 11], [1, 2, 10], [2, 3, 11], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [3, 4], [6, 11], [1, 2, 10], [2, 3, 11], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 8 true = [[6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_8 : isNormCNF [[6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 9 false = [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 9 true = [[0, 8], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 10 false = [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [1, 2], [5, 6], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 10 true = [[0, 8], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 11 false = [[6], [0, 8], [2, 3], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 8], [2, 3], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 11 true = [[0, 8], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km4 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3401)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3594) (fg_km4 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3594) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3401) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3401)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3607) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3499) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3599) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3520) (fg_km4 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3520) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3520) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3401)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3401)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3618 rfl (le_of_ble rfl) s_COVER_M8_3450) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3450) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3401) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3596) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3403) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3596) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3403)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km4 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3401)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km4 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3401)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3594) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3597) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3520) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km3 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km3 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3596) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km3 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km3 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3448) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3609) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3499) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3603) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3520) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3594) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3520) (fg_km4 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3520)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3594) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km4 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3209)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3594) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3450) (fg_km3 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3594) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3596) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3403) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3596) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3403)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3594) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3594) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km4 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1880)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3608) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3605) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3499) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3612) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3598) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3499) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3610) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3604) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3499) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3613) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3601) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3499) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3611) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3600) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3499) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3606) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3602) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3499) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3520) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km4 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3209)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3520) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3450) (fg_km3 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3520) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3596) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3403) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3596) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3403)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3520) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km4 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3520) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3520) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3520)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3450) (fg_km3 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3596) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3403)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3209) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3209)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3596) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3403) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3450) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km4 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3450) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km4 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3450) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3450)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3596) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3596) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3596) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3403) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3403)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3378) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1880) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3378)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3399)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3620 : FcLB (evalCNF [[0, 1], [0, 7], [2, 11], [6, 7, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3621 : FcLB (evalCNF [[0, 1], [0, 7], [6, 10], [6, 7, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3622 : FcLB (evalCNF [[0, 1], [0, 7], [2, 11], [1, 2, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3623 : FcLB (evalCNF [[0, 7], [2, 11], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3624 : FcLB (evalCNF [[0, 7], [6, 10], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3625 : FcLB (evalCNF [[0, 7], [2, 11]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2347

theorem s_COVER_M8_3626 : FcLB (evalCNF [[6], [0, 7], [2, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3625

theorem s_COVER_M8_3627 : FcLB (evalCNF [[7], [6, 10]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2565

theorem s_COVER_M8_3628 : FcLB (evalCNF [[0, 7], [6, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3627

theorem s_COVER_M8_3629 : FcLB (evalCNF [[11], [0, 7], [6, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3628

theorem s_COVER_M8_3630 : FcLB (evalCNF [[6], [11], [0, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1353

theorem s_COVER_M8_3631 : FcLB (evalCNF [[0, 7], [2, 11], [6, 10], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3623 s_COVER_M8_3624 s_COVER_M8_3626 s_COVER_M8_3629 s_COVER_M8_3630

theorem s_COVER_M8_3632 : FcLB (evalCNF [[0, 1], [0, 7], [6, 10], [1, 2, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3633 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3634 : FcLB (evalCNF [[11], [0, 1], [0, 7], [1, 10], [6, 10]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3633

theorem s_COVER_M8_3635 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3636 : FcLB (evalCNF [[6], [0, 1], [0, 7], [1, 2], [2, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3635

theorem s_COVER_M8_3637 : FcLB (evalCNF [[0], [2, 10], [2, 11], [6, 10], [6, 7, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_890

theorem s_COVER_M8_3638 : FcLB (evalCNF [[0, 1], [0, 7], [6, 7], [6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3639 : FcLB (evalCNF [[2], [0, 1], [0, 7], [6, 7], [6, 10]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3638

theorem s_COVER_M8_3640 : FcLB (evalCNF [[0, 1], [0, 7], [2, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3641 : FcLB (evalCNF [[10], [0, 1], [0, 7], [2, 11], [7, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3640

theorem s_COVER_M8_3642 : FcLB (evalCNF [[0, 1], [6, 10], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3643 : FcLB (evalCNF [[2, 11], [6, 10], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3644 : FcLB (evalCNF [[0, 1], [6, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2530

theorem s_COVER_M8_3645 : FcLB (evalCNF [[2], [0, 1], [6, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3644

theorem s_COVER_M8_3646 : FcLB (evalCNF [[10], [2, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1935

theorem s_COVER_M8_3647 : FcLB (evalCNF [[2, 11], [6, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3646

theorem s_COVER_M8_3648 : FcLB (evalCNF [[1], [2, 11], [6, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3647

theorem s_COVER_M8_3649 : FcLB (evalCNF [[1], [2], [6, 10]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2566

theorem s_COVER_M8_3650 : FcLB (evalCNF [[0, 1], [2, 11], [6, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3642 s_COVER_M8_3643 s_COVER_M8_3645 s_COVER_M8_3648 s_COVER_M8_3649

theorem s_COVER_M8_3651 : FcLB (evalCNF [[0], [2, 11], [6, 10], [6, 11], [1, 2, 10]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3197

theorem s_COVER_M8_3652 : FcLB (evalCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]]) 9 :=
  have hn : isNormCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 0 false = [[1], [7], [2, 11], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 11], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 0 true = [[2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 1 false = [[0], [2, 10], [2, 11], [6, 10], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 10], [2, 11], [6, 10], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 1 true = [[0, 7], [2, 11], [6, 10], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 11], [6, 10], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 2 false = [[11], [0, 1], [0, 7], [1, 10], [6, 10]] := rfl
  have hn0_2 : isNormCNF [[11], [0, 1], [0, 7], [1, 10], [6, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 2 true = [[0, 1], [0, 7], [6, 10], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 7], [6, 10], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 6 false = [[10], [0, 1], [0, 7], [2, 11], [7, 11]] := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 6 true = [[0, 1], [0, 7], [2, 11], [1, 2, 10]] := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 7 false = [[0], [2, 11], [6, 10], [6, 11], [1, 2, 10]] := rfl
  have hn0_7 : isNormCNF [[0], [2, 11], [6, 10], [6, 11], [1, 2, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 7 true = [[0, 1], [2, 11], [6, 10], [1, 2, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [2, 11], [6, 10], [1, 2, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 10 false = [[6], [0, 1], [0, 7], [1, 2], [2, 11]] := rfl
  have hn0_10 : isNormCNF [[6], [0, 1], [0, 7], [1, 2], [2, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 10 true = [[0, 1], [0, 7], [2, 11], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 7], [2, 11], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 11 false = [[2], [0, 1], [0, 7], [6, 7], [6, 10]] := rfl
  have hn0_11 : isNormCNF [[2], [0, 1], [0, 7], [6, 7], [6, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] 11 true = [[0, 1], [0, 7], [6, 10], [1, 2, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 7], [6, 10], [1, 2, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 6, 7, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3637) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3631) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_840) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3621) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_840) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3622)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3651) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3650) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_840) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_840) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_840)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3639) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_840) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_840)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3621) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3621)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3637) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3637) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3631) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3631)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3639) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3639) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3621) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3621) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3634) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3621) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3621)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3641) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3622) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3622)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3620)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3639) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3639) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3632)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3636) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3620) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3620)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3653 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 0 false = [[1], [7], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 0 true = [[1, 10], [6, 7], [6, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 1 false = [[0], [10], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 1 true = [[0, 7], [6, 7], [6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [6, 7], [6, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 6 false = [[7], [10], [0, 1]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [0, 1]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 6 true = [[0, 1], [0, 7], [1, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [1, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 7 false = [[0], [6], [1, 10]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 7 true = [[0, 1], [1, 10], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 10], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 10 false = [[1], [6], [0, 7]] := rfl
  have hn0_10 : isNormCNF [[1], [6], [0, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 10 true = [[0, 1], [0, 7], [6, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 7], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 6, 7, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2535 rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2525)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2535 rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2525)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2535 rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2525)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2535 rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2525) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2525)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2554 rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2551)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2532 rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2527)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2532 rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2527) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2527)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2554 rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2551)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2554 rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2551)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2553 rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2528) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_3654 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [6, 10], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3653

theorem s_COVER_M8_3655 : FcLB (evalCNF [[0, 1], [0, 7], [6, 10], [1, 2, 10], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3654

theorem s_COVER_M8_3656 : FcLB (evalCNF [[0, 1], [0, 7], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3652 s_COVER_M8_3655

theorem s_COVER_M8_3657 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3656

theorem s_COVER_M8_3658 : FcLB (evalCNF [[0, 1], [0, 7, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3657

theorem s_COVER_M8_3659 : FcLB (evalCNF [[0, 1], [1, 2], [3, 8], [0, 7, 8], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1206

theorem s_COVER_M8_3660 : FcLB (evalCNF [[0, 1], [1, 2], [3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_957 s_COVER_M8_3659

theorem s_COVER_M8_3661 : FcLB (evalCNF [[0, 1], [1, 2], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3660

theorem s_COVER_M8_3662 : FcLB (evalCNF [[0, 1], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3661

theorem s_COVER_M8_3663 : FcLB (evalCNF [[4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2252

theorem s_COVER_M8_3664 : FcLB (evalCNF [[0, 1], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3663

theorem s_COVER_M8_3665 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]]) 7 :=
  have hn : isNormCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 false = [[4], [11], [5, 6]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 true = [[4, 5], [5, 6], [6, 11]] := rfl
  have hn1_3 : isNormCNF [[4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_4 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 4 false = [[3], [5], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 4 true = [[3, 11], [5, 6], [6, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 5 false = [[4], [6], [3, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 5 true = [[3, 4], [3, 11], [6, 11]] := rfl
  have hr0_6 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 6 false = [[5], [11], [3, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [3, 4]] = true := rfl
  have hr1_6 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 6 true = [[3, 4], [3, 11], [4, 5]] := rfl
  have hn1_6 : isNormCNF [[3, 4], [3, 11], [4, 5]] = true := rfl
  have hr0_11 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 11 false = [[3], [6], [4, 5]] := rfl
  have hn0_11 : isNormCNF [[3], [6], [4, 5]] = true := rfl
  have hr1_11 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 11 true = [[3, 4], [4, 5], [5, 6]] := rfl
  have hn1_11 : isNormCNF [[3, 4], [4, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3211 rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3210)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3212 rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1837 rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1784)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1840 rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1784) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3212 rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3211 rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3210)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1840 rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3212 rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1752)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3212 rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1752)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1840 rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1651)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_3666 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3665

theorem s_COVER_M8_3667 : FcLB (evalCNF [[3, 11], [4, 5], [5, 6], [3, 4, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3666

theorem s_COVER_M8_3668 : FcLB (evalCNF [[4, 5], [5, 6], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3667

theorem s_COVER_M8_3669 : FcLB (evalCNF [[1, 2], [4, 5], [5, 6], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3668

theorem s_COVER_M8_3670 : FcLB (evalCNF [[4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2253

theorem s_COVER_M8_3671 : FcLB (evalCNF [[3, 11], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2075 s_COVER_M8_3667

theorem s_COVER_M8_3672 : FcLB (evalCNF [[1], [3, 11], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3671

theorem s_COVER_M8_3673 : FcLB (evalCNF [[1, 2], [2, 11], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3674 : FcLB (evalCNF [[1], [7], [2, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2347

theorem s_COVER_M8_3675 : FcLB (evalCNF [[0], [2], [7, 11]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_26

theorem s_COVER_M8_3676 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 0 false = [[1], [7], [2, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 0 true = [[1, 2], [2, 11], [7, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 11], [7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 1 false = [[0], [2], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 1 true = [[0, 7], [2, 11], [7, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 2 false = [[1], [11], [0, 7]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [0, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 2 true = [[0, 1], [0, 7], [7, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 7], [7, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 7 false = [[0], [11], [1, 2]] := rfl
  have hn0_7 : isNormCNF [[0], [11], [1, 2]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 7 true = [[0, 1], [1, 2], [2, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [2, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 11 false = [[2], [7], [0, 1]] := rfl
  have hn0_11 : isNormCNF [[2], [7], [0, 1]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 11 true = [[0, 1], [0, 7], [1, 2]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 7], [1, 2]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3675 rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2335)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3674 rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3673)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3674 rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3673)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1357 rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3675 rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2335)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3675 rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2335)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3675 rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2335)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1356 rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1357 rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2334) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1357 rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_3677 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3676

theorem s_COVER_M8_3678 : FcLB (evalCNF [[0, 1], [1, 2], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3677

theorem s_COVER_M8_3679 : FcLB (evalCNF [[0, 1], [1, 2], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_252 s_COVER_M8_3678

theorem s_COVER_M8_3680 : FcLB (evalCNF [[5], [0, 1], [1, 2], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3679

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3681 : FcLB (evalCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 14 :=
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
  have hn0_2 : isNormCNF [[1], [3, 11], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 2 true = [[0, 1], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 3 false = [[0, 1], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 1], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 3 true = [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 4 false = [[5], [0, 1], [1, 2], [3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hr1_4 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 6], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 4 true = [[0, 1], [1, 2], [5, 6], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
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
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3669) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3669)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3664) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3664)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3669)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2229) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2230) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3669) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2230)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3680) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3680) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3669)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3669)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2254) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3669) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3669)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3664) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3664)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km4 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3670)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2229) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2229)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2230) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2230) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3670) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2230)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3680) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3680) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3670)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3670)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3670) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3670) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3670)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3664)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2229) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3664) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3664) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3664) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3664)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3672) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3664) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3664)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2229) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km3 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2230)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3680) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2363)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2363) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2363)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2229) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2229) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2229) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2229) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2229) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2229)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3680) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3680) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km4 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2230)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km4 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2230)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km3 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2230) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2230) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2230)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3680) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3680) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3680) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3680) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2196) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2196)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2182)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2279) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2279)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2217) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2182)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3682 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]]) 7 :=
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
  have hn1_2 : isNormCNF [[0, 1], [0, 7], [7, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 7 false = [[0], [11], [1, 2]] := rfl
  have hn0_7 : isNormCNF [[0], [11], [1, 2]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 7 true = [[0, 1], [1, 2], [2, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [2, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 11 false = [[2], [7], [0, 1]] := rfl
  have hn0_11 : isNormCNF [[2], [7], [0, 1]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 11 true = [[0, 1], [0, 7], [1, 2]] := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3675 rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2335)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3674 rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3673)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1356 rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1357 rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3673) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3675 rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2335)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3675 rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2335)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1357 rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2335) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1356 rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1350)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1357 rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1357 rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1350) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_3683 : FcLB (evalCNF [[0, 1], [0, 7], [2, 11], [7, 11], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3682

theorem s_COVER_M8_3684 : FcLB (evalCNF [[0, 1], [0, 7], [7, 11], [1, 2, 10], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3683

theorem s_COVER_M8_3685 : FcLB (evalCNF [[0, 1], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3684

theorem s_COVER_M8_3686 : FcLB (evalCNF [[0, 1], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3685

theorem s_COVER_M8_3687 : FcLB (evalCNF [[0, 1], [4, 8], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3688 : FcLB (evalCNF [[0], [4, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1455

theorem s_COVER_M8_3689 : FcLB (evalCNF [[0, 1], [4, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3688

theorem s_COVER_M8_3690 : FcLB (evalCNF [[7], [0, 1], [4, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3689

theorem s_COVER_M8_3691 : FcLB (evalCNF [[0, 1], [4, 8], [7, 11], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3687 s_COVER_M8_109 s_COVER_M8_3690 s_COVER_M8_1342 s_COVER_M8_1343

theorem s_COVER_M8_3692 : FcLB (evalCNF [[5], [0, 1], [4, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3691

theorem s_COVER_M8_3693 : FcLB (evalCNF [[0, 1], [4, 5], [4, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3691

theorem s_COVER_M8_3694 : FcLB (evalCNF [[0, 1], [4, 5], [4, 8], [5, 10], [7, 11], [0, 7, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3692 s_COVER_M8_3693

theorem s_COVER_M8_3695 : FcLB (evalCNF [[0, 1], [4, 5], [5, 10], [7, 11], [0, 7, 8], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3694

theorem s_COVER_M8_3696 : FcLB (evalCNF [[0, 1], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_789 s_COVER_M8_955

theorem s_COVER_M8_3697 : FcLB (evalCNF [[0, 1], [3, 8], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1347 s_COVER_M8_3696

theorem s_COVER_M8_3698 : FcLB (evalCNF [[0, 1], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3697

theorem s_COVER_M8_3699 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]]) 8 :=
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
  have hn1_4 : isNormCNF [[0, 1], [0, 8], [1, 10], [5, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 5 false = [[4], [10], [0, 1], [0, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [0, 1], [0, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 5 true = [[0, 1], [0, 8], [1, 10], [4, 8]] := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 8 false = [[0], [4], [1, 10], [5, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [4], [1, 10], [5, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 8 true = [[0, 1], [1, 10], [4, 5], [5, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 10], [4, 5], [5, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 10 false = [[1], [5], [0, 8], [4, 8]] := rfl
  have hn0_10 : isNormCNF [[1], [5], [0, 8], [4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 8], [1, 10], [4, 5], [4, 8], [5, 10]] 10 true = [[0, 1], [0, 8], [4, 5], [4, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 8], [4, 5], [4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3272 rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3262) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3262)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3278 rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3265) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3265)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3373 rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3269 rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3264) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3264)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3275 rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3263) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3263)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3373 rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1777) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3266) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3266)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3700 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [4, 8], [5, 10], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3699

theorem s_COVER_M8_3701 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [5, 10], [1, 2, 10], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3700

theorem s_COVER_M8_3702 : FcLB (evalCNF [[0, 1], [4, 5], [5, 10], [0, 7, 8], [1, 2, 10], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3701

theorem s_COVER_M8_3703 : FcLB (evalCNF [[4, 5], [5, 10], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2789

theorem s_COVER_M8_3704 : FcLB (evalCNF [[0, 1], [4, 5], [5, 10], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3703

theorem s_COVER_M8_3705 : FcLB (evalCNF [[3, 11], [7, 11], [3, 4, 8]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_73

theorem s_COVER_M8_3706 : FcLB (evalCNF [[3, 11], [7, 11], [0, 7, 8], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1904 s_COVER_M8_3705

theorem s_COVER_M8_3707 : FcLB (evalCNF [[5], [3, 11], [7, 11], [0, 7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3706

theorem s_COVER_M8_3708 : FcLB (evalCNF [[3, 11], [7, 8], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3709 : FcLB (evalCNF [[3, 11], [7, 11], [0, 7, 8]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3708

theorem s_COVER_M8_3710 : FcLB (evalCNF [[3, 11], [7, 11], [0, 7, 8], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_105 s_COVER_M8_3709

theorem s_COVER_M8_3711 : FcLB (evalCNF [[3, 11], [4, 5], [7, 11], [0, 7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3710

theorem s_COVER_M8_3712 : FcLB (evalCNF [[3, 11], [4, 5], [5, 10], [7, 11], [0, 7, 8], [3, 4, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3707 s_COVER_M8_3711

theorem s_COVER_M8_3713 : FcLB (evalCNF [[4, 5], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3712

theorem s_COVER_M8_3714 : FcLB (evalCNF [[2, 3], [2, 10], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3715 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]]) 7 :=
  have hn : isNormCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 false = [[3], [10], [4, 5]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 true = [[3, 4], [4, 5], [5, 10]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 false = [[2], [4], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 true = [[2, 10], [4, 5], [5, 10]] := rfl
  have hn1_3 : isNormCNF [[2, 10], [4, 5], [5, 10]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 false = [[3], [5], [2, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 true = [[2, 3], [2, 10], [5, 10]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [2, 10], [5, 10]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 false = [[4], [10], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 true = [[2, 3], [2, 10], [3, 4]] := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 false = [[2], [5], [3, 4]] := rfl
  have hn0_10 : isNormCNF [[2], [5], [3, 4]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 true = [[2, 3], [3, 4], [4, 5]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [3, 4], [4, 5]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2459 rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2451)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2456 rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2453)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2460 rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2461 rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2453) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2459 rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2451)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2460 rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2459 rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2451) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2451)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2460 rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2452)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2461 rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3714) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2460 rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1542) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2452) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2452)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_3716 : FcLB (evalCNF [[2, 3], [2, 10], [4, 5], [5, 10], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3715

theorem s_COVER_M8_3717 : FcLB (evalCNF [[2, 3], [4, 5], [5, 10], [1, 2, 10], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3716

theorem s_COVER_M8_3718 : FcLB (evalCNF [[4, 5], [5, 10], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3717

theorem s_COVER_M8_3719 : FcLB (evalCNF [[4, 5], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3718

theorem s_COVER_M8_3720 : FcLB (evalCNF [[0, 1], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3696

theorem s_COVER_M8_3721 : FcLB (evalCNF [[0, 1], [4, 5], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3720

theorem s_COVER_M8_3722 : FcLB (evalCNF [[11], [0, 1], [0, 8], [4, 5], [4, 8], [5, 10], [1, 2, 10]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3700

theorem s_COVER_M8_3723 : FcLB (evalCNF [[2, 11], [5, 10], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3724 : FcLB (evalCNF [[0, 1], [2, 11], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3725 : FcLB (evalCNF [[2, 11], [5, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2446

theorem s_COVER_M8_3726 : FcLB (evalCNF [[1], [2, 11], [5, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3725

theorem s_COVER_M8_3727 : FcLB (evalCNF [[2], [0, 1]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_79

theorem s_COVER_M8_3728 : FcLB (evalCNF [[0, 1], [2, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3727

theorem s_COVER_M8_3729 : FcLB (evalCNF [[10], [0, 1], [2, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3728

theorem s_COVER_M8_3730 : FcLB (evalCNF [[10], [2, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2090

theorem s_COVER_M8_3731 : FcLB (evalCNF [[1], [10], [2, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3730

theorem s_COVER_M8_3732 : FcLB (evalCNF [[0, 1], [2, 11], [5, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3723 s_COVER_M8_3724 s_COVER_M8_3726 s_COVER_M8_3729 s_COVER_M8_3731

theorem s_COVER_M8_3733 : FcLB (evalCNF [[4], [0, 1], [2, 11], [5, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3732

theorem s_COVER_M8_3734 : FcLB (evalCNF [[0, 1], [2, 11], [4, 5], [5, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3732

theorem s_COVER_M8_3735 : FcLB (evalCNF [[0, 1], [2, 11], [4, 5], [4, 8], [5, 10], [1, 2, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3733 s_COVER_M8_3734

theorem s_COVER_M8_3736 : FcLB (evalCNF [[0, 1], [2, 11], [4, 5], [4, 8], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10]]) 12 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3722 s_COVER_M8_3735

theorem s_COVER_M8_3737 : FcLB (evalCNF [[10], [3, 4], [3, 11], [4, 5]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1723

theorem s_COVER_M8_3738 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3739 : FcLB (evalCNF [[1, 10], [3, 4], [3, 11], [4, 5], [5, 10]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3737 s_COVER_M8_3738

theorem s_COVER_M8_3740 : FcLB (evalCNF [[0, 1], [1, 10], [3, 4], [3, 11], [4, 5], [5, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3739

theorem s_COVER_M8_3741 : FcLB (evalCNF [[3, 4], [3, 11], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3742 : FcLB (evalCNF [[0], [3, 4], [3, 11], [7, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3741

theorem s_COVER_M8_3743 : FcLB (evalCNF [[0, 7], [3, 4], [3, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3744 : FcLB (evalCNF [[0, 1], [0, 7], [3, 4], [3, 11], [7, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3742 s_COVER_M8_3743

theorem s_COVER_M8_3745 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [3, 4], [3, 11], [7, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3744

theorem s_COVER_M8_3746 : FcLB (evalCNF [[11], [3, 4], [4, 5], [5, 10]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2453

theorem s_COVER_M8_3747 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3748 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 10], [7, 11]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3746 s_COVER_M8_3747

theorem s_COVER_M8_3749 : FcLB (evalCNF [[0, 7], [3, 4], [3, 11], [4, 5], [5, 10], [7, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3748

end FcKernel.Certs
