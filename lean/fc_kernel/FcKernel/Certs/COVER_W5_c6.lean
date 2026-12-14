import FcKernel.CertHelpers
import FcKernel.Certs.COVER_W5_c0
import FcKernel.Certs.COVER_W5_c1
import FcKernel.Certs.COVER_W5_c2
import FcKernel.Certs.COVER_W5_c3
import FcKernel.Certs.COVER_W5_c4
import FcKernel.Certs.COVER_W5_c5

namespace FcKernel.Certs

theorem s_COVER_W5_1500 : FcLB (evalCNF [[5, 6], [8, 9], [0, 1, 9], [0, 4, 6, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1499

theorem s_COVER_W5_1501 : FcLB (evalCNF [[1, 3], [1, 9], [5, 6], [8, 9], [3, 4, 5], [4, 6, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_144

theorem s_COVER_W5_1502 : FcLB (evalCNF [[1, 3], [1, 9], [5, 6], [3, 4, 5]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1503 : FcLB (evalCNF [[1, 3], [5, 6], [0, 1, 9], [3, 4, 5]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1502

theorem s_COVER_W5_1504 : FcLB (evalCNF [[4, 5], [5, 6], [0, 4, 6, 8]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_322

theorem s_COVER_W5_1505 : FcLB (evalCNF [[4, 5], [5, 6], [8, 9], [0, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1504

theorem s_COVER_W5_1506 : FcLB (evalCNF [[1], [4, 5], [5, 6], [8, 9], [0, 4, 6, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1505

theorem s_COVER_W5_1507 : FcLB (evalCNF [[0, 9], [8, 9], [0, 4, 6, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_890

theorem s_COVER_W5_1508 : FcLB (evalCNF [[0, 9], [5, 6], [8, 9], [0, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1507

theorem s_COVER_W5_1509 : FcLB (evalCNF [[3], [0, 9], [5, 6], [8, 9], [0, 4, 6, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1508

theorem s_COVER_W5_1510 : FcLB (evalCNF [[1, 3], [8, 9], [0, 1, 9], [3, 4, 5]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1428

theorem s_COVER_W5_1511 : FcLB (evalCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]]) 11 :=
  have hn : isNormCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] = true := rfl
  have hr0_0 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 0 false = [[1, 3], [1, 9], [5, 6], [8, 9], [3, 4, 5], [4, 6, 8]] := rfl
  have hn0_0 : isNormCNF [[1, 3], [1, 9], [5, 6], [8, 9], [3, 4, 5], [4, 6, 8]] = true := rfl
  have hr1_0 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 0 true = [[1, 3], [5, 6], [8, 9], [3, 4, 5]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [5, 6], [8, 9], [3, 4, 5]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 1 false = [[3], [0, 9], [5, 6], [8, 9], [0, 4, 6, 8]] := rfl
  have hn0_1 : isNormCNF [[3], [0, 9], [5, 6], [8, 9], [0, 4, 6, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 1 true = [[5, 6], [8, 9], [3, 4, 5], [0, 4, 6, 8]] := rfl
  have hn1_1 : isNormCNF [[5, 6], [8, 9], [3, 4, 5], [0, 4, 6, 8]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 3 false = [[1], [4, 5], [5, 6], [8, 9], [0, 4, 6, 8]] := rfl
  have hn0_3 : isNormCNF [[1], [4, 5], [5, 6], [8, 9], [0, 4, 6, 8]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 3 true = [[5, 6], [8, 9], [0, 1, 9], [0, 4, 6, 8]] := rfl
  have hn1_3 : isNormCNF [[5, 6], [8, 9], [0, 1, 9], [0, 4, 6, 8]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 4 false = [[1, 3], [3, 5], [5, 6], [8, 9], [0, 1, 9], [0, 6, 8]] := rfl
  have hn0_4 : isNormCNF [[1, 3], [3, 5], [5, 6], [8, 9], [0, 1, 9], [0, 6, 8]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 4 true = [[1, 3], [5, 6], [8, 9], [0, 1, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 5 false = [[6], [1, 3], [3, 4], [8, 9], [0, 1, 9]] := rfl
  have hn0_5 : isNormCNF [[6], [1, 3], [3, 4], [8, 9], [0, 1, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 5 true = [[1, 3], [8, 9], [0, 1, 9], [0, 4, 6, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [8, 9], [0, 1, 9], [0, 4, 6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 6 false = [[5], [1, 3], [8, 9], [0, 1, 9], [0, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [1, 3], [8, 9], [0, 1, 9], [0, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 6 true = [[1, 3], [8, 9], [0, 1, 9], [3, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [8, 9], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 8 false = [[9], [1, 3], [5, 6], [0, 4, 6], [3, 4, 5]] := rfl
  have hr1_8 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 8 true = [[1, 3], [5, 6], [0, 1, 9], [3, 4, 5]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [5, 6], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 9 false = [[8], [0, 1], [1, 3], [5, 6], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [1, 3], [5, 6], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] 9 true = [[1, 3], [5, 6], [3, 4, 5], [0, 4, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [5, 6], [3, 4, 5], [0, 4, 6, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1501) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1501) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1509) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1501) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1501) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1506) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1501) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1501) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1495) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1501) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1496) (fg_km3 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1501) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1496)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1501) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1501) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1501)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1501) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1501) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1501) (fg_km3 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1501) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1493)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1506) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1500) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1506) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1500)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1495) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1509) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1495) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1509) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1496) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1498) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1496)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1509) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1498)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1509) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1509) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1493) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1498) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1493)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1495) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1506) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1495) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1506) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1496) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1500) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1496)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1506) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1500)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1506) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1500)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1506) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1493) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1500) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1493)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1495) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1496) (fg_km3 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1495) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1496)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1495) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1495) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1495)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1495) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1495) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1495) (fg_km3 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1495) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1493)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km5 hn hn1_6 hr0_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1429 rfl (le_of_ble rfl) s_COVER_W5_1496) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1496) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1496)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km6 hn hn0_5 hr0_5 hr1_8 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1503 rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1496)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1429 rfl (le_of_ble rfl) s_COVER_W5_1496) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1493) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1496) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1496)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km6 hn hn1_6 hr1_6 hr1_8 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1503 rfl (le_of_ble rfl) s_COVER_W5_480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km5 hn hn0_9 hr1_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1510 rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1493)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km5 hn hn0_9 hr1_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1503 rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1493)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1512 : FcLB (evalCNF [[0, 9], [0, 6, 8], [7, 8, 9]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_991

theorem s_COVER_W5_1513 : FcLB (evalCNF [[0, 1, 9], [0, 6, 8], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1512

theorem s_COVER_W5_1514 : FcLB (evalCNF [[1, 3], [0, 1, 9], [0, 6, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1513

theorem s_COVER_W5_1515 : FcLB (evalCNF [[9], [6, 7]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1308

theorem s_COVER_W5_1516 : FcLB (evalCNF [[0, 9], [6, 7]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1515

theorem s_COVER_W5_1517 : FcLB (evalCNF [[0, 9], [7, 8, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_642

theorem s_COVER_W5_1518 : FcLB (evalCNF [[9], [6, 7], [6, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1355

theorem s_COVER_W5_1519 : FcLB (evalCNF [[0, 6], [0, 9], [6, 7], [7, 9]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1520 : FcLB (evalCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]]) 6 :=
  have hn : isNormCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 0 false = [[9], [6, 7], [6, 8]] := rfl
  have hr1_0 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 0 true = [[6, 7], [7, 8, 9]] := rfl
  have hr0_6 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 6 false = [[7], [0, 8], [0, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [0, 8], [0, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 6 true = [[0, 9], [7, 8, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 7 false = [[6], [0, 9], [8, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 9], [8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 7 true = [[0, 9], [0, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [0, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 8 false = [[0, 6], [0, 9], [6, 7], [7, 9]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [0, 9], [6, 7], [7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 8 true = [[0, 9], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 9 false = [[0], [6, 7], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[0], [6, 7], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 9 true = [[6, 7], [0, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [0, 6, 8]] = true := rfl
  cnf_first_gate (vs := [0, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1518) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1518) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1357) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1518) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1518) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1357) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1518) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1518) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1357) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1518) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1518) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1357) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1357)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1378) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1378) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1517) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1517)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1378) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1378) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1517) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1517)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1381) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1356) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1381) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1356)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1519) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1516) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1519) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1516)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1381) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1356) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1381) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1356)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1381) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1356) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1381) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1356)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_1521 : FcLB (evalCNF [[0, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]]) 8 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1520 s_COVER_W5_1512

theorem s_COVER_W5_1522 : FcLB (evalCNF [[0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1521

theorem s_COVER_W5_1523 : FcLB (evalCNF [[0, 6, 8], [5, 6, 7], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1384

theorem s_COVER_W5_1524 : FcLB (evalCNF [[3, 5], [0, 6, 8], [5, 6, 7], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1523

theorem s_COVER_W5_1525 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]]) 8 :=
  have hn : isNormCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 1 false = [[3], [9], [5, 6], [6, 8]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [5, 6], [6, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 1 true = [[3, 5], [5, 6], [6, 8], [8, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 3 false = [[1], [5], [6, 8], [8, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [5], [6, 8], [8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 3 true = [[1, 9], [5, 6], [6, 8], [8, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 5 false = [[3], [6], [1, 9], [8, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [1, 9], [8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 5 true = [[1, 3], [1, 9], [6, 8], [8, 9]] := rfl
  have hr0_6 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 6 false = [[5], [8], [1, 3], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [8], [1, 3], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 6 true = [[1, 3], [1, 9], [3, 5], [8, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [1, 9], [3, 5], [8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 8 false = [[6], [9], [1, 3], [3, 5]] := rfl
  have hn0_8 : isNormCNF [[6], [9], [1, 3], [3, 5]] = true := rfl
  have hr1_8 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 8 true = [[1, 3], [1, 9], [3, 5], [5, 6]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [1, 9], [3, 5], [5, 6]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 9 false = [[1], [8], [3, 5], [5, 6]] := rfl
  have hn0_9 : isNormCNF [[1], [8], [3, 5], [5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 9 true = [[1, 3], [3, 5], [5, 6], [6, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 5], [5, 6], [6, 8]] = true := rfl
  cnf_first_gate (vs := [1, 3, 5, 6, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1487 rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1479)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_134 rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_130)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1487 rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1479)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_137 rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_143 rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_134 rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_130)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_140 rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_129)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_137 rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_143 rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_134 rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_130)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_134 rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_130)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_134 rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_130)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_137 rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_143 rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_143 rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1526 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [6, 8], [5, 6, 7], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1525

theorem s_COVER_W5_1527 : FcLB (evalCNF [[3], [0, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1367

theorem s_COVER_W5_1528 : FcLB (evalCNF [[6, 7], [0, 1, 9], [0, 6, 8], [7, 8, 9]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1422 s_COVER_W5_1396

theorem s_COVER_W5_1529 : FcLB (evalCNF [[3], [6, 7], [0, 1, 9], [0, 6, 8], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1528

theorem s_COVER_W5_1530 : FcLB (evalCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]]) 11 :=
  have hn : isNormCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 0 false = [[1, 3], [1, 9], [3, 5], [6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 3], [1, 9], [3, 5], [6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 0 true = [[1, 3], [3, 5], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [3, 5], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 1 false = [[3], [0, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn0_1 : isNormCNF [[3], [0, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 1 true = [[3, 5], [0, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [0, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 3 false = [[1], [5], [0, 6, 8], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [5], [0, 6, 8], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 3 true = [[0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 5 false = [[3], [6, 7], [0, 1, 9], [0, 6, 8], [7, 8, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [6, 7], [0, 1, 9], [0, 6, 8], [7, 8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 5 true = [[1, 3], [0, 1, 9], [0, 6, 8], [7, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [0, 1, 9], [0, 6, 8], [7, 8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 6 false = [[0, 8], [1, 3], [3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [1, 3], [3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 6 true = [[1, 3], [3, 5], [0, 1, 9], [7, 8, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [3, 5], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 7 false = [[1, 3], [3, 5], [5, 6], [8, 9], [0, 1, 9], [0, 6, 8]] := rfl
  have hn0_7 : isNormCNF [[1, 3], [3, 5], [5, 6], [8, 9], [0, 1, 9], [0, 6, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 7 true = [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 8 false = [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] := rfl
  have hr1_8 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 8 true = [[1, 3], [3, 5], [0, 1, 9], [5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [3, 5], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 9 false = [[0, 1], [1, 3], [3, 5], [7, 8], [0, 6, 8], [5, 6, 7]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [1, 3], [3, 5], [7, 8], [0, 6, 8], [5, 6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 9 true = [[1, 3], [3, 5], [0, 6, 8], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 5], [0, 6, 8], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1524) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1522) (fg_km4 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1522) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1522)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1529) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1514) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1529) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1514)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1433)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km3 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1526)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km4 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1522) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1524) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1524) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1524) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1524) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1524)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1524) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1524)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1529) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1514) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1522) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1522)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km3 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1522) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1522) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1522)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km3 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1522) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1522) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1522)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km4 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1522)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km3 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1522) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1522) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1522)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1529) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1529) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1514) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1529) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1529) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1514) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1514)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1529) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1529) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1529) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1514) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1514)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1433)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_370)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_370)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1531 : FcLB (evalCNF [[3], [0, 9], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1368

theorem s_COVER_W5_1532 : FcLB (evalCNF [[4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1476

theorem s_COVER_W5_1533 : FcLB (evalCNF [[1], [4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1532

theorem s_COVER_W5_1534 : FcLB (evalCNF [[3], [0, 9], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1368

theorem s_COVER_W5_1535 : FcLB (evalCNF [[3], [0, 9], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1368

theorem s_COVER_W5_1536 : FcLB (evalCNF [[1], [4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1532

theorem s_COVER_W5_1537 : FcLB (evalCNF [[1], [4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1532

set_option maxHeartbeats 4000000 in
theorem s_COVER_W5_1538 : FcLB (evalCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]]) 13 :=
  have hn : isNormCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] = true := rfl
  have hr0_0 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 0 false = [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 0 true = [[1, 3], [3, 4, 5], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [3, 4, 5], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 1 false = [[3], [0, 9], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] := rfl
  have hn0_1 : isNormCNF [[3], [0, 9], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 1 true = [[3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] := rfl
  have hn1_1 : isNormCNF [[3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 3 false = [[1], [4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] := rfl
  have hn0_3 : isNormCNF [[1], [4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 3 true = [[0, 1, 9], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1, 9], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 4 false = [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 4 true = [[1, 3], [0, 1, 9], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [0, 1, 9], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 5 false = [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] := rfl
  have hn0_5 : isNormCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 5 true = [[1, 3], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 6 false = [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] := rfl
  have hn0_6 : isNormCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 6 true = [[1, 3], [0, 1, 9], [3, 4, 5], [7, 8, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [0, 1, 9], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 7 false = [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] := rfl
  have hn0_7 : isNormCNF [[1, 3], [5, 6], [8, 9], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 7 true = [[1, 3], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [0, 1, 9], [3, 4, 5], [0, 4, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 8 false = [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] := rfl
  have hr1_8 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 8 true = [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 9 false = [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [0, 1, 9], [3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]] 9 true = [[1, 3], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1490) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1490) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1534) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1279)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1490) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1490) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1533) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1490) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1490) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1530) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1490) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1430)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1442) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1490) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1442) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1442)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1490) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1490) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1511) (fg_km3 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1490) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1490) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1490) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1340) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1490)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1537) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1369) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1537) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1534) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1534) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1279) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1279)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1534) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1279)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1442) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1531) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1442) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1279)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1511) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1534) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1511) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1279)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1534) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1279)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1340) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1535) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1340) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1279)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1537) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1536) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1369) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1369)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1537) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1369)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1442) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1537) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1442) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1537) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1537) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1369) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1369)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1537) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1537) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1537) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1369) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1369)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1530) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km4 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1430)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1442) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1530) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1442) (fg_km4 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1511) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1530) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1511) (fg_km4 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1511)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1530) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1340) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1530) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1340) (fg_km4 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1340)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1442) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1511) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1430)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km4 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1430) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1340) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1430)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1442) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1442) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1511) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1442) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1442) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1442) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1340) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1442)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1511) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1352)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1340) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1511) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1340) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1340)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1352) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1340) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1352)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1539 : FcLB (evalCNF [[0, 1, 9], [1, 2, 3], [7, 8, 9], [0, 2, 4, 8]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1248

theorem s_COVER_W5_1540 : FcLB (evalCNF [[0, 1, 9], [1, 2, 3], [7, 8, 9], [0, 2, 4, 6, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1539

theorem s_COVER_W5_1541 : FcLB (evalCNF [[3, 4], [6, 7], [0, 1, 9], [1, 2, 3], [7, 8, 9], [0, 2, 4, 6, 8]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1430

theorem s_COVER_W5_1542 : FcLB (evalCNF [[0, 1, 9], [1, 2, 3], [7, 8, 9], [0, 2, 6, 8]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_59

theorem s_COVER_W5_1543 : FcLB (evalCNF [[7, 9], [0, 1, 9], [0, 2, 6], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_571

theorem s_COVER_W5_1544 : FcLB (evalCNF [[3, 5], [7, 9], [0, 2, 6], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_693

theorem s_COVER_W5_1545 : FcLB (evalCNF [[3, 5], [7, 9], [0, 2, 6], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_693

theorem s_COVER_W5_1546 : FcLB (evalCNF [[9], [3, 5], [5, 6], [0, 2, 6], [1, 2, 3]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_635

theorem s_COVER_W5_1547 : FcLB (evalCNF [[5], [1, 2], [7, 9], [0, 1, 9], [0, 2, 6]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_640

theorem s_COVER_W5_1548 : FcLB (evalCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]]) 11 :=
  have hn : isNormCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 0 false = [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr1_0 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 0 true = [[3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 1 false = [[0, 9], [2, 3], [3, 5], [7, 9], [0, 2, 6], [5, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 3], [3, 5], [7, 9], [0, 2, 6], [5, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 1 true = [[3, 5], [7, 9], [0, 2, 6], [5, 6, 7]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [7, 9], [0, 2, 6], [5, 6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 2 false = [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] := rfl
  have hn0_2 : isNormCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 2 true = [[3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 3 false = [[5], [1, 2], [7, 9], [0, 1, 9], [0, 2, 6]] := rfl
  have hn0_3 : isNormCNF [[5], [1, 2], [7, 9], [0, 1, 9], [0, 2, 6]] = true := rfl
  have hr1_3 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 3 true = [[7, 9], [0, 1, 9], [0, 2, 6], [5, 6, 7]] := rfl
  have hn1_3 : isNormCNF [[7, 9], [0, 1, 9], [0, 2, 6], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 5 false = [[3], [6, 7], [7, 9], [0, 1, 9], [0, 2, 6]] := rfl
  have hr1_5 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 5 true = [[7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3]] := rfl
  have hr0_6 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 6 false = [[0, 2], [3, 5], [5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] := rfl
  have hn0_6 : isNormCNF [[0, 2], [3, 5], [5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr1_6 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 6 true = [[3, 5], [7, 9], [0, 1, 9], [1, 2, 3]] := rfl
  have hn1_6 : isNormCNF [[3, 5], [7, 9], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr0_7 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 7 false = [[9], [3, 5], [5, 6], [0, 2, 6], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[9], [3, 5], [5, 6], [0, 2, 6], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 7 true = [[3, 5], [0, 1, 9], [0, 2, 6], [1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[3, 5], [0, 1, 9], [0, 2, 6], [1, 2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 9 false = [[7], [0, 1], [3, 5], [0, 2, 6], [1, 2, 3]] := rfl
  have hn0_9 : isNormCNF [[7], [0, 1], [3, 5], [0, 2, 6], [1, 2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] 9 true = [[3, 5], [0, 2, 6], [1, 2, 3], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[3, 5], [0, 2, 6], [1, 2, 3], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_277) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1545)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_572)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_684) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_277) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1544)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_572) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_572)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_277) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1545)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_572) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_572)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1218)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_572) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_572)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1547) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_572) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1543)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_577) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_577) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_626) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_577) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_577)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1546) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_565)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_573)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_636) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_565) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_565)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1549 : FcLB (evalCNF [[6, 7], [0, 1, 9], [7, 8, 9], [0, 2, 6, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1385

theorem s_COVER_W5_1550 : FcLB (evalCNF [[0, 1, 9], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1549

theorem s_COVER_W5_1551 : FcLB (evalCNF [[0, 9], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1367

theorem s_COVER_W5_1552 : FcLB (evalCNF [[2, 3], [3, 5], [5, 6], [0, 2, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1553 : FcLB (evalCNF [[2, 3], [2, 6], [3, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1554 : FcLB (evalCNF [[2, 3], [3, 5], [0, 2, 6]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1553

theorem s_COVER_W5_1555 : FcLB (evalCNF [[2, 3], [3, 5], [0, 2, 6], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1552 s_COVER_W5_1554

theorem s_COVER_W5_1556 : FcLB (evalCNF [[2, 3], [3, 5], [5, 6, 7], [0, 2, 6, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1555

theorem s_COVER_W5_1557 : FcLB (evalCNF [[0, 9], [7, 8, 9], [0, 2, 6, 8]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1512

theorem s_COVER_W5_1558 : FcLB (evalCNF [[0, 9], [2, 3], [7, 8, 9], [0, 2, 6, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1557

theorem s_COVER_W5_1559 : FcLB (evalCNF [[2, 3], [3, 5], [5, 6], [0, 2, 6, 8]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_123

theorem s_COVER_W5_1560 : FcLB (evalCNF [[0, 9], [8, 9], [0, 2, 6, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_119

theorem s_COVER_W5_1561 : FcLB (evalCNF [[0, 9], [2, 3], [8, 9], [0, 2, 6, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1560

theorem s_COVER_W5_1562 : FcLB (evalCNF [[2, 3], [3, 5], [5, 6]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1563 : FcLB (evalCNF [[8], [2, 3], [3, 5], [5, 6]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1562

theorem s_COVER_W5_1564 : FcLB (evalCNF [[2, 3], [3, 5], [5, 6], [8, 9]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1563

theorem s_COVER_W5_1565 : FcLB (evalCNF [[0, 9], [8, 9], [0, 2, 6, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_116

theorem s_COVER_W5_1566 : FcLB (evalCNF [[0, 9], [5, 6], [8, 9], [0, 2, 6, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1565

theorem s_COVER_W5_1567 : FcLB (evalCNF [[0], [2, 3], [3, 5], [5, 6]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1562

theorem s_COVER_W5_1568 : FcLB (evalCNF [[0, 9], [2, 3], [3, 5], [5, 6]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1567

theorem s_COVER_W5_1569 : FcLB (evalCNF [[0, 9], [5, 6], [8, 9], [0, 6, 8]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_106

theorem s_COVER_W5_1570 : FcLB (evalCNF [[3], [0, 9], [5, 6], [8, 9], [0, 6, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1569

theorem s_COVER_W5_1571 : FcLB (evalCNF [[0, 9], [2, 3], [8, 9], [0, 2, 8]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_56

theorem s_COVER_W5_1572 : FcLB (evalCNF [[5], [0, 9], [2, 3], [8, 9], [0, 2, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1571

theorem s_COVER_W5_1573 : FcLB (evalCNF [[0], [8], [2, 3], [3, 5], [5, 6]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1567

theorem s_COVER_W5_1574 : FcLB (evalCNF [[9], [2, 3], [3, 5], [5, 6], [2, 6, 8]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_99

theorem s_COVER_W5_1575 : FcLB (evalCNF [[9], [2, 3], [3, 5], [5, 6], [0, 2, 6]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1552

theorem s_COVER_W5_1576 : FcLB (evalCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]]) 9 :=
  have hn : isNormCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 0 false = [[9], [2, 3], [3, 5], [5, 6], [2, 6, 8]] := rfl
  have hn0_0 : isNormCNF [[9], [2, 3], [3, 5], [5, 6], [2, 6, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 0 true = [[2, 3], [3, 5], [5, 6], [8, 9]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [3, 5], [5, 6], [8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 2 false = [[3], [0, 9], [5, 6], [8, 9], [0, 6, 8]] := rfl
  have hr1_2 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 2 true = [[0, 9], [3, 5], [5, 6], [8, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [3, 5], [5, 6], [8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 3 false = [[2], [5], [0, 9], [8, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [5], [0, 9], [8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 3 true = [[0, 9], [5, 6], [8, 9], [0, 2, 6, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 9], [5, 6], [8, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 5 false = [[3], [6], [0, 9], [8, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [0, 9], [8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 5 true = [[0, 9], [2, 3], [8, 9], [0, 2, 6, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [2, 3], [8, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 6 false = [[5], [0, 9], [2, 3], [8, 9], [0, 2, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 9], [2, 3], [8, 9], [0, 2, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 6 true = [[0, 9], [2, 3], [3, 5], [8, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [2, 3], [3, 5], [8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 8 false = [[9], [2, 3], [3, 5], [5, 6], [0, 2, 6]] := rfl
  have hn0_8 : isNormCNF [[9], [2, 3], [3, 5], [5, 6], [0, 2, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 8 true = [[0, 9], [2, 3], [3, 5], [5, 6]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [2, 3], [3, 5], [5, 6]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 9 false = [[0], [8], [2, 3], [3, 5], [5, 6]] := rfl
  have hn0_9 : isNormCNF [[0], [8], [2, 3], [3, 5], [5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] 9 true = [[2, 3], [3, 5], [5, 6], [0, 2, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [3, 5], [5, 6], [0, 2, 6, 8]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 6, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1570) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1574) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1570) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1574) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1574) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1564) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1574) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1561) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1564) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1561)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1572) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1574) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1572) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1574) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1574) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1564) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1564)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1573) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1559) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1573) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1559)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1570) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1570) (fg_km3 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1570) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1566)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_COVER_W5_1570) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1570) (fg_km4 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1561) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1561)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1570) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1570) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1572) (fg_km3 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1570)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1570) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1570) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1575) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1570) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1570) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1573) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1559)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1561) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1561) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1566) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1561)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_6 rfl (le_of_ble rfl) s_COVER_W5_1572) (fg_km3 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1566) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1572) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1566)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1575) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1568) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1566) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1566)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1573) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1559) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1573) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1559)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1572) (fg_km3 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1561) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1561) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1561)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1575) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1568) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1561) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1561)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1573) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1559) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1561) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1561)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1572) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1572) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1575) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1572) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1572) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1573) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1559)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1573) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1559) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1573) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1559)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1577 : FcLB (evalCNF [[0, 9], [6, 7], [7, 8, 9], [0, 2, 6, 8]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1520

theorem s_COVER_W5_1578 : FcLB (evalCNF [[3], [0, 9], [6, 7], [7, 8, 9], [0, 2, 6, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1577

theorem s_COVER_W5_1579 : FcLB (evalCNF [[2, 3], [3, 5], [2, 6, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1553

theorem s_COVER_W5_1580 : FcLB (evalCNF [[2, 3], [3, 5], [2, 6, 8], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_99 s_COVER_W5_1579

theorem s_COVER_W5_1581 : FcLB (evalCNF [[9], [2, 3], [3, 5], [2, 6, 8], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1580

theorem s_COVER_W5_1582 : FcLB (evalCNF [[2, 3], [3, 5], [7, 8], [5, 6, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1583 : FcLB (evalCNF [[0], [2, 3], [3, 5], [7, 8], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1582

theorem s_COVER_W5_1584 : FcLB (evalCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]]) 11 :=
  have hn : isNormCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 0 false = [[9], [2, 3], [3, 5], [2, 6, 8], [5, 6, 7]] := rfl
  have hn0_0 : isNormCNF [[9], [2, 3], [3, 5], [2, 6, 8], [5, 6, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 0 true = [[2, 3], [3, 5], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [3, 5], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 2 false = [[3], [0, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn0_2 : isNormCNF [[3], [0, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 2 true = [[0, 9], [3, 5], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [3, 5], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 3 false = [[2], [5], [0, 9], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [5], [0, 9], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 3 true = [[0, 9], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 9], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 5 false = [[3], [0, 9], [6, 7], [7, 8, 9], [0, 2, 6, 8]] := rfl
  have hn0_5 : isNormCNF [[3], [0, 9], [6, 7], [7, 8, 9], [0, 2, 6, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 5 true = [[0, 9], [2, 3], [7, 8, 9], [0, 2, 6, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [2, 3], [7, 8, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 6 false = [[0, 9], [2, 3], [3, 5], [5, 7], [0, 2, 8], [7, 8, 9]] := rfl
  have hn0_6 : isNormCNF [[0, 9], [2, 3], [3, 5], [5, 7], [0, 2, 8], [7, 8, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 6 true = [[0, 9], [2, 3], [3, 5], [7, 8, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [2, 3], [3, 5], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 7 false = [[0, 9], [2, 3], [3, 5], [5, 6], [8, 9], [0, 2, 6, 8]] := rfl
  have hr1_7 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 7 true = [[0, 9], [2, 3], [3, 5], [0, 2, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 3], [3, 5], [0, 2, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 8 false = [[0, 9], [2, 3], [3, 5], [7, 9], [0, 2, 6], [5, 6, 7]] := rfl
  have hn0_8 : isNormCNF [[0, 9], [2, 3], [3, 5], [7, 9], [0, 2, 6], [5, 6, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 8 true = [[0, 9], [2, 3], [3, 5], [5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 9 false = [[0], [2, 3], [3, 5], [7, 8], [5, 6, 7]] := rfl
  have hn0_9 : isNormCNF [[0], [2, 3], [3, 5], [7, 8], [5, 6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 9 true = [[2, 3], [3, 5], [5, 6, 7], [0, 2, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [3, 5], [5, 6, 7], [0, 2, 6, 8]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1581) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km4 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1581) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1551) (fg_km4 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1551) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1551)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1578) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1558) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1578) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1558)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1581) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1581) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1576)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1581) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1581) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_649) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1581) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1556) (fg_km6 hn hn1_0 hr1_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1583 rfl (le_of_ble rfl) s_COVER_W5_1556) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1556)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km3 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1551)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1578) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1558) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1578) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1558)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km4 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1576)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_649) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1527)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1556) (fg_km3 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1527) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1556)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1578) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1558) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1578) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1558)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_6 rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km3 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1551) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1551)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km4 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1551)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_649) (fg_km3 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1551) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1551) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1551)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1551) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1556) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1551) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1556)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1578) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1558)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1578) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1578) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1578) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1558) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1578) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1578) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1558) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1558)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1576)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_649) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km3 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1556)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_649) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1576)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km3 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1576) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1556)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_649) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1556) (fg_km3 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_649) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1556)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1585 : FcLB (evalCNF [[6, 7], [7, 8], [2, 6, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1274

theorem s_COVER_W5_1586 : FcLB (evalCNF [[7, 8], [2, 6, 8], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1585

theorem s_COVER_W5_1587 : FcLB (evalCNF [[2, 6, 8], [5, 6, 7], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1586

theorem s_COVER_W5_1588 : FcLB (evalCNF [[1, 9], [2, 6, 8], [5, 6, 7], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1587

theorem s_COVER_W5_1589 : FcLB (evalCNF [[1, 9], [1, 2, 3], [2, 6, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1191

theorem s_COVER_W5_1590 : FcLB (evalCNF [[3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_688

theorem s_COVER_W5_1591 : FcLB (evalCNF [[1, 9], [1, 2, 3], [2, 6, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1191

theorem s_COVER_W5_1592 : FcLB (evalCNF [[6, 7], [7, 8], [2, 6, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1311

theorem s_COVER_W5_1593 : FcLB (evalCNF [[6, 7], [2, 6, 8], [7, 8, 9]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1592

theorem s_COVER_W5_1594 : FcLB (evalCNF [[2, 6, 8], [5, 6, 7], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1593

theorem s_COVER_W5_1595 : FcLB (evalCNF [[3, 5], [2, 6, 8], [5, 6, 7], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1594

theorem s_COVER_W5_1596 : FcLB (evalCNF [[2, 6], [3, 5], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1597 : FcLB (evalCNF [[2, 6], [3, 5], [1, 2, 3], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_682 s_COVER_W5_1596

theorem s_COVER_W5_1598 : FcLB (evalCNF [[2, 6]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_166

theorem s_COVER_W5_1599 : FcLB (evalCNF [[7], [2, 6]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1598

theorem s_COVER_W5_1600 : FcLB (evalCNF [[2, 6], [7, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1599

theorem s_COVER_W5_1601 : FcLB (evalCNF [[5], [2, 6], [7, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1600

theorem s_COVER_W5_1602 : FcLB (evalCNF [[7], [3, 5]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1168

theorem s_COVER_W5_1603 : FcLB (evalCNF [[3, 5], [7, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1602

theorem s_COVER_W5_1604 : FcLB (evalCNF [[6], [3, 5], [7, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1603

theorem s_COVER_W5_1605 : FcLB (evalCNF [[6], [7, 9]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_585

theorem s_COVER_W5_1606 : FcLB (evalCNF [[5], [6], [7, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1605

theorem s_COVER_W5_1607 : FcLB (evalCNF [[2, 6], [3, 5], [7, 9], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_689 s_COVER_W5_595 s_COVER_W5_1601 s_COVER_W5_1604 s_COVER_W5_1606

theorem s_COVER_W5_1608 : FcLB (evalCNF [[9], [2, 3], [2, 6], [3, 5], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_687

theorem s_COVER_W5_1609 : FcLB (evalCNF [[3], [1, 9]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_665

theorem s_COVER_W5_1610 : FcLB (evalCNF [[1, 9], [3, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1609

theorem s_COVER_W5_1611 : FcLB (evalCNF [[2], [1, 9], [3, 5]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1610

theorem s_COVER_W5_1612 : FcLB (evalCNF [[3], [2, 6]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1598

theorem s_COVER_W5_1613 : FcLB (evalCNF [[2, 6], [3, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1612

theorem s_COVER_W5_1614 : FcLB (evalCNF [[1], [2, 6], [3, 5]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1613

theorem s_COVER_W5_1615 : FcLB (evalCNF [[1], [3, 5]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1168

theorem s_COVER_W5_1616 : FcLB (evalCNF [[1], [2], [3, 5]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1615

theorem s_COVER_W5_1617 : FcLB (evalCNF [[1, 9], [2, 6], [3, 5], [1, 2, 3]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_1160 s_COVER_W5_567 s_COVER_W5_1611 s_COVER_W5_1614 s_COVER_W5_1616

theorem s_COVER_W5_1618 : FcLB (evalCNF [[9], [2, 6], [3, 5], [5, 6], [1, 2, 3]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_651

theorem s_COVER_W5_1619 : FcLB (evalCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]]) 9 :=
  have hn : isNormCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 1 false = [[9], [2, 3], [2, 6], [3, 5], [5, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 3], [2, 6], [3, 5], [5, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 1 true = [[2, 6], [3, 5], [7, 9], [5, 6, 7]] := rfl
  have hn1_1 : isNormCNF [[2, 6], [3, 5], [7, 9], [5, 6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 2 false = [[6], [1, 3], [1, 9], [3, 5], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[6], [1, 3], [1, 9], [3, 5], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 2 true = [[1, 9], [3, 5], [7, 9], [5, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 5], [7, 9], [5, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 3 false = [[5], [1, 2], [1, 9], [2, 6], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[5], [1, 2], [1, 9], [2, 6], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 3 true = [[1, 9], [2, 6], [7, 9], [5, 6, 7]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [2, 6], [7, 9], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 5 false = [[3], [1, 9], [2, 6], [6, 7], [7, 9]] := rfl
  have hr1_5 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 5 true = [[1, 9], [2, 6], [7, 9], [1, 2, 3]] := rfl
  have hr0_6 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 6 false = [[2], [1, 9], [3, 5], [5, 7], [7, 9]] := rfl
  have hn0_6 : isNormCNF [[2], [1, 9], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 6 true = [[1, 9], [3, 5], [7, 9], [1, 2, 3]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [3, 5], [7, 9], [1, 2, 3]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 7 false = [[9], [2, 6], [3, 5], [5, 6], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[9], [2, 6], [3, 5], [5, 6], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 7 true = [[1, 9], [2, 6], [3, 5], [1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [2, 6], [3, 5], [1, 2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 9 false = [[1], [7], [2, 6], [3, 5]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [2, 6], [3, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] 9 true = [[2, 6], [3, 5], [1, 2, 3], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[2, 6], [3, 5], [1, 2, 3], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_669) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_669)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_655)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_650) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_650)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1608) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1608) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1607) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1608) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1597) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1607) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1597)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_669) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_669)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_650) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_650)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_669) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_669)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_669) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_669)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_594) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1597) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_669) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1597)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_650) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_650)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_676) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1597) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_655) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1597)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_650) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_650)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_650) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_650)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_673) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_650) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_650)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_654) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1597) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_654) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1597)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1618) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1597) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1617) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1597)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1620 : FcLB (evalCNF [[1, 9], [3, 5]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1615

theorem s_COVER_W5_1621 : FcLB (evalCNF [[2], [1, 9], [3, 5]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1620

theorem s_COVER_W5_1622 : FcLB (evalCNF [[1], [2, 6]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1598

theorem s_COVER_W5_1623 : FcLB (evalCNF [[1, 9], [2, 6]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1622

theorem s_COVER_W5_1624 : FcLB (evalCNF [[3], [1, 9], [2, 6]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1623

theorem s_COVER_W5_1625 : FcLB (evalCNF [[2], [3], [1, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1609

theorem s_COVER_W5_1626 : FcLB (evalCNF [[1, 9], [2, 6], [3, 5], [1, 2, 3]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_657 s_COVER_W5_656 s_COVER_W5_1621 s_COVER_W5_1624 s_COVER_W5_1625

theorem s_COVER_W5_1627 : FcLB (evalCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1626

theorem s_COVER_W5_1628 : FcLB (evalCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1626

theorem s_COVER_W5_1629 : FcLB (evalCNF [[2, 3], [3, 5], [5, 6, 7]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1562

theorem s_COVER_W5_1630 : FcLB (evalCNF [[2, 3], [3, 5], [2, 6, 8], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_687 s_COVER_W5_1629

theorem s_COVER_W5_1631 : FcLB (evalCNF [[9], [2, 3], [3, 5], [2, 6, 8], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1630

theorem s_COVER_W5_1632 : FcLB (evalCNF [[9], [2, 3], [3, 5], [2, 6, 8], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1630

theorem s_COVER_W5_1633 : FcLB (evalCNF [[6, 7], [2, 6, 8], [7, 8, 9]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1395

theorem s_COVER_W5_1634 : FcLB (evalCNF [[1, 9], [6, 7], [2, 6, 8], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1633

theorem s_COVER_W5_1635 : FcLB (evalCNF [[3], [1, 9], [6, 7], [2, 6, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1634

theorem s_COVER_W5_1636 : FcLB (evalCNF [[1, 2], [1, 9], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1637 : FcLB (evalCNF [[1, 2], [1, 9], [7, 8, 9]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1636

theorem s_COVER_W5_1638 : FcLB (evalCNF [[1, 2], [1, 9], [2, 6, 8], [7, 8, 9]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1190 s_COVER_W5_1637

theorem s_COVER_W5_1639 : FcLB (evalCNF [[5], [1, 2], [1, 9], [2, 6, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1638

theorem s_COVER_W5_1640 : FcLB (evalCNF [[7, 8], [2, 6, 8], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1292

theorem s_COVER_W5_1641 : FcLB (evalCNF [[3, 5], [7, 8], [2, 6, 8], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1640

theorem s_COVER_W5_1642 : FcLB (evalCNF [[1], [3, 5], [7, 8], [2, 6, 8], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1641

theorem s_COVER_W5_1643 : FcLB (evalCNF [[1, 9], [3, 5], [5, 6], [8, 9], [1, 2, 3], [2, 6, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1494

theorem s_COVER_W5_1644 : FcLB (evalCNF [[1, 9], [2, 8], [7, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1645 : FcLB (evalCNF [[1, 9], [2, 8], [1, 2, 3], [7, 8, 9]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1185 s_COVER_W5_1644

theorem s_COVER_W5_1646 : FcLB (evalCNF [[2, 8]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_89

theorem s_COVER_W5_1647 : FcLB (evalCNF [[7], [2, 8]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1646

theorem s_COVER_W5_1648 : FcLB (evalCNF [[2, 8], [5, 7]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1647

theorem s_COVER_W5_1649 : FcLB (evalCNF [[9], [2, 8], [5, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1648

theorem s_COVER_W5_1650 : FcLB (evalCNF [[7], [1, 9]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_665

theorem s_COVER_W5_1651 : FcLB (evalCNF [[1, 9], [5, 7]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1650

theorem s_COVER_W5_1652 : FcLB (evalCNF [[8], [1, 9], [5, 7]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1651

theorem s_COVER_W5_1653 : FcLB (evalCNF [[8], [5, 7]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1107

theorem s_COVER_W5_1654 : FcLB (evalCNF [[8], [9], [5, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1653

theorem s_COVER_W5_1655 : FcLB (evalCNF [[1, 9], [2, 8], [5, 7], [7, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_1192 s_COVER_W5_1117 s_COVER_W5_1649 s_COVER_W5_1652 s_COVER_W5_1654

theorem s_COVER_W5_1656 : FcLB (evalCNF [[5], [1, 2], [1, 9], [2, 8], [7, 8, 9]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1190

theorem s_COVER_W5_1657 : FcLB (evalCNF [[1], [2, 8]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1646

theorem s_COVER_W5_1658 : FcLB (evalCNF [[1, 9], [2, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1657

theorem s_COVER_W5_1659 : FcLB (evalCNF [[3], [1, 9], [2, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1658

theorem s_COVER_W5_1660 : FcLB (evalCNF [[1, 9], [2, 8], [3, 5], [1, 2, 3]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_657 s_COVER_W5_1090 s_COVER_W5_1621 s_COVER_W5_1659 s_COVER_W5_1625

theorem s_COVER_W5_1661 : FcLB (evalCNF [[5], [1, 9], [2, 8], [8, 9], [1, 2, 3]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1154

theorem s_COVER_W5_1662 : FcLB (evalCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]]) 9 :=
  have hn : isNormCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 1 false = [[9], [2, 3], [2, 8], [3, 5], [5, 7]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 3], [2, 8], [3, 5], [5, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 1 true = [[2, 8], [3, 5], [5, 7], [7, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 8], [3, 5], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 2 false = [[8], [1, 3], [1, 9], [3, 5], [5, 7]] := rfl
  have hn0_2 : isNormCNF [[8], [1, 3], [1, 9], [3, 5], [5, 7]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 2 true = [[1, 9], [3, 5], [5, 7], [7, 8, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 5], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 3 false = [[5], [1, 2], [1, 9], [2, 8], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[5], [1, 2], [1, 9], [2, 8], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 3 true = [[1, 9], [2, 8], [5, 7], [7, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [2, 8], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 5 false = [[3], [7], [1, 9], [2, 8]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [1, 9], [2, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 5 true = [[1, 9], [2, 8], [1, 2, 3], [7, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [2, 8], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 7 false = [[5], [1, 9], [2, 8], [8, 9], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [1, 9], [2, 8], [8, 9], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 7 true = [[1, 9], [2, 8], [3, 5], [1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [2, 8], [3, 5], [1, 2, 3]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 8 false = [[2], [1, 9], [3, 5], [5, 7], [7, 9]] := rfl
  have hn0_8 : isNormCNF [[2], [1, 9], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 8 true = [[1, 9], [3, 5], [5, 7], [1, 2, 3]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [3, 5], [5, 7], [1, 2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 9 false = [[1], [2, 8], [3, 5], [5, 7], [7, 8]] := rfl
  have hr1_9 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 9 true = [[2, 8], [3, 5], [5, 7], [1, 2, 3]] := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1645) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1645)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1645) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1645)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1656) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1645) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1655) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1645)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1656) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1656) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1655) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1655)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1661) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1660) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1645) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1645)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1645) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1645)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_671) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1663 : FcLB (evalCNF [[3], [1, 9], [6, 7], [2, 6, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1634

theorem s_COVER_W5_1664 : FcLB (evalCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]]) 11 :=
  have hn : isNormCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 1 false = [[9], [2, 3], [3, 5], [2, 6, 8], [5, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 3], [3, 5], [2, 6, 8], [5, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 1 true = [[3, 5], [2, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [2, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 2 false = [[1, 3], [1, 9], [3, 5], [6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn0_2 : isNormCNF [[1, 3], [1, 9], [3, 5], [6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 2 true = [[1, 9], [3, 5], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 5], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 3 false = [[5], [1, 2], [1, 9], [2, 6, 8], [7, 8, 9]] := rfl
  have hr1_3 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 3 true = [[1, 9], [2, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hr0_5 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 5 false = [[3], [1, 9], [6, 7], [2, 6, 8], [7, 8, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [1, 9], [6, 7], [2, 6, 8], [7, 8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 5 true = [[1, 9], [1, 2, 3], [2, 6, 8], [7, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [1, 2, 3], [2, 6, 8], [7, 8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 6 false = [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] := rfl
  have hn0_6 : isNormCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 6 true = [[1, 9], [3, 5], [1, 2, 3], [7, 8, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [3, 5], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 7 false = [[1, 9], [3, 5], [5, 6], [8, 9], [1, 2, 3], [2, 6, 8]] := rfl
  have hn0_7 : isNormCNF [[1, 9], [3, 5], [5, 6], [8, 9], [1, 2, 3], [2, 6, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 7 true = [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 8 false = [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] := rfl
  have hn0_8 : isNormCNF [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 8 true = [[1, 9], [3, 5], [1, 2, 3], [5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [3, 5], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 9 false = [[1], [3, 5], [7, 8], [2, 6, 8], [5, 6, 7]] := rfl
  have hn0_9 : isNormCNF [[1], [3, 5], [7, 8], [2, 6, 8], [5, 6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] 9 true = [[3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1632) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1631) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1595) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1595)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1639) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1588) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1639) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1632) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1632) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1595) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1632) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1632) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1595) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1632) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1632) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1595) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1595)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1619) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1632) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1619) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1632) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1632) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1595) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1595)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1639) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1588) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1639) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1588)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1663) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1591) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1663) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1662) (fg_km3 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1643) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1628)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1619) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1619) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1619)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1590) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1590)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1639) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1639) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1588) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1639) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1639) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1588) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1639) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1639) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1588) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1639) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1639) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1588) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1639) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1639) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1588) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1588)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1663) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1663) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1591) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1663) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1663) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1591) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1591)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1619) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1663) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1619) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1663) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1635) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1591) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1589)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1662) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1662) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1643) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1627)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1619) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1662) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1619) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1619)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1590) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1590)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1619) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1643) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1619) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1628)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1590) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1590)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1619) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1619) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1590)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1665 : FcLB (evalCNF [[3], [2, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1646

theorem s_COVER_W5_1666 : FcLB (evalCNF [[2, 8], [3, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1665

theorem s_COVER_W5_1667 : FcLB (evalCNF [[1], [2, 8], [3, 5]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1666

theorem s_COVER_W5_1668 : FcLB (evalCNF [[1, 9], [2, 8], [3, 5], [1, 2, 3]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_1160 s_COVER_W5_1159 s_COVER_W5_1611 s_COVER_W5_1667 s_COVER_W5_1616

theorem s_COVER_W5_1669 : FcLB (evalCNF [[2, 3], [2, 8], [3, 5], [5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1670 : FcLB (evalCNF [[9], [2, 3], [2, 8], [3, 5], [5, 7]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1669

theorem s_COVER_W5_1671 : FcLB (evalCNF [[2, 8], [5, 7], [7, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1672 : FcLB (evalCNF [[2, 8], [5, 7]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1653

theorem s_COVER_W5_1673 : FcLB (evalCNF [[9], [2, 8], [5, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1672

theorem s_COVER_W5_1674 : FcLB (evalCNF [[8], [1, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_665

theorem s_COVER_W5_1675 : FcLB (evalCNF [[1, 9], [2, 8]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1674

theorem s_COVER_W5_1676 : FcLB (evalCNF [[7], [1, 9], [2, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1675

theorem s_COVER_W5_1677 : FcLB (evalCNF [[7], [9], [2, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1647

theorem s_COVER_W5_1678 : FcLB (evalCNF [[1, 9], [2, 8], [5, 7], [7, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_1671 s_COVER_W5_1644 s_COVER_W5_1673 s_COVER_W5_1676 s_COVER_W5_1677

theorem s_COVER_W5_1679 : FcLB (evalCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]]) 9 :=
  have hn : isNormCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 1 false = [[9], [2, 3], [2, 8], [3, 5], [5, 7]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 3], [2, 8], [3, 5], [5, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 1 true = [[2, 8], [3, 5], [5, 7], [7, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 8], [3, 5], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 2 false = [[8], [1, 3], [1, 9], [3, 5], [5, 7]] := rfl
  have hr1_2 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 2 true = [[1, 9], [3, 5], [5, 7], [7, 8, 9]] := rfl
  have hr0_3 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 3 false = [[5], [1, 2], [1, 9], [2, 8], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[5], [1, 2], [1, 9], [2, 8], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 3 true = [[1, 9], [2, 8], [5, 7], [7, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [2, 8], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 5 false = [[3], [7], [1, 9], [2, 8]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [1, 9], [2, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 5 true = [[1, 9], [2, 8], [1, 2, 3], [7, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [2, 8], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 7 false = [[5], [1, 9], [2, 8], [8, 9], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [1, 9], [2, 8], [8, 9], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 7 true = [[1, 9], [2, 8], [3, 5], [1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [2, 8], [3, 5], [1, 2, 3]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 8 false = [[2], [1, 9], [3, 5], [5, 7], [7, 9]] := rfl
  have hn0_8 : isNormCNF [[2], [1, 9], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 8 true = [[1, 9], [3, 5], [5, 7], [1, 2, 3]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [3, 5], [5, 7], [1, 2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 9 false = [[1], [2, 8], [3, 5], [5, 7], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[1], [2, 8], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 9 true = [[2, 8], [3, 5], [5, 7], [1, 2, 3]] := rfl
  have hn1_9 : isNormCNF [[2, 8], [3, 5], [5, 7], [1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1670) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1670) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1670) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1091) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1091)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1670) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1670) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1656) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1091) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1678) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1091)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1661) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1668) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1661) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1668)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1661) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1668) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1091) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1091)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1091) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1091)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1091) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1091)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1680 : FcLB (evalCNF [[0, 1, 9], [0, 2, 8], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_57

theorem s_COVER_W5_1681 : FcLB (evalCNF [[5, 7], [0, 1, 9], [0, 2, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1680

theorem s_COVER_W5_1682 : FcLB (evalCNF [[0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_58

theorem s_COVER_W5_1683 : FcLB (evalCNF [[0, 1, 9], [0, 2, 8], [1, 2, 3]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_849

theorem s_COVER_W5_1684 : FcLB (evalCNF [[3, 5], [0, 1, 9], [0, 2, 8], [1, 2, 3]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1683

theorem s_COVER_W5_1685 : FcLB (evalCNF [[8, 9], [0, 1, 9], [0, 2, 8], [1, 2, 3]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_156 s_COVER_W5_96

theorem s_COVER_W5_1686 : FcLB (evalCNF [[5], [8, 9], [0, 1, 9], [0, 2, 8], [1, 2, 3]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1685

theorem s_COVER_W5_1687 : FcLB (evalCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]]) 11 :=
  have hn : isNormCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 0 false = [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] := rfl
  have hr1_0 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 0 true = [[3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 1 false = [[0, 9], [2, 3], [3, 5], [5, 7], [0, 2, 8], [7, 8, 9]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 3], [3, 5], [5, 7], [0, 2, 8], [7, 8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 1 true = [[3, 5], [5, 7], [0, 2, 8], [7, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [5, 7], [0, 2, 8], [7, 8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 2 false = [[0, 8], [1, 3], [3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [1, 3], [3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr1_2 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 2 true = [[3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] := rfl
  have hn1_2 : isNormCNF [[3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 3 false = [[5], [1, 2], [0, 1, 9], [0, 2, 8], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[5], [1, 2], [0, 1, 9], [0, 2, 8], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 3 true = [[5, 7], [0, 1, 9], [0, 2, 8], [7, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[5, 7], [0, 1, 9], [0, 2, 8], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 5 false = [[3], [7], [0, 1, 9], [0, 2, 8]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [0, 1, 9], [0, 2, 8]] = true := rfl
  have hr1_5 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 5 true = [[0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 7 false = [[5], [8, 9], [0, 1, 9], [0, 2, 8], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [8, 9], [0, 1, 9], [0, 2, 8], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 7 true = [[3, 5], [0, 1, 9], [0, 2, 8], [1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[3, 5], [0, 1, 9], [0, 2, 8], [1, 2, 3]] = true := rfl
  have hr0_8 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 8 false = [[0, 2], [3, 5], [5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] := rfl
  have hn0_8 : isNormCNF [[0, 2], [3, 5], [5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr1_8 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 8 true = [[3, 5], [5, 7], [0, 1, 9], [1, 2, 3]] := rfl
  have hn1_8 : isNormCNF [[3, 5], [5, 7], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 9 false = [[0, 1], [3, 5], [5, 7], [7, 8], [0, 2, 8], [1, 2, 3]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [3, 5], [5, 7], [7, 8], [0, 2, 8], [1, 2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 9 true = [[3, 5], [5, 7], [0, 2, 8], [1, 2, 3]] := rfl
  have hn1_9 : isNormCNF [[3, 5], [5, 7], [0, 2, 8], [1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km3 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1682)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1686) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1679) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1679)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1681) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1682) (fg_km4 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1682) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1682)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1686) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1684) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1686) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1684)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km3 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1214)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1681) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1682) (fg_km4 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1682) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1682)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1686) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1684) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1686) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1684)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1218)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1682) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1681) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1682)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1686) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1684) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1686) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1681) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1681) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1681)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1686) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1684) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1682) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1682)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km3 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1682) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1682) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1682)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km3 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1682) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1682) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1682)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1686) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1686) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1684) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1686) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1686) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1684) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1684)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1218)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1688 : FcLB (evalCNF [[0, 1], [0, 2, 8], [1, 2, 3]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_630

theorem s_COVER_W5_1689 : FcLB (evalCNF [[0, 1], [3, 5], [0, 2, 8], [1, 2, 3]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1688

theorem s_COVER_W5_1690 : FcLB (evalCNF [[0, 1], [3, 5], [1, 2, 3], [0, 2, 6, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1689

theorem s_COVER_W5_1691 : FcLB (evalCNF [[0, 1], [1, 3], [3, 5], [7, 8], [0, 6, 8], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1075

theorem s_COVER_W5_1692 : FcLB (evalCNF [[3, 5], [7, 8], [5, 6, 7], [0, 2, 6, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1641

theorem s_COVER_W5_1693 : FcLB (evalCNF [[0, 1], [1, 2, 3], [0, 2, 6, 8]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_631

theorem s_COVER_W5_1694 : FcLB (evalCNF [[0, 1], [7, 8], [1, 2, 3], [0, 2, 6, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1693

theorem s_COVER_W5_1695 : FcLB (evalCNF [[7, 8], [5, 6, 7], [0, 2, 6, 8]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1640

theorem s_COVER_W5_1696 : FcLB (evalCNF [[0, 1], [7, 8], [5, 6, 7], [0, 2, 6, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1695

theorem s_COVER_W5_1697 : FcLB (evalCNF [[0, 1], [3, 5], [5, 7], [7, 8], [0, 2, 8], [1, 2, 3]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1010

theorem s_COVER_W5_1698 : FcLB (evalCNF [[0, 1], [3, 5], [5, 7], [1, 2, 3]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1699 : FcLB (evalCNF [[0, 1], [3, 5], [1, 2, 3], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1698

theorem s_COVER_W5_1700 : FcLB (evalCNF [[0, 1], [1, 2], [0, 2, 6, 8]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_574

theorem s_COVER_W5_1701 : FcLB (evalCNF [[0, 1], [1, 2], [7, 8], [0, 2, 6, 8]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1700

theorem s_COVER_W5_1702 : FcLB (evalCNF [[5], [0, 1], [1, 2], [7, 8], [0, 2, 6, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1701

theorem s_COVER_W5_1703 : FcLB (evalCNF [[6, 7], [7, 8], [0, 2, 6, 8]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1592

theorem s_COVER_W5_1704 : FcLB (evalCNF [[0, 1], [6, 7], [7, 8], [0, 2, 6, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1703

theorem s_COVER_W5_1705 : FcLB (evalCNF [[3], [0, 1], [6, 7], [7, 8], [0, 2, 6, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1704

theorem s_COVER_W5_1706 : FcLB (evalCNF [[3, 5], [7, 8], [1, 2, 3], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1582

theorem s_COVER_W5_1707 : FcLB (evalCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]]) 11 :=
  have hn : isNormCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 0 false = [[1], [3, 5], [7, 8], [2, 6, 8], [5, 6, 7]] := rfl
  have hn0_0 : isNormCNF [[1], [3, 5], [7, 8], [2, 6, 8], [5, 6, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 0 true = [[3, 5], [7, 8], [1, 2, 3], [5, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[3, 5], [7, 8], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 1 false = [[0], [2, 3], [3, 5], [7, 8], [5, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 3], [3, 5], [7, 8], [5, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 1 true = [[3, 5], [7, 8], [5, 6, 7], [0, 2, 6, 8]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [7, 8], [5, 6, 7], [0, 2, 6, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 2 false = [[0, 1], [1, 3], [3, 5], [7, 8], [0, 6, 8], [5, 6, 7]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [1, 3], [3, 5], [7, 8], [0, 6, 8], [5, 6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 2 true = [[0, 1], [3, 5], [7, 8], [5, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [3, 5], [7, 8], [5, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 3 false = [[5], [0, 1], [1, 2], [7, 8], [0, 2, 6, 8]] := rfl
  have hn0_3 : isNormCNF [[5], [0, 1], [1, 2], [7, 8], [0, 2, 6, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 3 true = [[0, 1], [7, 8], [5, 6, 7], [0, 2, 6, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [7, 8], [5, 6, 7], [0, 2, 6, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 5 false = [[3], [0, 1], [6, 7], [7, 8], [0, 2, 6, 8]] := rfl
  have hn0_5 : isNormCNF [[3], [0, 1], [6, 7], [7, 8], [0, 2, 6, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 5 true = [[0, 1], [7, 8], [1, 2, 3], [0, 2, 6, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [7, 8], [1, 2, 3], [0, 2, 6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 6 false = [[0, 1], [3, 5], [5, 7], [7, 8], [0, 2, 8], [1, 2, 3]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [3, 5], [5, 7], [7, 8], [0, 2, 8], [1, 2, 3]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 6 true = [[0, 1], [3, 5], [7, 8], [1, 2, 3]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 7 false = [[8], [0, 1], [3, 5], [5, 6], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[8], [0, 1], [3, 5], [5, 6], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 7 true = [[0, 1], [3, 5], [1, 2, 3], [0, 2, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [3, 5], [1, 2, 3], [0, 2, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 8 false = [[7], [0, 1], [3, 5], [0, 2, 6], [1, 2, 3]] := rfl
  have hr1_8 : restrictCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] 8 true = [[0, 1], [3, 5], [1, 2, 3], [5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [3, 5], [1, 2, 3], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1692) (fg_km6 hn hn1_0 hr1_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1583 rfl (le_of_ble rfl) s_COVER_W5_1692) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1692)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1691) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1691) (fg_km4 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1691)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1702) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1705) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1694)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1697) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1697) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1697)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km5 hn hn0_7 hr1_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1706 rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1690)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1642) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km6 hn hn1_0 hr1_0 hr1_8 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1699 rfl (le_of_ble rfl) s_COVER_W5_685)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1691) (fg_km4 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1691) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1692) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1692)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1702) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1696) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1692) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1692)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1705) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1694) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1692) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1692)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1697) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1697) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1692) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1692)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1583 rfl (le_of_ble rfl) s_COVER_W5_1692) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1690) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1692) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1692)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km6 hn hn0_1 hr0_1 hr1_8 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1699 rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1692)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1691) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1691) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1702) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1691) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1691) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1705) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1694)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1697) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1691) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1697) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1697)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1691) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1691) (fg_km3 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1691) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1690)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1691) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1691)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1702) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1702) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1696) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1696)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1697) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1702) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1697) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1702) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1690) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1696) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1690)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1702) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1696)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1697) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1705) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1697) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1705) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1690) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1694) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1690)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1705) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1694)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1697) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1697) (fg_km3 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1697) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1690)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1697) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1697)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km6 hn hn0_7 hr0_7 hr1_8 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1699 rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_685) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1690)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1708 : FcLB (evalCNF [[0, 6, 8], [5, 6, 7], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1396

theorem s_COVER_W5_1709 : FcLB (evalCNF [[3, 5], [0, 6, 8], [5, 6, 7], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1708

theorem s_COVER_W5_1710 : FcLB (evalCNF [[0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1528

theorem s_COVER_W5_1711 : FcLB (evalCNF [[0, 1, 9], [0, 6, 8], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1366

theorem s_COVER_W5_1712 : FcLB (evalCNF [[1, 3], [0, 1, 9], [0, 6, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1711

theorem s_COVER_W5_1713 : FcLB (evalCNF [[3], [0, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1521

theorem s_COVER_W5_1714 : FcLB (evalCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]]) 11 :=
  have hn : isNormCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 0 false = [[1, 3], [1, 9], [3, 5], [6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 3], [1, 9], [3, 5], [6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 0 true = [[1, 3], [3, 5], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [3, 5], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 1 false = [[3], [0, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn0_1 : isNormCNF [[3], [0, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 1 true = [[3, 5], [0, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [0, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 3 false = [[1], [5], [0, 6, 8], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [5], [0, 6, 8], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 3 true = [[0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 5 false = [[3], [6, 7], [0, 1, 9], [0, 6, 8], [7, 8, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [6, 7], [0, 1, 9], [0, 6, 8], [7, 8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 5 true = [[1, 3], [0, 1, 9], [0, 6, 8], [7, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [0, 1, 9], [0, 6, 8], [7, 8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 6 false = [[0, 8], [1, 3], [3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [1, 3], [3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 6 true = [[1, 3], [3, 5], [0, 1, 9], [7, 8, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [3, 5], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 7 false = [[1, 3], [3, 5], [5, 6], [8, 9], [0, 1, 9], [0, 6, 8]] := rfl
  have hn0_7 : isNormCNF [[1, 3], [3, 5], [5, 6], [8, 9], [0, 1, 9], [0, 6, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 7 true = [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 8 false = [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] := rfl
  have hr1_8 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 8 true = [[1, 3], [3, 5], [0, 1, 9], [5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [3, 5], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 9 false = [[0, 1], [1, 3], [3, 5], [7, 8], [0, 6, 8], [5, 6, 7]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [1, 3], [3, 5], [7, 8], [0, 6, 8], [5, 6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] 9 true = [[1, 3], [3, 5], [0, 6, 8], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 5], [0, 6, 8], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1713) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1709) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1713) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1710) (fg_km4 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1710) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1710)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1712) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1712)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1526)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_87)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1526) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1526)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1713) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1710) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1709) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1710)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1712) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1712)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1713) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1713) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1709) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1713) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1713) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1709) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1709)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1713) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1713) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1713) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1709) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1709)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1712) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1710) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1710)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km3 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1710) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1710) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1710)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km3 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1710) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1710) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1710)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km4 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1710)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km3 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1710) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1710) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1710)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1712) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1712)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1712) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1712)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1712)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1712) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1712)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_87)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1433)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_87) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_87)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_606) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_606)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1715 : FcLB (evalCNF [[3], [6, 7], [0, 1, 9], [7, 8, 9], [0, 2, 6, 8]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1549

theorem s_COVER_W5_1716 : FcLB (evalCNF [[1, 2], [0, 1, 9], [7, 8, 9], [0, 2, 6, 8]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_841

theorem s_COVER_W5_1717 : FcLB (evalCNF [[5], [1, 2], [0, 1, 9], [7, 8, 9], [0, 2, 6, 8]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1716

theorem s_COVER_W5_1718 : FcLB (evalCNF [[3], [6, 7], [0, 1, 9], [7, 8, 9], [0, 2, 6, 8]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1549

theorem s_COVER_W5_1719 : FcLB (evalCNF [[3], [6, 7], [0, 1, 9], [7, 8, 9], [0, 2, 6, 8]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1549

theorem s_COVER_W5_1720 : FcLB (evalCNF [[5], [1, 2], [0, 1, 9], [7, 8, 9], [0, 2, 6, 8]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1716

theorem s_COVER_W5_1721 : FcLB (evalCNF [[5], [1, 2], [0, 1, 9], [7, 8, 9], [0, 2, 6, 8]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1716

set_option maxHeartbeats 4000000 in
theorem s_COVER_W5_1722 : FcLB (evalCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]]) 13 :=
  have hn : isNormCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_0 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 0 false = [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [3, 5], [1, 2, 3], [2, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 0 true = [[3, 5], [1, 2, 3], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[3, 5], [1, 2, 3], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 1 false = [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 3], [3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] = true := rfl
  have hr1_1 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 1 true = [[3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_2 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 2 false = [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn0_2 : isNormCNF [[1, 3], [3, 5], [0, 1, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr1_2 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 2 true = [[3, 5], [0, 1, 9], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_2 : isNormCNF [[3, 5], [0, 1, 9], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 3 false = [[5], [1, 2], [0, 1, 9], [7, 8, 9], [0, 2, 6, 8]] := rfl
  have hn0_3 : isNormCNF [[5], [1, 2], [0, 1, 9], [7, 8, 9], [0, 2, 6, 8]] = true := rfl
  have hr1_3 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 3 true = [[0, 1, 9], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1, 9], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_5 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 5 false = [[3], [6, 7], [0, 1, 9], [7, 8, 9], [0, 2, 6, 8]] := rfl
  have hn0_5 : isNormCNF [[3], [6, 7], [0, 1, 9], [7, 8, 9], [0, 2, 6, 8]] = true := rfl
  have hr1_5 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 5 true = [[0, 1, 9], [1, 2, 3], [7, 8, 9], [0, 2, 6, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1, 9], [1, 2, 3], [7, 8, 9], [0, 2, 6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 6 false = [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] := rfl
  have hn0_6 : isNormCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr1_6 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 6 true = [[3, 5], [0, 1, 9], [1, 2, 3], [7, 8, 9]] := rfl
  have hn1_6 : isNormCNF [[3, 5], [0, 1, 9], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 7 false = [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] := rfl
  have hn0_7 : isNormCNF [[3, 5], [5, 6], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] = true := rfl
  have hr1_7 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 7 true = [[3, 5], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[3, 5], [0, 1, 9], [1, 2, 3], [0, 2, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 8 false = [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] := rfl
  have hr1_8 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 8 true = [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 9 false = [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [3, 5], [7, 8], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] = true := rfl
  have hr1_9 : restrictCNF [[3, 5], [0, 1, 9], [1, 2, 3], [5, 6, 7], [7, 8, 9], [0, 2, 6, 8]] 9 true = [[3, 5], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[3, 5], [1, 2, 3], [5, 6, 7], [0, 2, 6, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1664) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km4 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1584)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1664) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1664) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1714) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1664) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1664) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1721) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1664) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1664) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1715) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1664) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1664) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1687) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1664) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1664) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_164) (fg_km3 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1664)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1664) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1664) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1664) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1707) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1664)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1714) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1584)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1721) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1718) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1687) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1584)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_164) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1584)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1584) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1707) (fg_km3 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1584)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1721) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1550) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1720) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1550)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1718) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1542) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1718) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1542)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1687) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1714) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1687) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1687)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_164) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1714) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_164) (fg_km4 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_164)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1714) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1707) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1714) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1707) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1707)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1721) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1721) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1550) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1550)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1687) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1717) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1687) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1721) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1721) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1550) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1550)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1721) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1721) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1721) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1550) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1550)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1687) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1718) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1687) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1542)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_164) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1719) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_164) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1542)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1718) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1542)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1707) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1718) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1707) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1542)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1687) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1687) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_164) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1687)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1687) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1687) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1687) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1707) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1687)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_164) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_164) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_164) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1707) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_164)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1548) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1707) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1548)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1723 : FcLB (evalCNF [[5, 6], [1, 2, 3], [3, 4, 5], [2, 4, 6, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_746

theorem s_COVER_W5_1724 : FcLB (evalCNF [[1, 2, 3], [3, 4, 5], [5, 6, 7], [2, 4, 6, 8]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1723

theorem s_COVER_W5_1725 : FcLB (evalCNF [[1, 2], [1, 9], [8, 9], [2, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1726 : FcLB (evalCNF [[1, 9], [2, 8], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1727 : FcLB (evalCNF [[1, 9], [8, 9], [2, 6, 8]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1726

theorem s_COVER_W5_1728 : FcLB (evalCNF [[1, 9], [8, 9], [1, 2, 3], [2, 6, 8]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1725 s_COVER_W5_1727

theorem s_COVER_W5_1729 : FcLB (evalCNF [[1, 9], [8, 9], [1, 2, 3], [2, 4, 6, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1728

theorem s_COVER_W5_1730 : FcLB (evalCNF [[5, 6], [3, 4, 5], [2, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_708

theorem s_COVER_W5_1731 : FcLB (evalCNF [[5, 6], [8, 9], [3, 4, 5], [2, 4, 6, 8]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1730

theorem s_COVER_W5_1732 : FcLB (evalCNF [[1, 2], [1, 9], [8, 9], [2, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1733 : FcLB (evalCNF [[1, 2], [1, 9], [8, 9], [2, 4, 6, 8]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1732

theorem s_COVER_W5_1734 : FcLB (evalCNF [[4, 5], [5, 6], [2, 4, 6, 8]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_744

theorem s_COVER_W5_1735 : FcLB (evalCNF [[4, 5], [5, 6], [8, 9], [2, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1734

theorem s_COVER_W5_1736 : FcLB (evalCNF [[4], [1, 2], [1, 9], [8, 9]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1145

theorem s_COVER_W5_1737 : FcLB (evalCNF [[1, 2], [1, 9], [4, 5], [8, 9]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1736

theorem s_COVER_W5_1738 : FcLB (evalCNF [[4, 5], [5, 6], [4, 6, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_321

theorem s_COVER_W5_1739 : FcLB (evalCNF [[4, 5], [5, 6], [2, 4, 6, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1738

theorem s_COVER_W5_1740 : FcLB (evalCNF [[1, 2], [4, 5], [5, 6], [2, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1739

theorem s_COVER_W5_1741 : FcLB (evalCNF [[6], [1, 2], [1, 9], [8, 9]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1145

theorem s_COVER_W5_1742 : FcLB (evalCNF [[1, 2], [1, 9], [5, 6], [8, 9]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1741

theorem s_COVER_W5_1743 : FcLB (evalCNF [[4, 5], [5, 6], [2, 4, 6]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_304

theorem s_COVER_W5_1744 : FcLB (evalCNF [[1, 2], [4, 5], [5, 6], [2, 4, 6]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1743

theorem s_COVER_W5_1745 : FcLB (evalCNF [[9], [1, 2], [4, 5], [5, 6], [2, 4, 6]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1744

theorem s_COVER_W5_1746 : FcLB (evalCNF [[4, 5], [5, 6], [8, 9], [4, 6, 8]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1474

theorem s_COVER_W5_1747 : FcLB (evalCNF [[1], [4, 5], [5, 6], [8, 9], [4, 6, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1746

theorem s_COVER_W5_1748 : FcLB (evalCNF [[4], [6], [1, 2], [1, 9], [8, 9]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1741

theorem s_COVER_W5_1749 : FcLB (evalCNF [[1, 2], [1, 9], [8, 9], [2, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
