import FcKernel.CertHelpers
import FcKernel.Certs.M8_rng_p_c0
import FcKernel.Certs.M8_rng_p_c1
import FcKernel.Certs.M8_rng_p_c2
import FcKernel.Certs.M8_rng_p_c3
import FcKernel.Certs.M8_rng_p_c4
import FcKernel.Certs.M8_rng_p_c5

namespace FcKernel.Certs

theorem s_M8_rng_p_1500 : FcLB (evalCNF [[11], [15], [8, 16], [12, 16]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1499

theorem s_M8_rng_p_1501 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]]) 8 :=
  have hn : isNormCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 false = [[15], [16], [11, 12], [11, 18]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [11, 12], [11, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 true = [[11, 12], [11, 18], [12, 16], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [11, 18], [12, 16], [15, 18]] = true := rfl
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
  have hr0_16 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 16 false = [[8], [12], [11, 18], [15, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [11, 18], [15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 16 true = [[8, 15], [11, 12], [11, 18], [15, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [11, 12], [11, 18], [15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 18 false = [[11], [15], [8, 16], [12, 16]] := rfl
  have hn0_18 : isNormCNF [[11], [15], [8, 16], [12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 18 true = [[8, 15], [8, 16], [11, 12], [12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [8, 16], [11, 12], [12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 11, 12, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1497 rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1494 rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1311 rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1500 rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1497 rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1494 rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1311 rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1494 rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1497 rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1497 rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1494 rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1494 rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1311 rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1502 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [12, 16], [15, 18], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1501

theorem s_M8_rng_p_1503 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1502

theorem s_M8_rng_p_1504 : FcLB (evalCNF [[17], [8, 15], [11, 12], [12, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1503

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_1505 : FcLB (evalCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 14 :=
  have hn : isNormCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 8 false = [[15], [9, 16], [11, 12], [13, 17], [9, 10, 17], [10, 11, 18], [12, 13, 16]] := rfl
  have hn0_8 : isNormCNF [[15], [9, 16], [11, 12], [13, 17], [9, 10, 17], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 8 true = [[11, 12], [13, 17], [15, 18], [9, 10, 17], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [13, 17], [15, 18], [9, 10, 17], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_9 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 9 false = [[8, 15], [8, 16], [10, 17], [11, 12], [13, 17], [15, 18], [10, 11, 18], [12, 13, 16]] := rfl
  have hn0_9 : isNormCNF [[8, 15], [8, 16], [10, 17], [11, 12], [13, 17], [15, 18], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 9 true = [[8, 15], [11, 12], [13, 17], [15, 18], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [11, 12], [13, 17], [15, 18], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_10 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 10 false = [[8, 15], [9, 17], [11, 12], [11, 18], [13, 17], [15, 18], [8, 9, 16], [12, 13, 16]] := rfl
  have hr1_10 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 10 true = [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [12, 13, 16]] := rfl
  have hr0_11 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 11 false = [[12], [8, 15], [10, 18], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [8, 15], [10, 18], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 11 true = [[8, 15], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 12 false = [[11], [8, 15], [13, 16], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [8, 15], [13, 16], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 12 true = [[8, 15], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 13 false = [[17], [8, 15], [11, 12], [12, 16], [15, 18], [8, 9, 16], [10, 11, 18]] := rfl
  have hn0_13 : isNormCNF [[17], [8, 15], [11, 12], [12, 16], [15, 18], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 13 true = [[8, 15], [11, 12], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [11, 12], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 15 false = [[8], [18], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [11, 12], [13, 17], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 15 true = [[11, 12], [13, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [13, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 16 false = [[8, 9], [8, 15], [11, 12], [12, 13], [13, 17], [15, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_16 : isNormCNF [[8, 9], [8, 15], [11, 12], [12, 13], [13, 17], [15, 18], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 16 true = [[8, 15], [11, 12], [13, 17], [15, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [11, 12], [13, 17], [15, 18], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 17 false = [[13], [8, 15], [9, 10], [11, 12], [15, 18], [8, 9, 16], [10, 11, 18]] := rfl
  have hn0_17 : isNormCNF [[13], [8, 15], [9, 10], [11, 12], [15, 18], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 17 true = [[8, 15], [11, 12], [15, 18], [8, 9, 16], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 15], [11, 12], [15, 18], [8, 9, 16], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 18 false = [[15], [10, 11], [11, 12], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]] := rfl
  have hn0_18 : isNormCNF [[15], [10, 11], [11, 12], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [11, 12], [13, 17], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 18 true = [[8, 15], [11, 12], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [11, 12], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 13, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1348) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1465) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1348) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1418) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1326) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1418) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1326)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1413) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1331) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1413) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1465) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1290) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1238) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1290)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1401) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1465) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1401) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1238)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1403) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1315) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1403) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1315)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1446) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1333) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1446) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1333)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1348) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1348) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1418) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1348) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1348) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1413) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1348) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1348) (fg_km3 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1348) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1290)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1348) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1348) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1401) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1348) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1348) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1403) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1315)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1446) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1333) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1446) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1333)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1489) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1251)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1418) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1418) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1326) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1326)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1418) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1418) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1326) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1418) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1418) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1326) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1418) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1418) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1326) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1326)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1446) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1333) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1446) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1333)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1413) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1290) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1331) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1290)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1401) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1413) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1401) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1403) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1315) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1403) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1315)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1446) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1333) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1446) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1333)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1504) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1318)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1401) (fg_km4 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1401) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1401) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1290)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1403) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1315) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1403) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1315)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1446) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1333) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1446) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1333)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1401) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1401) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1403) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1315)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1446) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1333) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1446) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1333)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1446) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1333) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1446) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1333)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1506 : FcLB (evalCNF [[8, 15], [13, 17], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 15 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1505

theorem s_M8_rng_p_1507 : FcLB (evalCNF [[9, 10], [9, 16], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1508 : FcLB (evalCNF [[9, 16], [11, 12], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1509 : FcLB (evalCNF [[9, 10], [9, 16], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1510 : FcLB (evalCNF [[11], [16], [9, 10]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_441

theorem s_M8_rng_p_1511 : FcLB (evalCNF [[9], [12], [10, 11]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1427

theorem s_M8_rng_p_1512 : FcLB (evalCNF [[12, 16]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_121

theorem s_M8_rng_p_1513 : FcLB (evalCNF [[9], [12, 16]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1512

theorem s_M8_rng_p_1514 : FcLB (evalCNF [[9], [11], [12, 16]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1513

theorem s_M8_rng_p_1515 : FcLB (evalCNF [[10], [12], [9, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_123

theorem s_M8_rng_p_1516 : FcLB (evalCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]]) 7 :=
  have hn : isNormCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 9 false = [[10], [16], [11, 12]] := rfl
  have hn0_9 : isNormCNF [[10], [16], [11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 9 true = [[10, 11], [11, 12], [12, 16]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [11, 12], [12, 16]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 10 false = [[9], [11], [12, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [12, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 10 true = [[9, 16], [11, 12], [12, 16]] := rfl
  have hn1_10 : isNormCNF [[9, 16], [11, 12], [12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 11 false = [[10], [12], [9, 16]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 16]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 11 true = [[9, 10], [9, 16], [12, 16]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [9, 16], [12, 16]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 12 false = [[11], [16], [9, 10]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 12 true = [[9, 10], [9, 16], [10, 11]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 16], [10, 11]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 16 false = [[9], [12], [10, 11]] := rfl
  have hn0_16 : isNormCNF [[9], [12], [10, 11]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 16 true = [[9, 10], [10, 11], [11, 12]] := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1514 rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1515 rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1510 rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1511 rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1514 rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1514 rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1511 rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1508) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1510 rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1511 rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1511 rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1517 : FcLB (evalCNF [[9, 16], [10, 11], [11, 12], [12, 16], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1516

theorem s_M8_rng_p_1518 : FcLB (evalCNF [[10, 11], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1517

theorem s_M8_rng_p_1519 : FcLB (evalCNF [[10, 11], [12, 16], [4, 11, 12], [8, 9, 16], [9, 10, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1518

theorem s_M8_rng_p_1520 : FcLB (evalCNF [[10, 11], [4, 11, 12], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1519

theorem s_M8_rng_p_1521 : FcLB (evalCNF [[4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1520

theorem s_M8_rng_p_1522 : FcLB (evalCNF [[9, 10], [15, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1523 : FcLB (evalCNF [[4, 11], [15, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1524 : FcLB (evalCNF [[9, 10], [15, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_383

theorem s_M8_rng_p_1525 : FcLB (evalCNF [[11], [9, 10], [15, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1524

theorem s_M8_rng_p_1526 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_M8_rng_p_1527 : FcLB (evalCNF [[4, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1526

theorem s_M8_rng_p_1528 : FcLB (evalCNF [[18], [4, 11]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1527

theorem s_M8_rng_p_1529 : FcLB (evalCNF [[4, 11], [15, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1528

theorem s_M8_rng_p_1530 : FcLB (evalCNF [[10], [4, 11], [15, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1529

theorem s_M8_rng_p_1531 : FcLB (evalCNF [[10], [11], [15, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_646

theorem s_M8_rng_p_1532 : FcLB (evalCNF [[4, 11], [9, 10], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1522 s_M8_rng_p_1523 s_M8_rng_p_1525 s_M8_rng_p_1530 s_M8_rng_p_1531

theorem s_M8_rng_p_1533 : FcLB (evalCNF [[16], [4, 11], [9, 10], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1532

theorem s_M8_rng_p_1534 : FcLB (evalCNF [[4, 11], [9, 10], [13, 16], [15, 18], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1533

theorem s_M8_rng_p_1535 : FcLB (evalCNF [[4, 11], [13, 16], [15, 18], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1534

theorem s_M8_rng_p_1536 : FcLB (evalCNF [[4, 11], [9, 10], [13, 16], [8, 9, 16], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1064

theorem s_M8_rng_p_1537 : FcLB (evalCNF [[4, 11], [13, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1536

theorem s_M8_rng_p_1538 : FcLB (evalCNF [[4], [8, 15], [9, 10], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_910

theorem s_M8_rng_p_1539 : FcLB (evalCNF [[4, 11], [8, 15], [9, 10], [13, 16], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1538

theorem s_M8_rng_p_1540 : FcLB (evalCNF [[4, 11], [8, 15], [13, 16], [8, 9, 16], [9, 10, 17]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1539

theorem s_M8_rng_p_1541 : FcLB (evalCNF [[9, 17], [13, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1542 : FcLB (evalCNF [[9, 17]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_116

theorem s_M8_rng_p_1543 : FcLB (evalCNF [[16], [9, 17]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1542

theorem s_M8_rng_p_1544 : FcLB (evalCNF [[9, 17], [13, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1543

theorem s_M8_rng_p_1545 : FcLB (evalCNF [[8], [9, 17], [13, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1544

theorem s_M8_rng_p_1546 : FcLB (evalCNF [[8, 15], [9, 17], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_654 s_M8_rng_p_1541 s_M8_rng_p_657 s_M8_rng_p_1545 s_M8_rng_p_665

theorem s_M8_rng_p_1547 : FcLB (evalCNF [[18], [8, 15], [9, 17], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1546

theorem s_M8_rng_p_1548 : FcLB (evalCNF [[8, 15], [9, 17], [13, 16], [15, 18], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1546

theorem s_M8_rng_p_1549 : FcLB (evalCNF [[8, 15], [9, 17], [11, 18], [13, 16], [15, 18], [8, 9, 16]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1547 s_M8_rng_p_1548

theorem s_M8_rng_p_1550 : FcLB (evalCNF [[4, 11], [8, 15], [9, 17], [11, 18], [13, 16], [15, 18], [8, 9, 16]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1549

theorem s_M8_rng_p_1551 : FcLB (evalCNF [[8, 15], [10, 18], [15, 18], [8, 9, 16], [9, 10, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_899

theorem s_M8_rng_p_1552 : FcLB (evalCNF [[8, 15], [10, 18], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1551

theorem s_M8_rng_p_1553 : FcLB (evalCNF [[4], [8, 15], [10, 18], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1552

theorem s_M8_rng_p_1554 : FcLB (evalCNF [[10], [4, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1527

theorem s_M8_rng_p_1555 : FcLB (evalCNF [[4, 11], [10, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1554

theorem s_M8_rng_p_1556 : FcLB (evalCNF [[18], [4, 11], [10, 17]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1555

theorem s_M8_rng_p_1557 : FcLB (evalCNF [[4, 11], [10, 17], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1335 s_M8_rng_p_1033 s_M8_rng_p_1338 s_M8_rng_p_1556 s_M8_rng_p_1343

theorem s_M8_rng_p_1558 : FcLB (evalCNF [[8], [4, 11], [10, 17], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1557

theorem s_M8_rng_p_1559 : FcLB (evalCNF [[4, 11], [8, 15], [10, 17], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1557

theorem s_M8_rng_p_1560 : FcLB (evalCNF [[4, 11], [8, 15], [8, 16], [10, 17], [15, 18], [10, 11, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1558 s_M8_rng_p_1559

theorem s_M8_rng_p_1561 : FcLB (evalCNF [[4, 11], [8, 15], [8, 16], [10, 17], [13, 16], [15, 18], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1560

theorem s_M8_rng_p_1562 : FcLB (evalCNF [[8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1330

theorem s_M8_rng_p_1563 : FcLB (evalCNF [[4, 11], [8, 9], [8, 15], [11, 18], [15, 18]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1363 s_M8_rng_p_1364

theorem s_M8_rng_p_1564 : FcLB (evalCNF [[4, 11], [8, 9], [8, 15], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1563

theorem s_M8_rng_p_1565 : FcLB (evalCNF [[4, 11], [8, 15], [15, 18], [8, 9, 16], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1564

theorem s_M8_rng_p_1566 : FcLB (evalCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1565

theorem s_M8_rng_p_1567 : FcLB (evalCNF [[4, 11], [8, 15], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1317

theorem s_M8_rng_p_1568 : FcLB (evalCNF [[15], [4, 11], [9, 16], [13, 16], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1065

theorem s_M8_rng_p_1569 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 8 false = [[9], [15], [10, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [10, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 8 true = [[9, 10], [10, 18], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 18], [15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 9 false = [[8], [10], [15, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 9 true = [[8, 15], [10, 18], [15, 18]] := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 10 false = [[9], [18], [8, 15]] := rfl
  have hn0_10 : isNormCNF [[9], [18], [8, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 10 true = [[8, 9], [8, 15], [15, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 15], [15, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 false = [[8], [18], [9, 10]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [9, 10]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 15 true = [[8, 9], [9, 10], [10, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 10], [10, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 false = [[10], [15], [8, 9]] := rfl
  have hn0_18 : isNormCNF [[10], [15], [8, 9]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 15], [9, 10], [10, 18], [15, 18]] 18 true = [[8, 9], [8, 15], [9, 10]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 15], [9, 10]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 15, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_647 rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_24)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_644 rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_637)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_644 rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_637)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_861 rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_637) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_647 rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_24)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_647 rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_24)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_647 rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_24) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_24)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_860 rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_858)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_861 rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_638) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_861 rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_858) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_376)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1570 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1569

theorem s_M8_rng_p_1571 : FcLB (evalCNF [[8, 9], [8, 15], [15, 18], [9, 10, 17], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1570

theorem s_M8_rng_p_1572 : FcLB (evalCNF [[4, 11], [8, 9], [8, 15], [15, 18], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1571

theorem s_M8_rng_p_1573 : FcLB (evalCNF [[13], [4, 11], [8, 9], [8, 15], [15, 18], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1572

theorem s_M8_rng_p_1574 : FcLB (evalCNF [[4, 11], [9, 10], [10, 11], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1081

theorem s_M8_rng_p_1575 : FcLB (evalCNF [[4, 11], [10, 11], [13, 16], [8, 9, 16], [9, 10, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1574

theorem s_M8_rng_p_1576 : FcLB (evalCNF [[15], [4, 11], [10, 11], [13, 16], [8, 9, 16], [9, 10, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1575

theorem s_M8_rng_p_1577 : FcLB (evalCNF [[11], [15, 18]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_645

theorem s_M8_rng_p_1578 : FcLB (evalCNF [[4, 11], [15, 18]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1577

theorem s_M8_rng_p_1579 : FcLB (evalCNF [[10], [4, 11], [15, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1578

theorem s_M8_rng_p_1580 : FcLB (evalCNF [[4, 11], [10, 17], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1132 s_M8_rng_p_1131 s_M8_rng_p_1579 s_M8_rng_p_1209 s_M8_rng_p_1125

theorem s_M8_rng_p_1581 : FcLB (evalCNF [[4, 11], [8, 15], [10, 17], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1580

theorem s_M8_rng_p_1582 : FcLB (evalCNF [[4, 11], [8, 15], [15, 18], [9, 10, 17], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1581

theorem s_M8_rng_p_1583 : FcLB (evalCNF [[16], [4, 11], [8, 15], [15, 18], [9, 10, 17], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1582

theorem s_M8_rng_p_1584 : FcLB (evalCNF [[8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1548

theorem s_M8_rng_p_1585 : FcLB (evalCNF [[11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1584

theorem s_M8_rng_p_1586 : FcLB (evalCNF [[4, 11], [8, 15], [9, 10], [15, 18], [8, 9, 16], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1316

theorem s_M8_rng_p_1587 : FcLB (evalCNF [[4, 11], [8, 15], [9, 10], [13, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1586

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_1588 : FcLB (evalCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 13 :=
  have hn : isNormCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_4 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 4 false = [[11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17]] := rfl
  have hn0_4 : isNormCNF [[11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr1_4 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 4 true = [[8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_4 : isNormCNF [[8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_8 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 8 false = [[15], [4, 11], [9, 16], [13, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_8 : isNormCNF [[15], [4, 11], [9, 16], [13, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_8 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 8 true = [[4, 11], [13, 16], [15, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_8 : isNormCNF [[4, 11], [13, 16], [15, 18], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_9 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 9 false = [[4, 11], [8, 15], [8, 16], [10, 17], [13, 16], [15, 18], [10, 11, 18]] := rfl
  have hn0_9 : isNormCNF [[4, 11], [8, 15], [8, 16], [10, 17], [13, 16], [15, 18], [10, 11, 18]] = true := rfl
  have hr1_9 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 9 true = [[4, 11], [8, 15], [13, 16], [15, 18], [10, 11, 18]] := rfl
  have hn1_9 : isNormCNF [[4, 11], [8, 15], [13, 16], [15, 18], [10, 11, 18]] = true := rfl
  have hr0_10 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 10 false = [[4, 11], [8, 15], [9, 17], [11, 18], [13, 16], [15, 18], [8, 9, 16]] := rfl
  have hn0_10 : isNormCNF [[4, 11], [8, 15], [9, 17], [11, 18], [13, 16], [15, 18], [8, 9, 16]] = true := rfl
  have hr1_10 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 10 true = [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16]] := rfl
  have hn1_10 : isNormCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16]] = true := rfl
  have hr0_11 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 11 false = [[4], [8, 15], [10, 18], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17]] := rfl
  have hn0_11 : isNormCNF [[4], [8, 15], [10, 18], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr1_11 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 11 true = [[8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr0_13 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 13 false = [[16], [4, 11], [8, 15], [15, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_13 : isNormCNF [[16], [4, 11], [8, 15], [15, 18], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 13 true = [[4, 11], [8, 15], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_13 : isNormCNF [[4, 11], [8, 15], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_15 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 15 false = [[8], [18], [4, 11], [13, 16], [9, 10, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [4, 11], [13, 16], [9, 10, 17]] = true := rfl
  have hr1_15 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 15 true = [[4, 11], [13, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_15 : isNormCNF [[4, 11], [13, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_16 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 16 false = [[13], [4, 11], [8, 9], [8, 15], [15, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_16 : isNormCNF [[13], [4, 11], [8, 9], [8, 15], [15, 18], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_16 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 16 true = [[4, 11], [8, 15], [15, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_16 : isNormCNF [[4, 11], [8, 15], [15, 18], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_17 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 17 false = [[4, 11], [8, 15], [9, 10], [13, 16], [15, 18], [8, 9, 16], [10, 11, 18]] := rfl
  have hn0_17 : isNormCNF [[4, 11], [8, 15], [9, 10], [13, 16], [15, 18], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr1_17 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 17 true = [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [10, 11, 18]] := rfl
  have hn1_17 : isNormCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [10, 11, 18]] = true := rfl
  have hr0_18 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 18 false = [[15], [4, 11], [10, 11], [13, 16], [8, 9, 16], [9, 10, 17]] := rfl
  have hr1_18 : restrictCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] 18 true = [[4, 11], [8, 15], [13, 16], [8, 9, 16], [9, 10, 17]] := rfl
  cnf_first_gate (vs := [4, 8, 9, 10, 11, 13, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_1585) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_1585) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_1562) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_1562)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1585) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1585) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1562) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1562)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1585) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1585) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1562) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1562)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_M8_rng_p_1562)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1585) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1585) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1562) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1562)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1585) (fg_km2_d2 hn hn0_4 hr0_4 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1562) (fg_km2_d2 hn hn1_4 hr1_4 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1585) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1585) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1562) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1562)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1585) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1585) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1562) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1562)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn0_4 hr0_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540) (fg_km2_d2 hn hn1_4 hr1_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn1_4 hr1_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1561) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1568) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1561) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1535)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1550) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1568) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1550) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1535)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1568) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1535)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1583) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1567) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1583) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1567)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1568) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1535) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1573) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1568) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1573) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1535)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1587) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1566) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1587) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1566)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1550) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1561) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1550) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1550)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1561) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1561) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1561) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1583) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1567)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1561) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537) (fg_km3 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1561) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1561) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1561) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1573) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1561)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1587) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1566) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_1587) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1561)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1550) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1550) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1550) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1583) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1567)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1550) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537) (fg_km3 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1550) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1550) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1550) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1573) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1550)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1587) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1566) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_1587) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1550)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1583) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1567)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km3 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1573) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1553) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1587) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1566)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1583) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1567) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1583) (fg_km4 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1573) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1567) (fg_km1_d1 hn hr1_13 rfl (le_of_ble rfl) s_M8_rng_p_1567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1587) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1566) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1587) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1566)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1573) (fg_km4 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1573) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1587) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1566) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1537)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1587) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1566) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1587) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1566)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1576) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1540)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1589 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]]) 8 :=
  have hn : isNormCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 false = [[15], [16], [11, 12], [11, 18]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [11, 12], [11, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 true = [[11, 12], [11, 18], [12, 16], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [11, 18], [12, 16], [15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 11 false = [[12], [18], [8, 15], [8, 16]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [8, 15], [8, 16]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 11 true = [[8, 15], [8, 16], [12, 16], [15, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [8, 16], [12, 16], [15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 12 false = [[11], [16], [8, 15], [15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [8, 15], [15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 12 true = [[8, 15], [8, 16], [11, 18], [15, 18]] := rfl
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
  cnf_first_gate (vs := [8, 11, 12, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1299 rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1500 rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1305 rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1292)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1302 rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1291)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1500 rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1590 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [12, 16], [15, 18], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1589

theorem s_M8_rng_p_1591 : FcLB (evalCNF [[8, 15], [9, 17], [11, 12], [11, 18], [12, 16], [15, 18], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1590

theorem s_M8_rng_p_1592 : FcLB (evalCNF [[8, 15], [12, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1593 : FcLB (evalCNF [[9, 17], [12, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1594 : FcLB (evalCNF [[8, 15], [12, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_398

theorem s_M8_rng_p_1595 : FcLB (evalCNF [[9], [8, 15], [12, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1594

theorem s_M8_rng_p_1596 : FcLB (evalCNF [[9, 17], [12, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1543

theorem s_M8_rng_p_1597 : FcLB (evalCNF [[8], [9, 17], [12, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1596

theorem s_M8_rng_p_1598 : FcLB (evalCNF [[8], [12, 16]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1512

theorem s_M8_rng_p_1599 : FcLB (evalCNF [[8], [9], [12, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1598

theorem s_M8_rng_p_1600 : FcLB (evalCNF [[8, 15], [9, 17], [12, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1592 s_M8_rng_p_1593 s_M8_rng_p_1595 s_M8_rng_p_1597 s_M8_rng_p_1599

theorem s_M8_rng_p_1601 : FcLB (evalCNF [[18], [8, 15], [9, 17], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1600

theorem s_M8_rng_p_1602 : FcLB (evalCNF [[8, 15], [9, 17], [12, 16], [15, 18], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1600

theorem s_M8_rng_p_1603 : FcLB (evalCNF [[8, 15], [9, 17], [11, 18], [12, 16], [15, 18], [8, 9, 16]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1601 s_M8_rng_p_1602

theorem s_M8_rng_p_1604 : FcLB (evalCNF [[8, 15], [9, 17], [11, 18], [12, 16], [15, 18], [4, 11, 12], [8, 9, 16]]) 12 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1591 s_M8_rng_p_1603

theorem s_M8_rng_p_1605 : FcLB (evalCNF [[8, 15], [9, 17], [11, 18], [15, 18], [4, 11, 12], [8, 9, 16], [12, 13, 16]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1604

theorem s_M8_rng_p_1606 : FcLB (evalCNF [[12], [8, 9], [8, 15], [9, 10], [15, 18], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1570

theorem s_M8_rng_p_1607 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [11, 12], [15, 18], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1570

theorem s_M8_rng_p_1608 : FcLB (evalCNF [[8, 9], [8, 15], [9, 10], [11, 12], [12, 13], [15, 18], [10, 11, 18]]) 11 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1606 s_M8_rng_p_1607

theorem s_M8_rng_p_1609 : FcLB (evalCNF [[8, 9], [8, 15], [11, 12], [12, 13], [15, 18], [9, 10, 17], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1608

theorem s_M8_rng_p_1610 : FcLB (evalCNF [[8, 9], [8, 15], [12, 13], [15, 18], [4, 11, 12], [9, 10, 17], [10, 11, 18]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1609

theorem s_M8_rng_p_1611 : FcLB (evalCNF [[12], [8, 15], [9, 10], [10, 18], [15, 18], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_899

theorem s_M8_rng_p_1612 : FcLB (evalCNF [[8, 15], [9, 10], [10, 18], [12, 16], [15, 18], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_899

theorem s_M8_rng_p_1613 : FcLB (evalCNF [[4, 12], [8, 15], [9, 10], [10, 18], [12, 16], [15, 18], [8, 9, 16]]) 11 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1611 s_M8_rng_p_1612

theorem s_M8_rng_p_1614 : FcLB (evalCNF [[4, 12], [8, 15], [10, 18], [12, 16], [15, 18], [8, 9, 16], [9, 10, 17]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1613

theorem s_M8_rng_p_1615 : FcLB (evalCNF [[4, 12], [8, 15], [10, 18], [15, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1614

theorem s_M8_rng_p_1616 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]]) 8 :=
  have hn : isNormCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 false = [[15], [16], [11, 12], [11, 18]] := rfl
  have hn0_8 : isNormCNF [[15], [16], [11, 12], [11, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 8 true = [[11, 12], [11, 18], [12, 16], [15, 18]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [11, 18], [12, 16], [15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 11 false = [[12], [18], [8, 15], [8, 16]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [8, 15], [8, 16]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 11 true = [[8, 15], [8, 16], [12, 16], [15, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [8, 16], [12, 16], [15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 12 false = [[11], [16], [8, 15], [15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [8, 15], [15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [8, 16], [11, 12], [11, 18], [12, 16], [15, 18]] 12 true = [[8, 15], [8, 16], [11, 18], [15, 18]] := rfl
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
  cnf_first_gate (vs := [8, 11, 12, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1497 rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1494 rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1308 rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1500 rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1497 rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1494 rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1311 rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1500 rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1293) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1497 rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1497 rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1497 rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1491)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1494 rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1494 rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1490)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1500 rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1294) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1296)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1617 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [12, 16], [15, 18], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1616

theorem s_M8_rng_p_1618 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [11, 12], [12, 16], [15, 18], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1617

theorem s_M8_rng_p_1619 : FcLB (evalCNF [[11, 12], [15, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1620 : FcLB (evalCNF [[10, 17], [11, 12], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1621 : FcLB (evalCNF [[11, 12], [15, 18]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1577

theorem s_M8_rng_p_1622 : FcLB (evalCNF [[10], [11, 12], [15, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1621

theorem s_M8_rng_p_1623 : FcLB (evalCNF [[10, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1207

theorem s_M8_rng_p_1624 : FcLB (evalCNF [[18], [10, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1623

theorem s_M8_rng_p_1625 : FcLB (evalCNF [[10], [18], [11, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_484

theorem s_M8_rng_p_1626 : FcLB (evalCNF [[10, 17], [11, 12], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1619 s_M8_rng_p_1620 s_M8_rng_p_1622 s_M8_rng_p_1624 s_M8_rng_p_1625

theorem s_M8_rng_p_1627 : FcLB (evalCNF [[8], [10, 17], [11, 12], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1626

theorem s_M8_rng_p_1628 : FcLB (evalCNF [[8, 15], [10, 17], [11, 12], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1626

theorem s_M8_rng_p_1629 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [11, 12], [15, 18], [10, 11, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1627 s_M8_rng_p_1628

theorem s_M8_rng_p_1630 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [11, 12], [15, 18], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1618 s_M8_rng_p_1629

theorem s_M8_rng_p_1631 : FcLB (evalCNF [[8, 15], [8, 16], [10, 17], [15, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1630

theorem s_M8_rng_p_1632 : FcLB (evalCNF [[8, 15], [9, 17], [8, 9, 16], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1007

theorem s_M8_rng_p_1633 : FcLB (evalCNF [[4, 12], [8, 15], [9, 17], [8, 9, 16], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1632

theorem s_M8_rng_p_1634 : FcLB (evalCNF [[8, 15], [9, 17], [4, 11, 12], [8, 9, 16], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1633

theorem s_M8_rng_p_1635 : FcLB (evalCNF [[8, 15], [4, 11, 12], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1634

theorem s_M8_rng_p_1636 : FcLB (evalCNF [[15], [10, 11], [4, 11, 12], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1520

theorem s_M8_rng_p_1637 : FcLB (evalCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1315

theorem s_M8_rng_p_1638 : FcLB (evalCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1567

theorem s_M8_rng_p_1639 : FcLB (evalCNF [[8, 15], [12, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1330

theorem s_M8_rng_p_1640 : FcLB (evalCNF [[8, 15], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1639

theorem s_M8_rng_p_1641 : FcLB (evalCNF [[10, 11], [11, 12], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1642 : FcLB (evalCNF [[10], [16], [11, 12]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_434

theorem s_M8_rng_p_1643 : FcLB (evalCNF [[9], [12], [10, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1229

theorem s_M8_rng_p_1644 : FcLB (evalCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]]) 7 :=
  have hn : isNormCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 9 false = [[10], [16], [11, 12]] := rfl
  have hn0_9 : isNormCNF [[10], [16], [11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 9 true = [[10, 11], [11, 12], [12, 16]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [11, 12], [12, 16]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 10 false = [[9], [11], [12, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [12, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 10 true = [[9, 16], [11, 12], [12, 16]] := rfl
  have hn1_10 : isNormCNF [[9, 16], [11, 12], [12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 11 false = [[10], [12], [9, 16]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 16]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 11 true = [[9, 10], [9, 16], [12, 16]] := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 12 false = [[11], [16], [9, 10]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 12 true = [[9, 10], [9, 16], [10, 11]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 16], [10, 11]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 16 false = [[9], [12], [10, 11]] := rfl
  have hn0_16 : isNormCNF [[9], [12], [10, 11]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 16 true = [[9, 10], [10, 11], [11, 12]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 11], [11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1642 rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_424 rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_410)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1642 rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1642 rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1641)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_424 rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_410)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_423 rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1643 rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_424 rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_410)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_424 rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_410) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_410)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_423 rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_594) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_412) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_412)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1645 : FcLB (evalCNF [[9, 16], [10, 11], [11, 12], [12, 16], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1644

theorem s_M8_rng_p_1646 : FcLB (evalCNF [[9, 16], [11, 12], [12, 16], [9, 10, 17], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1645

theorem s_M8_rng_p_1647 : FcLB (evalCNF [[9, 16], [11, 12], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1646

theorem s_M8_rng_p_1648 : FcLB (evalCNF [[9, 16], [4, 11, 12], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1647

theorem s_M8_rng_p_1649 : FcLB (evalCNF [[15], [9, 16], [4, 11, 12], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1648

theorem s_M8_rng_p_1650 : FcLB (evalCNF [[10, 17], [15, 18], [4, 11, 12], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1557

theorem s_M8_rng_p_1651 : FcLB (evalCNF [[10, 17], [12, 16], [15, 18], [4, 11, 12], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1650

theorem s_M8_rng_p_1652 : FcLB (evalCNF [[10, 17], [15, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1651

theorem s_M8_rng_p_1653 : FcLB (evalCNF [[15, 18], [4, 11, 12], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1652

theorem s_M8_rng_p_1654 : FcLB (evalCNF [[12], [8, 15], [9, 10], [10, 18], [15, 18], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1328

theorem s_M8_rng_p_1655 : FcLB (evalCNF [[15], [9, 10], [10, 11], [11, 12], [12, 16], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_596

theorem s_M8_rng_p_1656 : FcLB (evalCNF [[9, 10], [12, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1657 : FcLB (evalCNF [[8, 15], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_639

theorem s_M8_rng_p_1658 : FcLB (evalCNF [[16], [8, 15], [9, 10]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1657

theorem s_M8_rng_p_1659 : FcLB (evalCNF [[9], [12, 16]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_415

theorem s_M8_rng_p_1660 : FcLB (evalCNF [[9, 10], [12, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1659

theorem s_M8_rng_p_1661 : FcLB (evalCNF [[8], [9, 10], [12, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1660

theorem s_M8_rng_p_1662 : FcLB (evalCNF [[8], [16], [9, 10]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_859

theorem s_M8_rng_p_1663 : FcLB (evalCNF [[8, 15], [9, 10], [12, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_920 s_M8_rng_p_1656 s_M8_rng_p_1658 s_M8_rng_p_1661 s_M8_rng_p_1662

theorem s_M8_rng_p_1664 : FcLB (evalCNF [[8, 15], [9, 10], [12, 16], [15, 18], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1663

theorem s_M8_rng_p_1665 : FcLB (evalCNF [[9, 10], [12, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1513

theorem s_M8_rng_p_1666 : FcLB (evalCNF [[8], [9, 10], [12, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1665

theorem s_M8_rng_p_1667 : FcLB (evalCNF [[8, 15], [9, 10], [12, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1656 s_M8_rng_p_920 s_M8_rng_p_1666 s_M8_rng_p_923 s_M8_rng_p_827

theorem s_M8_rng_p_1668 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1667

theorem s_M8_rng_p_1669 : FcLB (evalCNF [[8, 15], [12, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1670 : FcLB (evalCNF [[8, 15], [12, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1598

theorem s_M8_rng_p_1671 : FcLB (evalCNF [[9], [8, 15], [12, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1670

theorem s_M8_rng_p_1672 : FcLB (evalCNF [[8, 15], [9, 10], [12, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1669 s_M8_rng_p_902 s_M8_rng_p_1671 s_M8_rng_p_916 s_M8_rng_p_917

theorem s_M8_rng_p_1673 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [12, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 18) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1654 s_M8_rng_p_1655 s_M8_rng_p_1664 s_M8_rng_p_1668 s_M8_rng_p_1672

theorem s_M8_rng_p_1674 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [15, 18], [8, 9, 16], [10, 11, 18], [12, 13, 16]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1673

theorem s_M8_rng_p_1675 : FcLB (evalCNF [[8, 15], [9, 10], [15, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1674

theorem s_M8_rng_p_1676 : FcLB (evalCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]]) 7 :=
  have hn : isNormCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 9 false = [[10], [16], [11, 12]] := rfl
  have hn0_9 : isNormCNF [[10], [16], [11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 9 true = [[10, 11], [11, 12], [12, 16]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [11, 12], [12, 16]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 10 false = [[9], [11], [12, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [12, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 10 true = [[9, 16], [11, 12], [12, 16]] := rfl
  have hn1_10 : isNormCNF [[9, 16], [11, 12], [12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 11 false = [[10], [12], [9, 16]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [9, 16]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 11 true = [[9, 10], [9, 16], [12, 16]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [9, 16], [12, 16]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 12 false = [[11], [16], [9, 10]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 12 true = [[9, 10], [9, 16], [10, 11]] := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 16 false = [[9], [12], [10, 11]] := rfl
  have hn0_16 : isNormCNF [[9], [12], [10, 11]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 11], [11, 12], [12, 16]] 16 true = [[9, 10], [10, 11], [11, 12]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 11], [11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_417 rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_413)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_420 rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_411)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1510 rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1511 rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_411) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_417 rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_413)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1510 rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_417 rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_413) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_413)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1510 rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1511 rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1507) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1510 rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_414) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1509)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1677 : FcLB (evalCNF [[9, 10], [9, 16], [11, 12], [12, 16], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1676

theorem s_M8_rng_p_1678 : FcLB (evalCNF [[15], [9, 10], [9, 16], [11, 12], [12, 16], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1677

theorem s_M8_rng_p_1679 : FcLB (evalCNF [[12], [8, 9], [8, 15], [9, 10], [15, 18], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_465

theorem s_M8_rng_p_1680 : FcLB (evalCNF [[9, 10], [11, 12], [12, 16], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_450

theorem s_M8_rng_p_1681 : FcLB (evalCNF [[9, 10], [15, 18]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_646

theorem s_M8_rng_p_1682 : FcLB (evalCNF [[11], [9, 10], [15, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1681

theorem s_M8_rng_p_1683 : FcLB (evalCNF [[9, 10], [11, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1339

theorem s_M8_rng_p_1684 : FcLB (evalCNF [[18], [9, 10], [11, 12]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1683

theorem s_M8_rng_p_1685 : FcLB (evalCNF [[11], [18], [9, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_383

theorem s_M8_rng_p_1686 : FcLB (evalCNF [[9, 10], [11, 12], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_446 s_M8_rng_p_430 s_M8_rng_p_1682 s_M8_rng_p_1684 s_M8_rng_p_1685

theorem s_M8_rng_p_1687 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1686

theorem s_M8_rng_p_1688 : FcLB (evalCNF [[9, 10], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1122

theorem s_M8_rng_p_1689 : FcLB (evalCNF [[18], [9, 10], [11, 12]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1688

theorem s_M8_rng_p_1690 : FcLB (evalCNF [[9, 10], [11, 12], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1619 s_M8_rng_p_459 s_M8_rng_p_1622 s_M8_rng_p_1689 s_M8_rng_p_1625

theorem s_M8_rng_p_1691 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [12, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 16) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1678 s_M8_rng_p_1679 s_M8_rng_p_1680 s_M8_rng_p_1687 s_M8_rng_p_1690

theorem s_M8_rng_p_1692 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1691

theorem s_M8_rng_p_1693 : FcLB (evalCNF [[8, 15], [12, 16], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1692

theorem s_M8_rng_p_1694 : FcLB (evalCNF [[9, 10], [12, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1695 : FcLB (evalCNF [[16], [9, 10]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_382

theorem s_M8_rng_p_1696 : FcLB (evalCNF [[9, 10], [12, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1695

theorem s_M8_rng_p_1697 : FcLB (evalCNF [[8], [9, 10], [12, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1696

theorem s_M8_rng_p_1698 : FcLB (evalCNF [[8, 15], [9, 10], [12, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1592 s_M8_rng_p_1694 s_M8_rng_p_1595 s_M8_rng_p_1697 s_M8_rng_p_1599

theorem s_M8_rng_p_1699 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [12, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 11) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1655 s_M8_rng_p_1654 s_M8_rng_p_1668 s_M8_rng_p_1664 s_M8_rng_p_1698

theorem s_M8_rng_p_1700 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1699

theorem s_M8_rng_p_1701 : FcLB (evalCNF [[8, 15], [11, 12], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1700

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_1702 : FcLB (evalCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 15 :=
  have hn : isNormCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_4 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 4 false = [[8, 15], [11, 12], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] := rfl
  have hn0_4 : isNormCNF [[8, 15], [11, 12], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr1_4 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 4 true = [[8, 15], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_4 : isNormCNF [[8, 15], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 8 false = [[15], [9, 16], [4, 11, 12], [9, 10, 17], [10, 11, 18], [12, 13, 16]] := rfl
  have hn0_8 : isNormCNF [[15], [9, 16], [4, 11, 12], [9, 10, 17], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr1_8 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 8 true = [[15, 18], [4, 11, 12], [9, 10, 17], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_8 : isNormCNF [[15, 18], [4, 11, 12], [9, 10, 17], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_9 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 9 false = [[8, 15], [8, 16], [10, 17], [15, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16]] := rfl
  have hr1_9 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 9 true = [[8, 15], [15, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [15, 18], [4, 11, 12], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_10 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 10 false = [[8, 15], [9, 17], [11, 18], [15, 18], [4, 11, 12], [8, 9, 16], [12, 13, 16]] := rfl
  have hn0_10 : isNormCNF [[8, 15], [9, 17], [11, 18], [15, 18], [4, 11, 12], [8, 9, 16], [12, 13, 16]] = true := rfl
  have hr1_10 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 10 true = [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [12, 13, 16]] := rfl
  have hn1_10 : isNormCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [12, 13, 16]] = true := rfl
  have hr0_11 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 11 false = [[4, 12], [8, 15], [10, 18], [15, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16]] := rfl
  have hn0_11 : isNormCNF [[4, 12], [8, 15], [10, 18], [15, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr1_11 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 11 true = [[8, 15], [15, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16]] := rfl
  have hn1_11 : isNormCNF [[8, 15], [15, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr0_12 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 12 false = [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_12 : isNormCNF [[4, 11], [8, 15], [13, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 12 true = [[8, 15], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 15], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 13 false = [[8, 15], [12, 16], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_13 : isNormCNF [[8, 15], [12, 16], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 13 true = [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_13 : isNormCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_15 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 15 false = [[8], [18], [4, 11, 12], [9, 10, 17], [12, 13, 16]] := rfl
  have hn0_15 : isNormCNF [[8], [18], [4, 11, 12], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 15 true = [[4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_15 : isNormCNF [[4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 16 false = [[8, 9], [8, 15], [12, 13], [15, 18], [4, 11, 12], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_16 : isNormCNF [[8, 9], [8, 15], [12, 13], [15, 18], [4, 11, 12], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 16 true = [[8, 15], [15, 18], [4, 11, 12], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 15], [15, 18], [4, 11, 12], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 17 false = [[8, 15], [9, 10], [15, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] := rfl
  have hn0_17 : isNormCNF [[8, 15], [9, 10], [15, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 17 true = [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [10, 11, 18], [12, 13, 16]] = true := rfl
  have hr0_18 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 18 false = [[15], [10, 11], [4, 11, 12], [8, 9, 16], [9, 10, 17], [12, 13, 16]] := rfl
  have hn0_18 : isNormCNF [[15], [10, 11], [4, 11, 12], [8, 9, 16], [9, 10, 17], [12, 13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 15], [15, 18], [4, 11, 12], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]] 18 true = [[8, 15], [4, 11, 12], [8, 9, 16], [9, 10, 17], [12, 13, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 15], [4, 11, 12], [8, 9, 16], [9, 10, 17], [12, 13, 16]] = true := rfl
  cnf_first_gate (vs := [4, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_1701) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_1640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1701) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1701) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_M8_rng_p_1701) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_M8_rng_p_1701) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588) (fg_km4 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1693) (fg_km2_d2 hn hn0_4 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1638) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1693) (fg_km2_d2 hn hn1_4 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1701) (fg_km2_d2 hn hn0_4 hr0_4 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1640) (fg_km2_d2 hn hn1_4 hr1_4 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1701) (fg_km2_d2 hn hn1_4 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1675) (fg_km2_d2 hn hn0_4 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1637) (fg_km2_d2 hn hn1_4 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1675) (fg_km2_d2 hn hn1_4 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1637)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km1_d2 hn hn1_18 hr0_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1701) (fg_km2_d2 hn hn1_4 hr1_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km1_d2 hn hn1_18 hr1_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1640)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1693) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521) (fg_km5 hn hn0_15 hr1_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1653 rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610) (fg_km4 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1675) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1637)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1649) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km6 hn hn1_8 hr1_8 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1635 rfl (le_of_ble rfl) s_M8_rng_p_1636)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1693) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km3 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_1675) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km3 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1631)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1693) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km3 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_1675) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km3 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1605)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1693) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km3 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1675) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km3 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1615)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1693) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1638) (fg_km2_d1 hn hr0_13 rfl (le_of_ble rfl) s_M8_rng_p_1693) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521) (fg_km3 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1675) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1637)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km3 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1588)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1693) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1638) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1693) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_M8_rng_p_1693) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1638) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1693) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1693) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1638) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1638)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1693) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1638)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610) (fg_km4 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1675) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1637) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km6 hn hn0_15 hr0_15 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1635 rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1521)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1675) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1637)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1610)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1675) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1636) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1637)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1703 : FcLB (evalCNF [[8, 15], [15, 18], [4, 11, 12], [6, 13, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 17 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1506 s_M8_rng_p_1702

theorem s_M8_rng_p_1704 : FcLB (evalCNF [[8, 15], [15, 18], [4, 11, 12], [6, 13, 17], [8, 9, 16], [10, 11, 18], [12, 13, 16], [2, 9, 10, 17]]) 18 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1703

theorem s_M8_rng_p_1705 : FcLB (evalCNF [[15, 18], [0, 8, 15], [4, 11, 12], [6, 13, 17], [8, 9, 16], [10, 11, 18], [12, 13, 16], [2, 9, 10, 17]]) 19 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1704

theorem s_M8_rng_p_1706 : FcLB (evalCNF [[8, 9], [9, 17], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1707 : FcLB (evalCNF [[9, 17], [14, 15], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1708 : FcLB (evalCNF [[8, 15], [14, 15], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1709 : FcLB (evalCNF [[15], [17], [8, 9]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_641

theorem s_M8_rng_p_1710 : FcLB (evalCNF [[9], [14], [8, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_639

theorem s_M8_rng_p_1711 : FcLB (evalCNF [[14, 17]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_116

theorem s_M8_rng_p_1712 : FcLB (evalCNF [[9], [14, 17]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1711

theorem s_M8_rng_p_1713 : FcLB (evalCNF [[9], [15], [14, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1712

theorem s_M8_rng_p_1714 : FcLB (evalCNF [[14], [9, 17]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1542

theorem s_M8_rng_p_1715 : FcLB (evalCNF [[8], [14], [9, 17]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1714

theorem s_M8_rng_p_1716 : FcLB (evalCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 8 false = [[9], [15], [14, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [15], [14, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 8 true = [[9, 17], [14, 15], [14, 17]] := rfl
  have hn1_8 : isNormCNF [[9, 17], [14, 15], [14, 17]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 9 false = [[8], [17], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[8], [17], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 9 true = [[8, 15], [14, 15], [14, 17]] := rfl
  have hn1_9 : isNormCNF [[8, 15], [14, 15], [14, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 14 false = [[15], [17], [8, 9]] := rfl
  have hn0_14 : isNormCNF [[15], [17], [8, 9]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 14 true = [[8, 9], [8, 15], [9, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 15], [9, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 15 false = [[8], [14], [9, 17]] := rfl
  have hn0_15 : isNormCNF [[8], [14], [9, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 15 true = [[8, 9], [9, 17], [14, 17]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 17], [14, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 17 false = [[9], [14], [8, 15]] := rfl
  have hn0_17 : isNormCNF [[9], [14], [8, 15]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 15], [9, 17], [14, 15], [14, 17]] 17 true = [[8, 9], [8, 15], [14, 15]] := rfl
  cnf_first_gate (vs := [8, 9, 14, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1713 rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1708) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1713 rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1713 rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1710 rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1707) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1709 rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1708) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1715 rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1708) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1710 rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1708) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1709 rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1710 rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1379) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1710 rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1706) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_556)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1717 : FcLB (evalCNF [[8, 15], [9, 17], [14, 15], [14, 17], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1716

theorem s_M8_rng_p_1718 : FcLB (evalCNF [[8, 15], [14, 15], [14, 17], [8, 9, 16], [9, 10, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1717

theorem s_M8_rng_p_1719 : FcLB (evalCNF [[8, 15], [14, 17], [8, 9, 16], [9, 10, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1718

theorem s_M8_rng_p_1720 : FcLB (evalCNF [[8, 15], [12, 16], [14, 17], [8, 9, 16], [9, 10, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1719

theorem s_M8_rng_p_1721 : FcLB (evalCNF [[8, 15], [11, 18], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1722 : FcLB (evalCNF [[15], [11, 18]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_699

theorem s_M8_rng_p_1723 : FcLB (evalCNF [[8, 15], [11, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1722

theorem s_M8_rng_p_1724 : FcLB (evalCNF [[14], [8, 15], [11, 18]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1723

theorem s_M8_rng_p_1725 : FcLB (evalCNF [[15], [14, 17]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1711

theorem s_M8_rng_p_1726 : FcLB (evalCNF [[8, 15], [14, 17]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1725

theorem s_M8_rng_p_1727 : FcLB (evalCNF [[18], [8, 15], [14, 17]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1726

theorem s_M8_rng_p_1728 : FcLB (evalCNF [[8, 15], [11, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1721 s_M8_rng_p_49 s_M8_rng_p_1724 s_M8_rng_p_1727 s_M8_rng_p_884

theorem s_M8_rng_p_1729 : FcLB (evalCNF [[12], [8, 15], [11, 18], [14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1728

theorem s_M8_rng_p_1730 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1728

theorem s_M8_rng_p_1731 : FcLB (evalCNF [[8, 15], [11, 12], [11, 18], [12, 16], [14, 17], [14, 15, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1729 s_M8_rng_p_1730

theorem s_M8_rng_p_1732 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [14, 17], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1731

theorem s_M8_rng_p_1733 : FcLB (evalCNF [[10, 18], [14, 17], [14, 15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1734 : FcLB (evalCNF [[10, 18], [14, 17], [9, 10, 17], [14, 15, 18]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_71 s_M8_rng_p_1733

theorem s_M8_rng_p_1735 : FcLB (evalCNF [[8, 15], [10, 18], [14, 17], [14, 15, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_50 s_M8_rng_p_49 s_M8_rng_p_880 s_M8_rng_p_1727 s_M8_rng_p_884

theorem s_M8_rng_p_1736 : FcLB (evalCNF [[8], [10, 17], [10, 18], [14, 17], [14, 15, 18]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_44

theorem s_M8_rng_p_1737 : FcLB (evalCNF [[8, 9], [8, 15], [14, 15], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1738 : FcLB (evalCNF [[10], [8, 9], [8, 15], [14, 15], [14, 17]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1737

theorem s_M8_rng_p_1739 : FcLB (evalCNF [[8, 9], [8, 15], [10, 18], [15, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1740 : FcLB (evalCNF [[17], [8, 9], [8, 15], [10, 18], [15, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1739

theorem s_M8_rng_p_1741 : FcLB (evalCNF [[8, 9], [14, 17], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1742 : FcLB (evalCNF [[8, 9], [14, 17]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_244

theorem s_M8_rng_p_1743 : FcLB (evalCNF [[10], [8, 9], [14, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1742

theorem s_M8_rng_p_1744 : FcLB (evalCNF [[17], [10, 18]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_240

theorem s_M8_rng_p_1745 : FcLB (evalCNF [[10, 18], [14, 17]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1744

theorem s_M8_rng_p_1746 : FcLB (evalCNF [[9], [10, 18], [14, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1745

theorem s_M8_rng_p_1747 : FcLB (evalCNF [[9], [10], [14, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1712

theorem s_M8_rng_p_1748 : FcLB (evalCNF [[8, 9], [10, 18], [14, 17], [9, 10, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1741 s_M8_rng_p_1149 s_M8_rng_p_1743 s_M8_rng_p_1746 s_M8_rng_p_1747

theorem s_M8_rng_p_1749 : FcLB (evalCNF [[8], [10, 18], [14, 17], [14, 18], [9, 10, 17]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_192

end FcKernel.Certs
