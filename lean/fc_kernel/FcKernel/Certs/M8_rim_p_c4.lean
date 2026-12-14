import FcKernel.CertHelpers
import FcKernel.Certs.M8_rim_p_c0
import FcKernel.Certs.M8_rim_p_c1
import FcKernel.Certs.M8_rim_p_c2
import FcKernel.Certs.M8_rim_p_c3

namespace FcKernel.Certs

theorem s_M8_rim_p_1000 : FcLB (evalCNF [[9, 17], [9, 18], [11, 12], [12, 17], [14, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_998 s_M8_rim_p_999

theorem s_M8_rim_p_1001 : FcLB (evalCNF [[11], [9, 17], [9, 18], [12, 17]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_975

theorem s_M8_rim_p_1002 : FcLB (evalCNF [[11], [14], [9, 17], [9, 18], [12, 17]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1001

theorem s_M8_rim_p_1003 : FcLB (evalCNF [[15], [9, 17], [9, 18], [14, 18]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_997

theorem s_M8_rim_p_1004 : FcLB (evalCNF [[12], [15], [9, 17], [9, 18], [14, 18]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1003

theorem s_M8_rim_p_1005 : FcLB (evalCNF [[9], [12], [11, 15], [14, 15], [14, 18]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_956

theorem s_M8_rim_p_1006 : FcLB (evalCNF [[9], [14], [11, 12], [11, 15], [12, 17]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_952

theorem s_M8_rim_p_1007 : FcLB (evalCNF [[11], [17], [9, 18], [14, 15], [14, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_992

theorem s_M8_rim_p_1008 : FcLB (evalCNF [[17], [18], [11, 12], [11, 15], [14, 15]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_944

theorem s_M8_rim_p_1009 : FcLB (evalCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]]) 10 :=
  have hn : isNormCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 9 false = [[17], [18], [11, 12], [11, 15], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[17], [18], [11, 12], [11, 15], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 9 true = [[11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] := rfl
  have hn1_9 : isNormCNF [[11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 11 false = [[12], [15], [9, 17], [9, 18], [14, 18]] := rfl
  have hn0_11 : isNormCNF [[12], [15], [9, 17], [9, 18], [14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 11 true = [[9, 17], [9, 18], [12, 17], [14, 15], [14, 18]] := rfl
  have hn1_11 : isNormCNF [[9, 17], [9, 18], [12, 17], [14, 15], [14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 12 false = [[11], [17], [9, 18], [14, 15], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [17], [9, 18], [14, 15], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 12 true = [[9, 17], [9, 18], [11, 15], [14, 15], [14, 18]] := rfl
  have hn1_12 : isNormCNF [[9, 17], [9, 18], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 14 false = [[15], [18], [9, 17], [11, 12], [12, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [18], [9, 17], [11, 12], [12, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 14 true = [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17]] := rfl
  have hn1_14 : isNormCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17]] = true := rfl
  have hr0_15 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 15 false = [[11], [14], [9, 17], [9, 18], [12, 17]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [9, 17], [9, 18], [12, 17]] = true := rfl
  have hr1_15 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 15 true = [[9, 17], [9, 18], [11, 12], [12, 17], [14, 18]] := rfl
  have hn1_15 : isNormCNF [[9, 17], [9, 18], [11, 12], [12, 17], [14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 17 false = [[9], [12], [11, 15], [14, 15], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[9], [12], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 17 true = [[9, 18], [11, 12], [11, 15], [14, 15], [14, 18]] := rfl
  have hn1_17 : isNormCNF [[9, 18], [11, 12], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 18 false = [[9], [14], [11, 12], [11, 15], [12, 17]] := rfl
  have hn0_18 : isNormCNF [[9], [14], [11, 12], [11, 15], [12, 17]] = true := rfl
  have hr1_18 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 18 true = [[9, 17], [11, 12], [11, 15], [12, 17], [14, 15]] := rfl
  cnf_first_gate (vs := [9, 11, 12, 14, 15, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1004 rfl (le_of_ble rfl) s_M8_rim_p_990) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_990) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_990)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1008 rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_996) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1008 rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1008 rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1000) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1005 rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_994)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1006 rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1004 rfl (le_of_ble rfl) s_M8_rim_p_990) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_996) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_990) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_990)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1004 rfl (le_of_ble rfl) s_M8_rim_p_990) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_990) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_990)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1004 rfl (le_of_ble rfl) s_M8_rim_p_990) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1000) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_990) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_990)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1004 rfl (le_of_ble rfl) s_M8_rim_p_990) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_990) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_990)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1006 rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_990) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1007 rfl (le_of_ble rfl) s_M8_rim_p_996) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_996) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_996)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1002 rfl (le_of_ble rfl) s_M8_rim_p_1000) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1000) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_996) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1000)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1005 rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_996) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_994)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1006 rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_996) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1002 rfl (le_of_ble rfl) s_M8_rim_p_1000) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1000) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1000)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1005 rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_994)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1006 rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1005 rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1000) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_994)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1006 rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1000) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1006 rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_965)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1010 : FcLB (evalCNF [[9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1009

theorem s_M8_rim_p_1011 : FcLB (evalCNF [[1, 8], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1010

theorem s_M8_rim_p_1012 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1013 : FcLB (evalCNF [[11, 15], [13, 14], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1014 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1015 : FcLB (evalCNF [[15], [13, 14]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_330

theorem s_M8_rim_p_1016 : FcLB (evalCNF [[12], [15], [13, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1015

theorem s_M8_rim_p_1017 : FcLB (evalCNF [[14, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_315

theorem s_M8_rim_p_1018 : FcLB (evalCNF [[13], [14, 15]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1017

theorem s_M8_rim_p_1019 : FcLB (evalCNF [[11], [13], [14, 15]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1018

theorem s_M8_rim_p_1020 : FcLB (evalCNF [[13], [15], [11, 12]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_625

theorem s_M8_rim_p_1021 : FcLB (evalCNF [[11], [14], [12, 13]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_858

theorem s_M8_rim_p_1022 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  have hn : isNormCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 11 false = [[12], [15], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [15], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 11 true = [[12, 13], [13, 14], [14, 15]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 12 false = [[11], [13], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 12 true = [[11, 15], [13, 14], [14, 15]] := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 13 false = [[12], [14], [11, 15]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [11, 15]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 13 true = [[11, 12], [11, 15], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [11, 15], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 14 false = [[13], [15], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 14 true = [[11, 12], [11, 15], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [11, 15], [12, 13]] = true := rfl
  have hr0_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 false = [[11], [14], [12, 13]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 true = [[11, 12], [12, 13], [13, 14]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1019 rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1016 rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_25)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1020 rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1016 rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_25)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1019 rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1019 rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1019 rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1020 rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1021 rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_943) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1020 rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1023 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1022

theorem s_M8_rim_p_1024 : FcLB (evalCNF [[9], [11, 12], [11, 15], [12, 13], [14, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1023

theorem s_M8_rim_p_1025 : FcLB (evalCNF [[9, 18], [11, 12], [11, 15], [12, 13], [14, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1023

theorem s_M8_rim_p_1026 : FcLB (evalCNF [[8, 9], [9, 18], [11, 12], [11, 15], [12, 13], [14, 15], [13, 14, 18]]) 11 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1024 s_M8_rim_p_1025

theorem s_M8_rim_p_1027 : FcLB (evalCNF [[1, 8], [8, 9], [9, 18], [11, 12], [11, 15], [12, 13], [14, 15], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1026

theorem s_M8_rim_p_1028 : FcLB (evalCNF [[9, 18], [13, 17], [13, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1029 : FcLB (evalCNF [[8], [9, 18], [13, 17], [13, 18]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1028

theorem s_M8_rim_p_1030 : FcLB (evalCNF [[1, 8], [9, 18], [13, 17], [13, 18], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1029 s_M8_rim_p_679

theorem s_M8_rim_p_1031 : FcLB (evalCNF [[1, 8], [13, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1032 : FcLB (evalCNF [[1, 8]]) 1 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_344

theorem s_M8_rim_p_1033 : FcLB (evalCNF [[17], [1, 8]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1032

theorem s_M8_rim_p_1034 : FcLB (evalCNF [[1, 8], [13, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1033

theorem s_M8_rim_p_1035 : FcLB (evalCNF [[9], [1, 8], [13, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1034

theorem s_M8_rim_p_1036 : FcLB (evalCNF [[9, 18]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_71

theorem s_M8_rim_p_1037 : FcLB (evalCNF [[17], [9, 18]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1036

theorem s_M8_rim_p_1038 : FcLB (evalCNF [[9, 18], [13, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1037

theorem s_M8_rim_p_1039 : FcLB (evalCNF [[8], [9, 18], [13, 17]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1038

theorem s_M8_rim_p_1040 : FcLB (evalCNF [[13, 17]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_66

theorem s_M8_rim_p_1041 : FcLB (evalCNF [[8], [13, 17]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1040

theorem s_M8_rim_p_1042 : FcLB (evalCNF [[8], [9], [13, 17]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1041

theorem s_M8_rim_p_1043 : FcLB (evalCNF [[1, 8], [9, 18], [13, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1031 s_M8_rim_p_694 s_M8_rim_p_1035 s_M8_rim_p_1039 s_M8_rim_p_1042

theorem s_M8_rim_p_1044 : FcLB (evalCNF [[1, 8], [9, 18], [13, 17], [8, 9, 17], [13, 14, 18]]) 9 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1030 s_M8_rim_p_1043

theorem s_M8_rim_p_1045 : FcLB (evalCNF [[1, 8], [9, 18], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1044

theorem s_M8_rim_p_1046 : FcLB (evalCNF [[1, 8], [9, 18], [11, 12], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1045

theorem s_M8_rim_p_1047 : FcLB (evalCNF [[1, 8], [12, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1048 : FcLB (evalCNF [[1, 8], [9, 18], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1049 : FcLB (evalCNF [[12, 17]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_66

theorem s_M8_rim_p_1050 : FcLB (evalCNF [[8], [12, 17]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1049

theorem s_M8_rim_p_1051 : FcLB (evalCNF [[1, 8], [12, 17]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1050

theorem s_M8_rim_p_1052 : FcLB (evalCNF [[9], [1, 8], [12, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1051

theorem s_M8_rim_p_1053 : FcLB (evalCNF [[8], [9, 18]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1036

theorem s_M8_rim_p_1054 : FcLB (evalCNF [[1, 8], [9, 18]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1053

theorem s_M8_rim_p_1055 : FcLB (evalCNF [[17], [1, 8], [9, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1054

theorem s_M8_rim_p_1056 : FcLB (evalCNF [[9], [17], [1, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1033

theorem s_M8_rim_p_1057 : FcLB (evalCNF [[1, 8], [9, 18], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1047 s_M8_rim_p_1048 s_M8_rim_p_1052 s_M8_rim_p_1055 s_M8_rim_p_1056

theorem s_M8_rim_p_1058 : FcLB (evalCNF [[11], [1, 8], [9, 18], [12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1057

theorem s_M8_rim_p_1059 : FcLB (evalCNF [[1, 8], [9, 18], [11, 12], [12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1057

theorem s_M8_rim_p_1060 : FcLB (evalCNF [[1, 8], [9, 18], [11, 12], [11, 15], [12, 17], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1058 s_M8_rim_p_1059

theorem s_M8_rim_p_1061 : FcLB (evalCNF [[1, 8], [9, 18], [11, 12], [11, 15], [8, 9, 17], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1060

theorem s_M8_rim_p_1062 : FcLB (evalCNF [[1, 8], [9, 18], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1045

theorem s_M8_rim_p_1063 : FcLB (evalCNF [[1, 8], [8, 9], [9, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1064 : FcLB (evalCNF [[14], [1, 8], [8, 9], [9, 18]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1063

theorem s_M8_rim_p_1065 : FcLB (evalCNF [[1, 8], [8, 9], [9, 18], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1066 : FcLB (evalCNF [[1, 8], [8, 9], [9, 18], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1064 s_M8_rim_p_1065

theorem s_M8_rim_p_1067 : FcLB (evalCNF [[1, 8], [8, 9], [9, 18], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1066

theorem s_M8_rim_p_1068 : FcLB (evalCNF [[1, 8], [9, 18], [14, 15], [8, 9, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1067

theorem s_M8_rim_p_1069 : FcLB (evalCNF [[1, 8], [9, 18], [11, 15], [14, 15], [8, 9, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1068

theorem s_M8_rim_p_1070 : FcLB (evalCNF [[9, 17], [9, 18], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1071 : FcLB (evalCNF [[14], [9, 17], [9, 18], [13, 17]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1070

theorem s_M8_rim_p_1072 : FcLB (evalCNF [[9, 17], [9, 18], [13, 17], [14, 15], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1071 s_M8_rim_p_261

theorem s_M8_rim_p_1073 : FcLB (evalCNF [[13, 17], [14, 15], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1074 : FcLB (evalCNF [[13, 17], [14, 15]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1018

theorem s_M8_rim_p_1075 : FcLB (evalCNF [[18], [13, 17], [14, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1074

theorem s_M8_rim_p_1076 : FcLB (evalCNF [[9, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_92

theorem s_M8_rim_p_1077 : FcLB (evalCNF [[13], [9, 18]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1076

theorem s_M8_rim_p_1078 : FcLB (evalCNF [[9, 18], [13, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1077

theorem s_M8_rim_p_1079 : FcLB (evalCNF [[14], [9, 18], [13, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1078

theorem s_M8_rim_p_1080 : FcLB (evalCNF [[13, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_87

theorem s_M8_rim_p_1081 : FcLB (evalCNF [[14], [13, 17]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1080

theorem s_M8_rim_p_1082 : FcLB (evalCNF [[14], [18], [13, 17]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1081

theorem s_M8_rim_p_1083 : FcLB (evalCNF [[9, 18], [13, 17], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1073 s_M8_rim_p_389 s_M8_rim_p_1075 s_M8_rim_p_1079 s_M8_rim_p_1082

theorem s_M8_rim_p_1084 : FcLB (evalCNF [[9, 18], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1072 s_M8_rim_p_1083

theorem s_M8_rim_p_1085 : FcLB (evalCNF [[1, 8], [9, 18], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1084

theorem s_M8_rim_p_1086 : FcLB (evalCNF [[11], [1, 8], [9, 18], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1085

theorem s_M8_rim_p_1087 : FcLB (evalCNF [[11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1023

theorem s_M8_rim_p_1088 : FcLB (evalCNF [[8], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1087

theorem s_M8_rim_p_1089 : FcLB (evalCNF [[1, 8], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1088

theorem s_M8_rim_p_1090 : FcLB (evalCNF [[1], [9, 17], [9, 18], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_979

theorem s_M8_rim_p_1091 : FcLB (evalCNF [[11, 12], [11, 15], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1092 : FcLB (evalCNF [[17], [11, 12], [11, 15], [14, 15]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1091

theorem s_M8_rim_p_1093 : FcLB (evalCNF [[11, 12], [11, 15], [12, 17], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1094 : FcLB (evalCNF [[9, 17], [11, 12], [11, 15], [12, 17], [14, 15]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1092 s_M8_rim_p_1093

theorem s_M8_rim_p_1095 : FcLB (evalCNF [[18], [11, 12], [11, 15], [14, 15]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1091

theorem s_M8_rim_p_1096 : FcLB (evalCNF [[17], [18], [11, 12], [11, 15], [14, 15]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1095

theorem s_M8_rim_p_1097 : FcLB (evalCNF [[9], [11, 12], [11, 15], [12, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_985

theorem s_M8_rim_p_1098 : FcLB (evalCNF [[9], [14], [11, 12], [11, 15], [12, 17]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1097

theorem s_M8_rim_p_1099 : FcLB (evalCNF [[9, 17], [9, 18], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1100 : FcLB (evalCNF [[11], [9, 17], [9, 18], [12, 17]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1099

theorem s_M8_rim_p_1101 : FcLB (evalCNF [[11], [14], [9, 17], [9, 18], [12, 17]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1100

theorem s_M8_rim_p_1102 : FcLB (evalCNF [[15], [18], [9, 17], [11, 12], [12, 17]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_940

theorem s_M8_rim_p_1103 : FcLB (evalCNF [[12], [15], [9, 17], [9, 18], [14, 18]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_998

theorem s_M8_rim_p_1104 : FcLB (evalCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]]) 10 :=
  have hn : isNormCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 9 false = [[17], [18], [11, 12], [11, 15], [14, 15]] := rfl
  have hn0_9 : isNormCNF [[17], [18], [11, 12], [11, 15], [14, 15]] = true := rfl
  have hr1_9 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 9 true = [[11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] := rfl
  have hn1_9 : isNormCNF [[11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 11 false = [[12], [15], [9, 17], [9, 18], [14, 18]] := rfl
  have hn0_11 : isNormCNF [[12], [15], [9, 17], [9, 18], [14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 11 true = [[9, 17], [9, 18], [12, 17], [14, 15], [14, 18]] := rfl
  have hn1_11 : isNormCNF [[9, 17], [9, 18], [12, 17], [14, 15], [14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 12 false = [[11], [17], [9, 18], [14, 15], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [17], [9, 18], [14, 15], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 12 true = [[9, 17], [9, 18], [11, 15], [14, 15], [14, 18]] := rfl
  have hr0_14 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 14 false = [[15], [18], [9, 17], [11, 12], [12, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [18], [9, 17], [11, 12], [12, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 14 true = [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17]] := rfl
  have hn1_14 : isNormCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17]] = true := rfl
  have hr0_15 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 15 false = [[11], [14], [9, 17], [9, 18], [12, 17]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [9, 17], [9, 18], [12, 17]] = true := rfl
  have hr1_15 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 15 true = [[9, 17], [9, 18], [11, 12], [12, 17], [14, 18]] := rfl
  have hn1_15 : isNormCNF [[9, 17], [9, 18], [11, 12], [12, 17], [14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 17 false = [[9], [12], [11, 15], [14, 15], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[9], [12], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 17 true = [[9, 18], [11, 12], [11, 15], [14, 15], [14, 18]] := rfl
  have hn1_17 : isNormCNF [[9, 18], [11, 12], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 18 false = [[9], [14], [11, 12], [11, 15], [12, 17]] := rfl
  have hn0_18 : isNormCNF [[9], [14], [11, 12], [11, 15], [12, 17]] = true := rfl
  have hr1_18 : restrictCNF [[9, 17], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] 18 true = [[9, 17], [11, 12], [11, 15], [12, 17], [14, 15]] := rfl
  have hn1_18 : isNormCNF [[9, 17], [11, 12], [11, 15], [12, 17], [14, 15]] = true := rfl
  cnf_first_gate (vs := [9, 11, 12, 14, 15, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1103 rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_950)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1007 rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_958)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1096 rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1101 rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_942)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1096 rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1098 rfl (le_of_ble rfl) s_M8_rim_p_1094) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1094) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_988) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1094)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1007 rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_958)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1103 rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_950)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1101 rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_942)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1103 rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_950)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1098 rfl (le_of_ble rfl) s_M8_rim_p_1094) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1094) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_950) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1094)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1007 rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_958)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1007 rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_958)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1007 rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_958)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1007 rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1094) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_958) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_958)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1101 rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_942)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1102 rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_954)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1098 rfl (le_of_ble rfl) s_M8_rim_p_1094) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1094) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_954) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1094)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1101 rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_942)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1098 rfl (le_of_ble rfl) s_M8_rim_p_1094) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1094) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_942) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1094)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1098 rfl (le_of_ble rfl) s_M8_rim_p_1094) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1094) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_994) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1094)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1105 : FcLB (evalCNF [[9, 17], [9, 18], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1104

theorem s_M8_rim_p_1106 : FcLB (evalCNF [[9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1105

theorem s_M8_rim_p_1107 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  have hn : isNormCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 11 false = [[12], [15], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [15], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 11 true = [[12, 13], [13, 14], [14, 15]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 12 false = [[11], [13], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 12 true = [[11, 15], [13, 14], [14, 15]] := rfl
  have hn1_12 : isNormCNF [[11, 15], [13, 14], [14, 15]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 13 false = [[12], [14], [11, 15]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [11, 15]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 13 true = [[11, 12], [11, 15], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [11, 15], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 14 false = [[13], [15], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 14 true = [[11, 12], [11, 15], [12, 13]] := rfl
  have hr0_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 false = [[11], [14], [12, 13]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 true = [[11, 12], [12, 13], [13, 14]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1019 rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1016 rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_25)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1020 rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1021 rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1019 rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1020 rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1019 rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1013)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1020 rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1021 rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1020 rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1108 : FcLB (evalCNF [[11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1107

theorem s_M8_rim_p_1109 : FcLB (evalCNF [[8], [11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1108

theorem s_M8_rim_p_1110 : FcLB (evalCNF [[1, 8], [11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1109

theorem s_M8_rim_p_1111 : FcLB (evalCNF [[9], [1, 8], [11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1110

theorem s_M8_rim_p_1112 : FcLB (evalCNF [[8, 17], [11, 12], [11, 15], [12, 17], [14, 15]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1092 s_M8_rim_p_1093

theorem s_M8_rim_p_1113 : FcLB (evalCNF [[8, 17], [11, 12], [11, 15], [14, 15], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1112

theorem s_M8_rim_p_1114 : FcLB (evalCNF [[11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1113

theorem s_M8_rim_p_1115 : FcLB (evalCNF [[1, 8], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1114

theorem s_M8_rim_p_1116 : FcLB (evalCNF [[1, 8], [9, 18], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1117 : FcLB (evalCNF [[9], [1, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1032

theorem s_M8_rim_p_1118 : FcLB (evalCNF [[1, 8], [9, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1117

theorem s_M8_rim_p_1119 : FcLB (evalCNF [[17], [1, 8], [9, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1118

theorem s_M8_rim_p_1120 : FcLB (evalCNF [[9], [13, 17]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1080

theorem s_M8_rim_p_1121 : FcLB (evalCNF [[9, 18], [13, 17]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1120

theorem s_M8_rim_p_1122 : FcLB (evalCNF [[8], [9, 18], [13, 17]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1121

theorem s_M8_rim_p_1123 : FcLB (evalCNF [[8], [9, 18]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1076

theorem s_M8_rim_p_1124 : FcLB (evalCNF [[8], [17], [9, 18]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1123

theorem s_M8_rim_p_1125 : FcLB (evalCNF [[1, 8], [9, 18], [13, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1116 s_M8_rim_p_680 s_M8_rim_p_1119 s_M8_rim_p_1122 s_M8_rim_p_1124

theorem s_M8_rim_p_1126 : FcLB (evalCNF [[1, 8], [9, 18], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1125

theorem s_M8_rim_p_1127 : FcLB (evalCNF [[14], [1, 8], [9, 18], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1126

theorem s_M8_rim_p_1128 : FcLB (evalCNF [[11], [14], [1, 8], [9, 18], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1127

theorem s_M8_rim_p_1129 : FcLB (evalCNF [[1, 8], [8, 17], [11, 12], [11, 15], [14, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1113

theorem s_M8_rim_p_1130 : FcLB (evalCNF [[18], [1, 8], [8, 17], [11, 12], [11, 15], [14, 15], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1129

theorem s_M8_rim_p_1131 : FcLB (evalCNF [[9, 18], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1087

theorem s_M8_rim_p_1132 : FcLB (evalCNF [[8], [9, 18], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1131

theorem s_M8_rim_p_1133 : FcLB (evalCNF [[1, 8], [9, 18], [13, 18], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_881

theorem s_M8_rim_p_1134 : FcLB (evalCNF [[1, 8], [9, 18], [11, 12], [13, 18], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1133

theorem s_M8_rim_p_1135 : FcLB (evalCNF [[15], [1, 8], [9, 18], [11, 12], [13, 18], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1134

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_1136 : FcLB (evalCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 14 :=
  have hn : isNormCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_1 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 1 false = [[8], [9, 18], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_1 : isNormCNF [[8], [9, 18], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_1 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 1 true = [[9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_1 : isNormCNF [[9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 8 false = [[1], [9, 17], [9, 18], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[1], [9, 17], [9, 18], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 8 true = [[9, 18], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 18], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 9 false = [[18], [1, 8], [8, 17], [11, 12], [11, 15], [14, 15], [12, 13, 17]] := rfl
  have hn0_9 : isNormCNF [[18], [1, 8], [8, 17], [11, 12], [11, 15], [14, 15], [12, 13, 17]] = true := rfl
  have hr1_9 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 9 true = [[1, 8], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[1, 8], [11, 12], [11, 15], [14, 15], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 11 false = [[12], [15], [1, 8], [9, 18], [8, 9, 17], [13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[12], [15], [1, 8], [9, 18], [8, 9, 17], [13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 11 true = [[1, 8], [9, 18], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[1, 8], [9, 18], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 12 false = [[11], [1, 8], [9, 18], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [1, 8], [9, 18], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 12 true = [[1, 8], [9, 18], [11, 15], [14, 15], [8, 9, 17], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[1, 8], [9, 18], [11, 15], [14, 15], [8, 9, 17], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 13 false = [[1, 8], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17]] := rfl
  have hn0_13 : isNormCNF [[1, 8], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17]] = true := rfl
  have hr1_13 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 13 true = [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17]] := rfl
  have hn1_13 : isNormCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17]] = true := rfl
  have hr0_14 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 14 false = [[15], [1, 8], [9, 18], [11, 12], [13, 18], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [1, 8], [9, 18], [11, 12], [13, 18], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 14 true = [[1, 8], [9, 18], [11, 12], [11, 15], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 8], [9, 18], [11, 12], [11, 15], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 15 false = [[11], [14], [1, 8], [9, 18], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [1, 8], [9, 18], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 15 true = [[1, 8], [9, 18], [11, 12], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hr0_17 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 17 false = [[1, 8], [8, 9], [9, 18], [11, 12], [11, 15], [12, 13], [14, 15], [13, 14, 18]] := rfl
  have hn0_17 : isNormCNF [[1, 8], [8, 9], [9, 18], [11, 12], [11, 15], [12, 13], [14, 15], [13, 14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 17 true = [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 18 false = [[9], [1, 8], [11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[9], [1, 8], [11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]] 18 true = [[1, 8], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[1, 8], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [1, 8, 9, 11, 12, 13, 14, 15, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1106) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_M8_rim_p_1106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1106) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1106) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1106)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1106)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1106) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km2_d2 hn hn0_1 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1106) (fg_km2_d2 hn hn1_1 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1106) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km1_d2 hn hn1_18 hr0_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1132) (fg_km1_d2 hn hn0_18 hr1_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1106) (fg_km1_d2 hn hn1_18 hr1_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1106)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089) (fg_km3 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km3 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km3 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046) (fg_km3 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km3 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1090)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1130 rfl (le_of_ble rfl) s_M8_rim_p_1089) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km6 hn hn0_9 hr0_9 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1069 rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km4 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1130 rfl (le_of_ble rfl) s_M8_rim_p_1089) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1128 rfl (le_of_ble rfl) s_M8_rim_p_1046) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027) (fg_km4 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km5 hn hn1_18 hr0_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1130 rfl (le_of_ble rfl) s_M8_rim_p_1089) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1089)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km6 hn hn0_11 hr0_11 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1069 rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km4 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1135 rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1128 rfl (le_of_ble rfl) s_M8_rim_p_1046) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027) (fg_km4 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km6 hn hn0_11 hr0_11 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1115 rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1062)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km5 hn hn0_14 hr1_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1069 rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046) (fg_km6 hn hn1_12 hr1_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1128 rfl (le_of_ble rfl) s_M8_rim_p_1046) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1086) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km5 hn hn1_18 hr1_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1069 rfl (le_of_ble rfl) s_M8_rim_p_1086)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046) (fg_km3 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1011)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1128 rfl (le_of_ble rfl) s_M8_rim_p_1046) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027) (fg_km4 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km6 hn hn0_14 hr0_14 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1115 rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1061)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027) (fg_km4 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km5 hn hn1_18 hr0_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1128 rfl (le_of_ble rfl) s_M8_rim_p_1046) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1046)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1111) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1027)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1137 : FcLB (evalCNF [[1, 8], [9, 18], [11, 12], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1136

theorem s_M8_rim_p_1138 : FcLB (evalCNF [[1, 8], [9, 18], [11, 12], [11, 15], [0, 14, 15], [8, 9, 17], [12, 13, 17], [7, 13, 14, 18]]) 16 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1137

theorem s_M8_rim_p_1139 : FcLB (evalCNF [[10, 18], [11, 12], [12, 13], [10, 11, 15]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1140 : FcLB (evalCNF [[10, 18], [14, 15], [14, 18], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1141 : FcLB (evalCNF [[10, 18], [14, 15], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1142 : FcLB (evalCNF [[10, 18], [14, 15], [10, 11, 15], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1140 s_M8_rim_p_1141

theorem s_M8_rim_p_1143 : FcLB (evalCNF [[11, 12], [12, 13], [14, 15], [10, 11, 15]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1144 : FcLB (evalCNF [[10, 18], [11, 12], [12, 13], [13, 14, 18]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1145 : FcLB (evalCNF [[10, 18], [11, 12], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1146 : FcLB (evalCNF [[11, 12], [14, 15], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1147 : FcLB (evalCNF [[10, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_61

theorem s_M8_rim_p_1148 : FcLB (evalCNF [[11], [10, 18]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1147

theorem s_M8_rim_p_1149 : FcLB (evalCNF [[10, 18], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1148

theorem s_M8_rim_p_1150 : FcLB (evalCNF [[15], [10, 18], [11, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1149

theorem s_M8_rim_p_1151 : FcLB (evalCNF [[11], [14, 15]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1017

theorem s_M8_rim_p_1152 : FcLB (evalCNF [[11, 12], [14, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1151

theorem s_M8_rim_p_1153 : FcLB (evalCNF [[10], [11, 12], [14, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1152

theorem s_M8_rim_p_1154 : FcLB (evalCNF [[10], [15], [11, 12]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_540

theorem s_M8_rim_p_1155 : FcLB (evalCNF [[10, 18], [11, 12], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1145 s_M8_rim_p_1146 s_M8_rim_p_1150 s_M8_rim_p_1153 s_M8_rim_p_1154

theorem s_M8_rim_p_1156 : FcLB (evalCNF [[11, 12], [12, 13], [14, 15], [13, 14, 18]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1157 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1158 : FcLB (evalCNF [[10], [11, 12], [12, 13], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1157

theorem s_M8_rim_p_1159 : FcLB (evalCNF [[10, 18], [11, 12], [12, 13], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1160 : FcLB (evalCNF [[15], [10, 18], [11, 12], [12, 13], [13, 18]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1159

theorem s_M8_rim_p_1161 : FcLB (evalCNF [[10, 18], [14, 15], [14, 18], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1162 : FcLB (evalCNF [[12], [10, 18], [14, 15], [14, 18], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1161

theorem s_M8_rim_p_1163 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1164 : FcLB (evalCNF [[18], [11, 12], [11, 15], [12, 13], [14, 15]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1163

theorem s_M8_rim_p_1165 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1166 : FcLB (evalCNF [[14], [10, 11], [10, 18], [11, 12], [12, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1165

theorem s_M8_rim_p_1167 : FcLB (evalCNF [[12, 13], [14, 15], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1168 : FcLB (evalCNF [[10, 18], [14, 15], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1169 : FcLB (evalCNF [[12, 13]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_87

theorem s_M8_rim_p_1170 : FcLB (evalCNF [[14], [12, 13]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1169

theorem s_M8_rim_p_1171 : FcLB (evalCNF [[12, 13], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1170

theorem s_M8_rim_p_1172 : FcLB (evalCNF [[18], [12, 13], [14, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1171

theorem s_M8_rim_p_1173 : FcLB (evalCNF [[14], [10, 18]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1147

theorem s_M8_rim_p_1174 : FcLB (evalCNF [[10, 18], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1173

theorem s_M8_rim_p_1175 : FcLB (evalCNF [[13], [10, 18], [14, 15]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1174

theorem s_M8_rim_p_1176 : FcLB (evalCNF [[13], [18], [14, 15]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1018

theorem s_M8_rim_p_1177 : FcLB (evalCNF [[10, 18], [12, 13], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1167 s_M8_rim_p_1168 s_M8_rim_p_1172 s_M8_rim_p_1175 s_M8_rim_p_1176

theorem s_M8_rim_p_1178 : FcLB (evalCNF [[10, 15], [10, 18], [14, 15], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1179 : FcLB (evalCNF [[12], [10, 15], [10, 18], [14, 15], [13, 14, 18]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1178

theorem s_M8_rim_p_1180 : FcLB (evalCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
  have hn : isNormCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 10 false = [[18], [11, 12], [11, 15], [12, 13], [14, 15]] := rfl
  have hn0_10 : isNormCNF [[18], [11, 12], [11, 15], [12, 13], [14, 15]] = true := rfl
  have hr1_10 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 10 true = [[11, 12], [12, 13], [14, 15], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [12, 13], [14, 15], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 11 false = [[12], [10, 15], [10, 18], [14, 15], [13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[12], [10, 15], [10, 18], [14, 15], [13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 11 true = [[10, 18], [12, 13], [14, 15], [13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[10, 18], [12, 13], [14, 15], [13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 12 false = [[11], [13], [10, 18], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 18], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 12 true = [[10, 18], [14, 15], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[10, 18], [14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 13 false = [[12], [10, 18], [14, 15], [14, 18], [10, 11, 15]] := rfl
  have hn0_13 : isNormCNF [[12], [10, 18], [14, 15], [14, 18], [10, 11, 15]] = true := rfl
  have hr1_13 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 13 true = [[10, 18], [11, 12], [14, 15], [10, 11, 15]] := rfl
  have hn1_13 : isNormCNF [[10, 18], [11, 12], [14, 15], [10, 11, 15]] = true := rfl
  have hr0_14 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 14 false = [[15], [10, 18], [11, 12], [12, 13], [13, 18]] := rfl
  have hn0_14 : isNormCNF [[15], [10, 18], [11, 12], [12, 13], [13, 18]] = true := rfl
  have hr1_14 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 14 true = [[10, 18], [11, 12], [12, 13], [10, 11, 15]] := rfl
  have hn1_14 : isNormCNF [[10, 18], [11, 12], [12, 13], [10, 11, 15]] = true := rfl
  have hr0_15 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 15 false = [[14], [10, 11], [10, 18], [11, 12], [12, 13]] := rfl
  have hr1_15 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 15 true = [[10, 18], [11, 12], [12, 13], [13, 14, 18]] := rfl
  have hr0_18 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 18 false = [[10], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn0_18 : isNormCNF [[10], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr1_18 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 18 true = [[11, 12], [12, 13], [14, 15], [10, 11, 15]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [12, 13], [14, 15], [10, 11, 15]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14, 15, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1164) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1164) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1164) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1142) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1164) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1164) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1179) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1142) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1177) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1142)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1162) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1155) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1162) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1155)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1162) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1155) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1142) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1142)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1142) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1142)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1142) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1142)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1181 : FcLB (evalCNF [[11, 15], [13, 14], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1182 : FcLB (evalCNF [[11, 15]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_298

theorem s_M8_rim_p_1183 : FcLB (evalCNF [[14], [11, 15]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1182

theorem s_M8_rim_p_1184 : FcLB (evalCNF [[12], [14], [11, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1183

theorem s_M8_rim_p_1185 : FcLB (evalCNF [[14, 15]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_298

theorem s_M8_rim_p_1186 : FcLB (evalCNF [[11], [14, 15]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1185

theorem s_M8_rim_p_1187 : FcLB (evalCNF [[11], [13], [14, 15]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1186

theorem s_M8_rim_p_1188 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
  have hn : isNormCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 11 false = [[12], [15], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [15], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 11 true = [[12, 13], [13, 14], [14, 15]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [13, 14], [14, 15]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 12 false = [[11], [13], [14, 15]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [14, 15]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 12 true = [[11, 15], [13, 14], [14, 15]] := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 13 false = [[12], [14], [11, 15]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [11, 15]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 13 true = [[11, 12], [11, 15], [14, 15]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [11, 15], [14, 15]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 14 false = [[13], [15], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 14 true = [[11, 12], [11, 15], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [11, 15], [12, 13]] = true := rfl
  have hr0_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 false = [[11], [14], [12, 13]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 true = [[11, 12], [12, 13], [13, 14]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1187 rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1184 rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1020 rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1021 rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1187 rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1187 rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1187 rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1184 rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1021 rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1021 rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1189 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1188

theorem s_M8_rim_p_1190 : FcLB (evalCNF [[11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1189

theorem s_M8_rim_p_1191 : FcLB (evalCNF [[11, 12], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1180 s_M8_rim_p_1190

theorem s_M8_rim_p_1192 : FcLB (evalCNF [[8], [11, 12], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1191

theorem s_M8_rim_p_1193 : FcLB (evalCNF [[8, 9], [11, 12], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1191

theorem s_M8_rim_p_1194 : FcLB (evalCNF [[1, 8], [8, 9], [11, 12], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 14 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1192 s_M8_rim_p_1193

theorem s_M8_rim_p_1195 : FcLB (evalCNF [[1, 8], [8, 9], [11, 12], [12, 13], [14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1194

theorem s_M8_rim_p_1196 : FcLB (evalCNF [[1, 8], [8, 9], [11, 12], [12, 13], [0, 14, 15], [9, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 16 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1195

theorem s_M8_rim_p_1197 : FcLB (evalCNF [[11, 12], [13, 14], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1198 : FcLB (evalCNF [[8, 17], [11, 12], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1199 : FcLB (evalCNF [[11, 12], [13, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_356

theorem s_M8_rim_p_1200 : FcLB (evalCNF [[17], [11, 12], [13, 14]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1199

theorem s_M8_rim_p_1201 : FcLB (evalCNF [[8, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_346

theorem s_M8_rim_p_1202 : FcLB (evalCNF [[13], [8, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1201

theorem s_M8_rim_p_1203 : FcLB (evalCNF [[8, 17], [11, 12], [13, 14], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1197 s_M8_rim_p_1198 s_M8_rim_p_1200 s_M8_rim_p_1202 s_M8_rim_p_909

theorem s_M8_rim_p_1204 : FcLB (evalCNF [[8, 17], [11, 12], [13, 14], [14, 15], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1203

theorem s_M8_rim_p_1205 : FcLB (evalCNF [[11, 12], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1204

theorem s_M8_rim_p_1206 : FcLB (evalCNF [[1, 8], [11, 12], [13, 14], [14, 15], [8, 9, 17], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1205

theorem s_M8_rim_p_1207 : FcLB (evalCNF [[1, 8], [9, 10], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1208 : FcLB (evalCNF [[9, 10], [12, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1209 : FcLB (evalCNF [[1, 8], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1117

theorem s_M8_rim_p_1210 : FcLB (evalCNF [[17], [1, 8], [9, 10]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1209

theorem s_M8_rim_p_1211 : FcLB (evalCNF [[9], [12, 17]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_476

theorem s_M8_rim_p_1212 : FcLB (evalCNF [[9, 10], [12, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1211

theorem s_M8_rim_p_1213 : FcLB (evalCNF [[8], [9, 10], [12, 17]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1212

theorem s_M8_rim_p_1214 : FcLB (evalCNF [[8], [17], [9, 10]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_503

theorem s_M8_rim_p_1215 : FcLB (evalCNF [[1, 8], [9, 10], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1207 s_M8_rim_p_1208 s_M8_rim_p_1210 s_M8_rim_p_1213 s_M8_rim_p_1214

theorem s_M8_rim_p_1216 : FcLB (evalCNF [[1, 8], [9, 10], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1215

theorem s_M8_rim_p_1217 : FcLB (evalCNF [[1, 8], [9, 10], [13, 14], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1216

theorem s_M8_rim_p_1218 : FcLB (evalCNF [[9, 10], [13, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1219 : FcLB (evalCNF [[9, 10], [13, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1120

theorem s_M8_rim_p_1220 : FcLB (evalCNF [[8], [9, 10], [13, 17]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1219

theorem s_M8_rim_p_1221 : FcLB (evalCNF [[1, 8], [9, 10], [13, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1207 s_M8_rim_p_1218 s_M8_rim_p_1210 s_M8_rim_p_1220 s_M8_rim_p_1214

theorem s_M8_rim_p_1222 : FcLB (evalCNF [[1, 8], [9, 10], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1221

theorem s_M8_rim_p_1223 : FcLB (evalCNF [[1, 8], [9, 10], [11, 12], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1222

theorem s_M8_rim_p_1224 : FcLB (evalCNF [[13], [1, 8], [9, 10], [8, 9, 17]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1207

theorem s_M8_rim_p_1225 : FcLB (evalCNF [[1, 8], [9, 10], [13, 14], [8, 9, 17]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1224

theorem s_M8_rim_p_1226 : FcLB (evalCNF [[12], [1, 8], [9, 10], [13, 14], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1225

theorem s_M8_rim_p_1227 : FcLB (evalCNF [[11], [1, 8], [9, 10], [8, 9, 17]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1207

theorem s_M8_rim_p_1228 : FcLB (evalCNF [[1, 8], [9, 10], [11, 12], [8, 9, 17]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1227

theorem s_M8_rim_p_1229 : FcLB (evalCNF [[13], [1, 8], [9, 10], [11, 12], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1228

theorem s_M8_rim_p_1230 : FcLB (evalCNF [[1, 8], [9, 10], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1231 : FcLB (evalCNF [[12], [1, 8], [9, 10], [8, 9, 17]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1230

theorem s_M8_rim_p_1232 : FcLB (evalCNF [[12], [13], [1, 8], [9, 10], [8, 9, 17]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1231

theorem s_M8_rim_p_1233 : FcLB (evalCNF [[1, 8], [9, 10], [11, 12], [13, 14], [8, 9, 17], [12, 13, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1217 s_M8_rim_p_1223 s_M8_rim_p_1226 s_M8_rim_p_1229 s_M8_rim_p_1232

theorem s_M8_rim_p_1234 : FcLB (evalCNF [[9], [11, 12], [11, 15], [13, 14], [14, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1108

theorem s_M8_rim_p_1235 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1236 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]]) 7 :=
  have hn : isNormCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 9 false = [[10], [17], [11, 12]] := rfl
  have hn0_9 : isNormCNF [[10], [17], [11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 9 true = [[10, 11], [11, 12], [12, 17]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 10 false = [[9], [11], [12, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [12, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 17]] 10 true = [[9, 17], [11, 12], [12, 17]] := rfl
  have hn1_10 : isNormCNF [[9, 17], [11, 12], [12, 17]] = true := rfl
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
  cnf_first_gate (vs := [9, 10, 11, 12, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_869 rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_868)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_869 rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_868)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_869 rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_868)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_869 rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1235) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_868) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_868)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_870 rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_840)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_579 rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_870 rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1235) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_840) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_840)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_579 rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_570)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_577 rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1235) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_572) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_572)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_579 rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1235) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_570) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_570)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_1237 : FcLB (evalCNF [[9, 10], [9, 17], [10, 11], [11, 12], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1236

theorem s_M8_rim_p_1238 : FcLB (evalCNF [[14], [9, 10], [9, 17], [10, 11], [11, 12], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1237

theorem s_M8_rim_p_1239 : FcLB (evalCNF [[9, 17], [11, 12], [13, 14], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1197 s_M8_rim_p_904 s_M8_rim_p_1200 s_M8_rim_p_908 s_M8_rim_p_909

theorem s_M8_rim_p_1240 : FcLB (evalCNF [[9, 17], [11, 12], [13, 14], [14, 15], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1239

theorem s_M8_rim_p_1241 : FcLB (evalCNF [[9, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_190

theorem s_M8_rim_p_1242 : FcLB (evalCNF [[13], [9, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1241

theorem s_M8_rim_p_1243 : FcLB (evalCNF [[11, 12], [13, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_331

theorem s_M8_rim_p_1244 : FcLB (evalCNF [[17], [11, 12], [13, 14]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1243

theorem s_M8_rim_p_1245 : FcLB (evalCNF [[13], [17], [11, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_834

theorem s_M8_rim_p_1246 : FcLB (evalCNF [[9, 17], [11, 12], [13, 14], [12, 13, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_904 s_M8_rim_p_1197 s_M8_rim_p_1242 s_M8_rim_p_1244 s_M8_rim_p_1245

theorem s_M8_rim_p_1247 : FcLB (evalCNF [[9, 10], [9, 17], [11, 12], [13, 14], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1246

theorem s_M8_rim_p_1248 : FcLB (evalCNF [[9, 17], [13, 14], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_1249 : FcLB (evalCNF [[11, 12], [13, 14], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
