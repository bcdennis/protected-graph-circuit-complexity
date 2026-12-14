import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c6
import FcKernel.Certs.K5_p_c7

namespace FcKernel.Certs

theorem s_K5_p_2000 : FcLB (evalCNF [[9], [4, 13], [7, 12]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1999

theorem s_K5_p_2001 : FcLB (evalCNF [[1], [7, 12]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_262

theorem s_K5_p_2002 : FcLB (evalCNF [[1, 9], [7, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2001

theorem s_K5_p_2003 : FcLB (evalCNF [[13], [1, 9], [7, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2002

theorem s_K5_p_2004 : FcLB (evalCNF [[9], [13], [7, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_346

theorem s_K5_p_2005 : FcLB (evalCNF [[1, 9], [4, 13], [7, 12], [9, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_1994 s_K5_p_1995 s_K5_p_2000 s_K5_p_2003 s_K5_p_2004

theorem s_K5_p_2006 : FcLB (evalCNF [[0, 7], [1, 9], [4, 13], [7, 12], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2005

theorem s_K5_p_2007 : FcLB (evalCNF [[1, 9], [9, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2008 : FcLB (evalCNF [[7], [1, 9], [9, 13], [13, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2007

theorem s_K5_p_2009 : FcLB (evalCNF [[1, 9], [7, 14], [9, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2010 : FcLB (evalCNF [[0, 7], [1, 9], [7, 14], [9, 13], [13, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2008 s_K5_p_2009

theorem s_K5_p_2011 : FcLB (evalCNF [[0, 7], [1, 9], [7, 14], [9, 13], [4, 13, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2010

theorem s_K5_p_2012 : FcLB (evalCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]]) 10 :=
  have hn : isNormCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 0 false = [[7], [1, 9], [4, 13, 14], [9, 12, 13]] := rfl
  have hn0_0 : isNormCNF [[7], [1, 9], [4, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 0 true = [[1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] := rfl
  have hr0_1 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 1 false = [[9], [0, 7], [4, 13, 14], [7, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[9], [0, 7], [4, 13, 14], [7, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 1 true = [[0, 7], [4, 13, 14], [7, 12, 14], [9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [4, 13, 14], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 4 false = [[0, 7], [1, 9], [13, 14], [7, 12, 14], [9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[0, 7], [1, 9], [13, 14], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 4 true = [[0, 7], [1, 9], [7, 12, 14], [9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [1, 9], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 7 false = [[0], [1, 9], [12, 14], [4, 13, 14], [9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[0], [1, 9], [12, 14], [4, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 7 true = [[1, 9], [4, 13, 14], [9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [4, 13, 14], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 9 false = [[1], [0, 7], [12, 13], [4, 13, 14], [7, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[1], [0, 7], [12, 13], [4, 13, 14], [7, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 9 true = [[0, 7], [4, 13, 14], [7, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [4, 13, 14], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 12 false = [[0, 7], [1, 9], [7, 14], [9, 13], [4, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 7], [1, 9], [7, 14], [9, 13], [4, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 12 true = [[0, 7], [1, 9], [4, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 7], [1, 9], [4, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 13 false = [[0, 7], [1, 9], [4, 14], [9, 12], [7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 7], [1, 9], [4, 14], [9, 12], [7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 13 true = [[0, 7], [1, 9], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 7], [1, 9], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 14 false = [[0, 7], [1, 9], [4, 13], [7, 12], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 7], [1, 9], [4, 13], [7, 12], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] 14 true = [[0, 7], [1, 9], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 7], [1, 9], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 7, 9, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1966) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1966) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1968) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1966) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1966) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1968) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1966) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1971) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1968) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1966) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1966) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1968) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1966) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1966) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1968) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1966) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1966) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1968) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1968)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1966) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1966) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1968) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1968)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1974) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1974) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1975) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1975)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1974) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1974) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1975) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1975)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1974) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1977) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1975) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_1975)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1974) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1974) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1975) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1975)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1974) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1974) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1975) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1975)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1974) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1974) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1975) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1975)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1979) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1979) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1980) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1979) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1979) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1980) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1979) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1979) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1980) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1979) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_1979) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1980) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1993)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1979) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_1979) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1980) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2006)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1971) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1971) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1977) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1971)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1971) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1971) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2011) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1971)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1971) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1971) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1993) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1971)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1971) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1971) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2006) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1971)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1977) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1977) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2011) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1977)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1977) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1977) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1993) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1977)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1977) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1977) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2006) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1977)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2011) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2011) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1993) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2011)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2011) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2011) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2006) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2011)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1993) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1993) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2006) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1993)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2013 : FcLB (evalCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2012

theorem s_K5_p_2014 : FcLB (evalCNF [[1, 9, 11], [7, 12, 14], [9, 12, 13], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1782

theorem s_K5_p_2015 : FcLB (evalCNF [[0, 7], [1, 9, 11], [7, 12, 14], [9, 12, 13], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2014

theorem s_K5_p_2016 : FcLB (evalCNF [[1, 9, 11], [7, 12, 14], [11, 13, 14], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1795

theorem s_K5_p_2017 : FcLB (evalCNF [[0, 7], [1, 9, 11], [7, 12, 14], [11, 13, 14], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2016

theorem s_K5_p_2018 : FcLB (evalCNF [[7, 14], [9, 11], [9, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9

theorem s_K5_p_2019 : FcLB (evalCNF [[0, 7], [7, 14], [9, 11], [9, 13], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_29 s_K5_p_2018

theorem s_K5_p_2020 : FcLB (evalCNF [[0, 7], [7, 14], [9, 11], [9, 13], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2019

theorem s_K5_p_2021 : FcLB (evalCNF [[0, 7], [7, 14], [9, 11], [2, 9, 13], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2020

theorem s_K5_p_2022 : FcLB (evalCNF [[0, 7], [7, 14], [1, 9, 11], [2, 9, 13], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2021

theorem s_K5_p_2023 : FcLB (evalCNF [[9, 11], [9, 12], [11, 14], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2024 : FcLB (evalCNF [[0, 7], [9, 11], [9, 12], [11, 14], [7, 12, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_371 s_K5_p_2023

theorem s_K5_p_2025 : FcLB (evalCNF [[7], [9, 12], [11, 14]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1056

theorem s_K5_p_2026 : FcLB (evalCNF [[0, 7], [9, 12], [11, 14], [7, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_372 s_K5_p_1852 s_K5_p_2025 s_K5_p_1858 s_K5_p_1859

theorem s_K5_p_2027 : FcLB (evalCNF [[0, 7], [9, 12], [11, 14], [1, 9, 11], [7, 12, 14]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2024 s_K5_p_2026

theorem s_K5_p_2028 : FcLB (evalCNF [[0, 7], [9, 12], [1, 9, 11], [4, 11, 14], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2027

theorem s_K5_p_2029 : FcLB (evalCNF [[0, 7], [1, 9, 11], [2, 9, 12], [4, 11, 14], [7, 12, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2028

theorem s_K5_p_2030 : FcLB (evalCNF [[7, 12], [9, 11], [11, 13], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_240

theorem s_K5_p_2031 : FcLB (evalCNF [[0, 7], [7, 12], [9, 11], [11, 13], [9, 12, 13]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_949 s_K5_p_2030

theorem s_K5_p_2032 : FcLB (evalCNF [[0, 7], [7, 12], [9, 11], [4, 11, 13], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2031

theorem s_K5_p_2033 : FcLB (evalCNF [[0, 7], [7, 12], [9, 11], [4, 11, 13], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2032

theorem s_K5_p_2034 : FcLB (evalCNF [[0, 7], [7, 12], [1, 9, 11], [4, 11, 13], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2033

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2035 : FcLB (evalCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]]) 13 :=
  have hn : isNormCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 0 false = [[7], [1, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[7], [1, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 0 true = [[1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 1 false = [[0, 7], [9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 7], [9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 1 true = [[0, 7], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 2 false = [[0, 7], [1, 9, 11], [7, 12, 14], [9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 7], [1, 9, 11], [7, 12, 14], [9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 2 true = [[0, 7], [1, 9, 11], [7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [1, 9, 11], [7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 4 false = [[0, 7], [1, 9, 11], [7, 12, 14], [11, 13, 14], [2, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[0, 7], [1, 9, 11], [7, 12, 14], [11, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 4 true = [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 7 false = [[0], [12, 14], [1, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0], [12, 14], [1, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 7 true = [[1, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 9 false = [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 9 true = [[0, 7], [7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 11 false = [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [2, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 11 true = [[0, 7], [7, 12, 14], [2, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [7, 12, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 12 false = [[0, 7], [7, 14], [1, 9, 11], [2, 9, 13], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 7], [7, 14], [1, 9, 11], [2, 9, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 12 true = [[0, 7], [1, 9, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 7], [1, 9, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 13 false = [[0, 7], [1, 9, 11], [2, 9, 12], [4, 11, 14], [7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 7], [1, 9, 11], [2, 9, 12], [4, 11, 14], [7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 13 true = [[0, 7], [1, 9, 11], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 7], [1, 9, 11], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 14 false = [[0, 7], [7, 12], [1, 9, 11], [4, 11, 13], [2, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 7], [7, 12], [1, 9, 11], [4, 11, 13], [2, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] 14 true = [[0, 7], [1, 9, 11], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 7], [1, 9, 11], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 7, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1953) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1953)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1953) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1953)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1953) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1953)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1956) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1953) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1953)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1953) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1953)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1953) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1953)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1953) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1953)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1953) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1953)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1951) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1953) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1953)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1962) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1962) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1962) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1962) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1963)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1962) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1962) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1962) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1962)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1957) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1962) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1962)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2015) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2015) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2017) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2015)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2015) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2015) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1956) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2015)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2015) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2015) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1963) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1963)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2015) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2015) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2013) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2015)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2015) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2015) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2022)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2015) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2015) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2029) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2029)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2015) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2015) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2015)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2017) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2017) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1956) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2017)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2017) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2017) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1963) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2017)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2017) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2017) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2013) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2017) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2017) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2017)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2017) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2017) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2029) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2029)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2017) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2017) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2034)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1956) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1956) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1963) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1956)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1956) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1956) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2013) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1956)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1956) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1956) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1956)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1956) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1956) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2029) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1956)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1956) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1956) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1956)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1963) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1963) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2013) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1963)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1963) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1963) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1963)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1963) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1963) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2029) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1963)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1963) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1963) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1963)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2013) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2013) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2013) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2013) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2029) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2013) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2013) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2013)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2029) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2022)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2022)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2029) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2029) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2029)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2036 : FcLB (evalCNF [[0, 7], [9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1779

theorem s_K5_p_2037 : FcLB (evalCNF [[4, 13, 14], [9, 12, 13], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1967

theorem s_K5_p_2038 : FcLB (evalCNF [[0, 7], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2037

theorem s_K5_p_2039 : FcLB (evalCNF [[1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1779

theorem s_K5_p_2040 : FcLB (evalCNF [[13, 14], [1, 9, 10], [9, 12, 13], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1594

theorem s_K5_p_2041 : FcLB (evalCNF [[0, 7], [13, 14], [1, 9, 10], [9, 12, 13], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2040

theorem s_K5_p_2042 : FcLB (evalCNF [[1, 9, 10], [7, 10, 12], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_739

theorem s_K5_p_2043 : FcLB (evalCNF [[1, 9, 10], [9, 12, 13], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2042

theorem s_K5_p_2044 : FcLB (evalCNF [[0, 7], [1, 9, 10], [9, 12, 13], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2043

theorem s_K5_p_2045 : FcLB (evalCNF [[1, 9, 10], [4, 13, 14], [9, 12, 13], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1084

theorem s_K5_p_2046 : FcLB (evalCNF [[0], [1, 9, 10], [4, 13, 14], [9, 12, 13], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2045

theorem s_K5_p_2047 : FcLB (evalCNF [[0, 7], [1, 10], [12, 13], [4, 13, 14], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1889

theorem s_K5_p_2048 : FcLB (evalCNF [[9, 10], [9, 13], [13, 14], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2049 : FcLB (evalCNF [[9, 10], [9, 13], [7, 10, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_41

theorem s_K5_p_2050 : FcLB (evalCNF [[9, 10], [9, 13], [4, 13, 14], [7, 10, 14]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2048 s_K5_p_2049

theorem s_K5_p_2051 : FcLB (evalCNF [[9, 13], [1, 9, 10], [4, 13, 14], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2050

theorem s_K5_p_2052 : FcLB (evalCNF [[0, 7], [9, 13], [1, 9, 10], [4, 13, 14], [7, 10, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2051

theorem s_K5_p_2053 : FcLB (evalCNF [[4, 14], [9, 10], [9, 12], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_744

theorem s_K5_p_2054 : FcLB (evalCNF [[0, 7], [9, 10], [9, 12], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_744

theorem s_K5_p_2055 : FcLB (evalCNF [[4, 14], [9, 10], [9, 12], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_733

theorem s_K5_p_2056 : FcLB (evalCNF [[0], [4, 14], [9, 10], [9, 12], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2055

theorem s_K5_p_2057 : FcLB (evalCNF [[0, 7], [4, 14], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2058 : FcLB (evalCNF [[0, 7], [4, 14], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2057

theorem s_K5_p_2059 : FcLB (evalCNF [[9], [0, 7], [4, 14], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1972

theorem s_K5_p_2060 : FcLB (evalCNF [[9], [0, 7], [4, 14], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2057

theorem s_K5_p_2061 : FcLB (evalCNF [[0, 7], [9, 10], [9, 12], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_743

theorem s_K5_p_2062 : FcLB (evalCNF [[4], [0, 7], [9, 10], [9, 12], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2061

theorem s_K5_p_2063 : FcLB (evalCNF [[0], [4, 14]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1984

theorem s_K5_p_2064 : FcLB (evalCNF [[0, 7], [4, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2063

theorem s_K5_p_2065 : FcLB (evalCNF [[12], [0, 7], [4, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2064

theorem s_K5_p_2066 : FcLB (evalCNF [[10], [12], [0, 7], [4, 14]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2065

theorem s_K5_p_2067 : FcLB (evalCNF [[0], [4, 14], [9, 12]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1986

theorem s_K5_p_2068 : FcLB (evalCNF [[0, 7], [4, 14], [9, 12]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2067

theorem s_K5_p_2069 : FcLB (evalCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]]) 9 :=
  have hn : isNormCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] 0 false = [[7], [4, 14], [9, 10], [9, 12]] := rfl
  have hn0_0 : isNormCNF [[7], [4, 14], [9, 10], [9, 12]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] 0 true = [[4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] := rfl
  have hr0_4 : restrictCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] 4 false = [[14], [0, 7], [9, 10], [9, 12]] := rfl
  have hn0_4 : isNormCNF [[14], [0, 7], [9, 10], [9, 12]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] 4 true = [[0, 7], [9, 10], [9, 12], [7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [9, 10], [9, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] 7 false = [[0], [4, 14], [9, 10], [9, 12], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[0], [4, 14], [9, 10], [9, 12], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] 7 true = [[4, 14], [9, 10], [9, 12]] := rfl
  have hn1_7 : isNormCNF [[4, 14], [9, 10], [9, 12]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] 9 false = [[10], [12], [0, 7], [4, 14]] := rfl
  have hn0_9 : isNormCNF [[10], [12], [0, 7], [4, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] 9 true = [[0, 7], [4, 14], [7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [4, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] 10 false = [[9], [0, 7], [4, 14], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [0, 7], [4, 14], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] 10 true = [[0, 7], [4, 14], [9, 12]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [4, 14], [9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] 12 false = [[9], [0, 7], [4, 14], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[9], [0, 7], [4, 14], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] 12 true = [[0, 7], [4, 14], [9, 10]] := rfl
  have hn1_12 : isNormCNF [[0, 7], [4, 14], [9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] 14 false = [[4], [0, 7], [9, 10], [9, 12], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[4], [0, 7], [9, 10], [9, 12], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7], [4, 14], [9, 10], [9, 12], [7, 10, 12, 14]] 14 true = [[0, 7], [9, 10], [9, 12]] := rfl
  have hn1_14 : isNormCNF [[0, 7], [9, 10], [9, 12]] = true := rfl
  cnf_first_gate (vs := [0, 4, 7, 9, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2053) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2054) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2053) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2053)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2056) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2056) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2053) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_2053)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2053) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2058) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2053) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2053)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2059) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2053) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2053) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2053)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2060) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2053) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2053) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2053)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2062) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2053) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2053) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2053)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2056) (fg_km3 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2054) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2054) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2054)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2054) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2058) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2054) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2054)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2059) (fg_km3 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2054) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2054) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2054)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2060) (fg_km3 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2054) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2054) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2054)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2062) (fg_km4 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2062) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2054) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_2054)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2056) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2056) (fg_km3 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2056) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2058)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2056) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2056) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2059) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2056) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2056) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2060) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2056) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2056) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2062) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2056)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2059) (fg_km5 hn hn1_10 hr0_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2066 rfl (le_of_ble rfl) s_K5_p_2058) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2058) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2058)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2060) (fg_km5 hn hn1_12 hr0_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2066 rfl (le_of_ble rfl) s_K5_p_2058) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2058) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2058)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2062) (fg_km4 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2062) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2058) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2058)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2059) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2059) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2060) (fg_km5 hn hn1_12 hr1_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2068 rfl (le_of_ble rfl) s_K5_p_2059)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2059) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2059) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2062) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2062)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2060) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2060) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2062) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2062)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2070 : FcLB (evalCNF [[0, 7], [4, 14], [9, 12], [1, 9, 10], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2069

theorem s_K5_p_2071 : FcLB (evalCNF [[4, 13], [1, 9, 10], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1964

theorem s_K5_p_2072 : FcLB (evalCNF [[7], [4, 13], [1, 9, 10], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2071

theorem s_K5_p_2073 : FcLB (evalCNF [[4, 13], [9, 10], [7, 10, 12], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_739

theorem s_K5_p_2074 : FcLB (evalCNF [[4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2073

theorem s_K5_p_2075 : FcLB (evalCNF [[4, 13], [9, 10], [10, 12], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_738

theorem s_K5_p_2076 : FcLB (evalCNF [[4, 13], [10, 12], [1, 9, 10], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2075

theorem s_K5_p_2077 : FcLB (evalCNF [[0], [4, 13], [10, 12], [1, 9, 10], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2076

theorem s_K5_p_2078 : FcLB (evalCNF [[0, 7], [4, 13], [9, 10], [7, 10, 12], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2073

theorem s_K5_p_2079 : FcLB (evalCNF [[0, 7], [4, 13], [7, 10, 12], [9, 12, 13]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2080 : FcLB (evalCNF [[1, 10], [12, 13], [7, 10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2081 : FcLB (evalCNF [[0, 7], [12, 13], [7, 10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2082 : FcLB (evalCNF [[1, 10], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1563

theorem s_K5_p_2083 : FcLB (evalCNF [[7], [1, 10], [12, 13]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2082

theorem s_K5_p_2084 : FcLB (evalCNF [[0, 7], [12, 13]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1566

theorem s_K5_p_2085 : FcLB (evalCNF [[10], [0, 7], [12, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2084

theorem s_K5_p_2086 : FcLB (evalCNF [[7], [10], [12, 13]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_483

theorem s_K5_p_2087 : FcLB (evalCNF [[0, 7], [1, 10], [12, 13], [7, 10, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_2080 s_K5_p_2081 s_K5_p_2083 s_K5_p_2085 s_K5_p_2086

theorem s_K5_p_2088 : FcLB (evalCNF [[0, 7], [1, 10], [4, 13], [12, 13], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2087

theorem s_K5_p_2089 : FcLB (evalCNF [[0, 7], [1, 9, 10], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1876

theorem s_K5_p_2090 : FcLB (evalCNF [[13], [0, 7], [1, 9, 10], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2089

theorem s_K5_p_2091 : FcLB (evalCNF [[0, 7], [1, 9, 10], [7, 10, 12], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2042

theorem s_K5_p_2092 : FcLB (evalCNF [[9, 12], [1, 9, 10], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_743

theorem s_K5_p_2093 : FcLB (evalCNF [[0, 7], [9, 12], [1, 9, 10], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2092

theorem s_K5_p_2094 : FcLB (evalCNF [[4], [0, 7], [9, 12], [1, 9, 10], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2093

theorem s_K5_p_2095 : FcLB (evalCNF [[4, 13], [9, 10], [9, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2096 : FcLB (evalCNF [[7], [4, 13], [9, 10], [9, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2095

theorem s_K5_p_2097 : FcLB (evalCNF [[4, 13], [7, 10], [9, 10], [9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2098 : FcLB (evalCNF [[0, 7], [4, 13], [7, 10], [9, 10], [9, 13]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2096 s_K5_p_2097

theorem s_K5_p_2099 : FcLB (evalCNF [[0, 7], [4, 13], [7, 10], [9, 13], [1, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2098

theorem s_K5_p_2100 : FcLB (evalCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]]) 10 :=
  have hn : isNormCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 0 false = [[7], [4, 13], [1, 9, 10], [9, 12, 13]] := rfl
  have hn0_0 : isNormCNF [[7], [4, 13], [1, 9, 10], [9, 12, 13]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 0 true = [[4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] := rfl
  have hr0_1 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 1 false = [[0, 7], [4, 13], [9, 10], [7, 10, 12], [9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[0, 7], [4, 13], [9, 10], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 1 true = [[0, 7], [4, 13], [7, 10, 12], [9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [4, 13], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 4 false = [[13], [0, 7], [1, 9, 10], [7, 10, 12]] := rfl
  have hn0_4 : isNormCNF [[13], [0, 7], [1, 9, 10], [7, 10, 12]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 4 true = [[0, 7], [1, 9, 10], [7, 10, 12], [9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [1, 9, 10], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 7 false = [[0], [4, 13], [10, 12], [1, 9, 10], [9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[0], [4, 13], [10, 12], [1, 9, 10], [9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 7 true = [[4, 13], [1, 9, 10], [9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[4, 13], [1, 9, 10], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 9 false = [[0, 7], [1, 10], [4, 13], [12, 13], [7, 10, 12]] := rfl
  have hn0_9 : isNormCNF [[0, 7], [1, 10], [4, 13], [12, 13], [7, 10, 12]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 9 true = [[0, 7], [4, 13], [7, 10, 12]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [4, 13], [7, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 10 false = [[0, 7], [1, 9], [4, 13], [7, 12], [9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[0, 7], [1, 9], [4, 13], [7, 12], [9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 10 true = [[0, 7], [4, 13], [9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [4, 13], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 12 false = [[0, 7], [4, 13], [7, 10], [9, 13], [1, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[0, 7], [4, 13], [7, 10], [9, 13], [1, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 12 true = [[0, 7], [4, 13], [1, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[0, 7], [4, 13], [1, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 13 false = [[4], [0, 7], [9, 12], [1, 9, 10], [7, 10, 12]] := rfl
  have hn0_13 : isNormCNF [[4], [0, 7], [9, 12], [1, 9, 10], [7, 10, 12]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] 13 true = [[0, 7], [1, 9, 10], [7, 10, 12]] := rfl
  have hn1_13 : isNormCNF [[0, 7], [1, 9, 10], [7, 10, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 7, 9, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2072) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2072) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2074) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2072) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2072) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2074) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2072) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2077) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2074) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_2074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2072) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2072) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2074) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2072) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2072) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2074) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2072) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2072) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2074) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2072) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2072) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2074) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2074)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2078) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2078) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2079) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2079)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2078) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2078) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2079) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2079)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2078) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2078) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2079) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2078) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2078) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2079) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2078) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2078) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2079) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2079)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2078) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2078) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2079) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2079)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2090) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2090) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2091) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2091)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2090) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2090) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2091) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2091)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2090) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2090) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2091) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2091)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2090) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2090) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2091) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2091)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2090) (fg_km4 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2094) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2091) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_2091)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2077) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2077) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2077)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2077) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2077) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2006) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2077)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2077) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2077) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2099) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2077)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2077) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2077) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2094) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2077)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2006) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2099) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2088) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2094) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2088)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2006) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2006) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2099) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2006) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2006) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2094) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2006)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2099) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2099) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2094) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2099)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2101 : FcLB (evalCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]]) 12 :=
  have hn : isNormCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 0 false = [[7], [1, 9, 10], [4, 13, 14], [9, 12, 13]] := rfl
  have hn0_0 : isNormCNF [[7], [1, 9, 10], [4, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 0 true = [[1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 1 false = [[0, 7], [9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 7], [9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 1 true = [[0, 7], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 4 false = [[0, 7], [13, 14], [1, 9, 10], [9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 7], [13, 14], [1, 9, 10], [9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 4 true = [[0, 7], [1, 9, 10], [9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [1, 9, 10], [9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 7 false = [[0], [1, 9, 10], [4, 13, 14], [9, 12, 13], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[0], [1, 9, 10], [4, 13, 14], [9, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 7 true = [[1, 9, 10], [4, 13, 14], [9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 10], [4, 13, 14], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 9 false = [[0, 7], [1, 10], [12, 13], [4, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 7], [1, 10], [12, 13], [4, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 9 true = [[0, 7], [4, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [4, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 10 false = [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[0, 7], [1, 9], [4, 13, 14], [7, 12, 14], [9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 10 true = [[0, 7], [4, 13, 14], [9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [4, 13, 14], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 12 false = [[0, 7], [9, 13], [1, 9, 10], [4, 13, 14], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 7], [9, 13], [1, 9, 10], [4, 13, 14], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 12 true = [[0, 7], [1, 9, 10], [4, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 7], [1, 9, 10], [4, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 13 false = [[0, 7], [4, 14], [9, 12], [1, 9, 10], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 7], [4, 14], [9, 12], [1, 9, 10], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 13 true = [[0, 7], [1, 9, 10], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 7], [1, 9, 10], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 14 false = [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [7, 10, 12, 14]] 14 true = [[0, 7], [1, 9, 10], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 7], [1, 9, 10], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 7, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2036) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2038) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2039) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2041) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2044) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2039) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2039) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_2039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2039) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2039) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2039) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2039) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2052) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2039) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2039) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2039) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2039) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2039) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2039) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2039)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2036) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2036) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2038) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2038)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2036) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2036) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2038) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2038)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2036) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2036) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2038) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2036) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2036) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2038) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2036) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2036) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2038) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2038)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2036) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2036) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2038) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2038)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2036) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2036) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2038) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2038)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2041) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2041) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2044) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2041) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2041) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2044) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2041) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2041) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2044) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2041) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2041) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2044) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2041) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2041) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2044) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2070)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2041) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2041) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2044) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2100)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2052) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2046) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2046)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2052) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2047) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2047)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2052) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2012) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2012)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2052) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2052) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2070)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2052) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2052) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2100)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2070) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2070)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2102 : FcLB (evalCNF [[0, 7], [1, 9, 10], [4, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2101

theorem s_K5_p_2103 : FcLB (evalCNF [[2, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1949

theorem s_K5_p_2104 : FcLB (evalCNF [[7], [2, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2103

theorem s_K5_p_2105 : FcLB (evalCNF [[2, 9, 13], [7, 10, 14], [9, 10, 11], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1783

theorem s_K5_p_2106 : FcLB (evalCNF [[2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2105

theorem s_K5_p_2107 : FcLB (evalCNF [[10, 14], [2, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1804

theorem s_K5_p_2108 : FcLB (evalCNF [[0], [10, 14], [2, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2107

theorem s_K5_p_2109 : FcLB (evalCNF [[0, 7], [2, 9, 13], [7, 10, 14], [9, 10, 11], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2105

theorem s_K5_p_2110 : FcLB (evalCNF [[9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1783

theorem s_K5_p_2111 : FcLB (evalCNF [[0, 7], [9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2110

theorem s_K5_p_2112 : FcLB (evalCNF [[10, 11], [4, 11, 14], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_628

theorem s_K5_p_2113 : FcLB (evalCNF [[1, 10, 11], [4, 11, 14], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2112

theorem s_K5_p_2114 : FcLB (evalCNF [[0, 7], [1, 10, 11], [4, 11, 14], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2113

theorem s_K5_p_2115 : FcLB (evalCNF [[0, 7], [1, 10, 11], [7, 10, 14], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2114

theorem s_K5_p_2116 : FcLB (evalCNF [[0, 7], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2115

theorem s_K5_p_2117 : FcLB (evalCNF [[2, 9, 13], [7, 10, 14], [11, 13, 14], [1, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1793

theorem s_K5_p_2118 : FcLB (evalCNF [[0, 7], [2, 9, 13], [7, 10, 14], [11, 13, 14], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2117

theorem s_K5_p_2119 : FcLB (evalCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1919

theorem s_K5_p_2120 : FcLB (evalCNF [[0, 7], [9, 10], [9, 13], [13, 14], [7, 10, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_163 s_K5_p_2048

theorem s_K5_p_2121 : FcLB (evalCNF [[7], [9, 10], [13, 14]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1040

theorem s_K5_p_2122 : FcLB (evalCNF [[0, 7], [9, 10], [13, 14], [7, 10, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_164 s_K5_p_1900 s_K5_p_2121 s_K5_p_1904 s_K5_p_1905

theorem s_K5_p_2123 : FcLB (evalCNF [[0, 7], [9, 10], [13, 14], [2, 9, 13], [7, 10, 14]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2120 s_K5_p_2122

theorem s_K5_p_2124 : FcLB (evalCNF [[0, 7], [9, 10], [2, 9, 13], [4, 13, 14], [7, 10, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2123

theorem s_K5_p_2125 : FcLB (evalCNF [[0, 7], [1, 9, 10], [2, 9, 13], [4, 13, 14], [7, 10, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2124

theorem s_K5_p_2126 : FcLB (evalCNF [[2, 9], [4, 11], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2127 : FcLB (evalCNF [[2, 9], [4, 11, 14], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2126

theorem s_K5_p_2128 : FcLB (evalCNF [[7], [2, 9], [4, 11, 14], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2127

theorem s_K5_p_2129 : FcLB (evalCNF [[4, 11, 14], [7, 10, 14], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_861

theorem s_K5_p_2130 : FcLB (evalCNF [[2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2129

theorem s_K5_p_2131 : FcLB (evalCNF [[10, 14], [4, 11, 14], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_78

theorem s_K5_p_2132 : FcLB (evalCNF [[2, 9], [10, 14], [4, 11, 14], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2131

theorem s_K5_p_2133 : FcLB (evalCNF [[0], [2, 9], [10, 14], [4, 11, 14], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2132

theorem s_K5_p_2134 : FcLB (evalCNF [[0, 7], [4, 11, 14], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2057

theorem s_K5_p_2135 : FcLB (evalCNF [[9], [0, 7], [4, 11, 14], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2134

theorem s_K5_p_2136 : FcLB (evalCNF [[0, 7], [4, 11, 14], [7, 10, 14], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2129

theorem s_K5_p_2137 : FcLB (evalCNF [[0, 7], [10, 11], [4, 11, 14], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2112

theorem s_K5_p_2138 : FcLB (evalCNF [[2], [0, 7], [10, 11], [4, 11, 14], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2137

theorem s_K5_p_2139 : FcLB (evalCNF [[2, 9], [11, 14], [7, 10, 14], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_861

theorem s_K5_p_2140 : FcLB (evalCNF [[0, 7], [2, 9], [11, 14], [7, 10, 14], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2139

theorem s_K5_p_2141 : FcLB (evalCNF [[0, 7], [2, 9], [7, 10, 14], [9, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2142 : FcLB (evalCNF [[4, 14], [9, 10], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2143 : FcLB (evalCNF [[0, 7], [9, 10], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2144 : FcLB (evalCNF [[4, 14], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1985

theorem s_K5_p_2145 : FcLB (evalCNF [[7], [4, 14], [9, 10]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2144

theorem s_K5_p_2146 : FcLB (evalCNF [[0], [9, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_46

theorem s_K5_p_2147 : FcLB (evalCNF [[0, 7], [9, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2146

theorem s_K5_p_2148 : FcLB (evalCNF [[14], [0, 7], [9, 10]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2147

theorem s_K5_p_2149 : FcLB (evalCNF [[7], [14], [9, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_107

theorem s_K5_p_2150 : FcLB (evalCNF [[0, 7], [4, 14], [9, 10], [7, 10, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_2142 s_K5_p_2143 s_K5_p_2145 s_K5_p_2148 s_K5_p_2149

theorem s_K5_p_2151 : FcLB (evalCNF [[0, 7], [2, 9], [4, 14], [9, 10], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2150

theorem s_K5_p_2152 : FcLB (evalCNF [[4, 11], [7, 10], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2153 : FcLB (evalCNF [[2, 9], [7, 10], [9, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2154 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_K5_p_2155 : FcLB (evalCNF [[4, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2154

theorem s_K5_p_2156 : FcLB (evalCNF [[7], [4, 11]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2155

theorem s_K5_p_2157 : FcLB (evalCNF [[4, 11], [7, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2156

theorem s_K5_p_2158 : FcLB (evalCNF [[9], [4, 11], [7, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2157

theorem s_K5_p_2159 : FcLB (evalCNF [[2], [7, 10]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_651

theorem s_K5_p_2160 : FcLB (evalCNF [[2, 9], [7, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2159

theorem s_K5_p_2161 : FcLB (evalCNF [[11], [2, 9], [7, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2160

theorem s_K5_p_2162 : FcLB (evalCNF [[11], [7, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_651

theorem s_K5_p_2163 : FcLB (evalCNF [[9], [11], [7, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2162

theorem s_K5_p_2164 : FcLB (evalCNF [[2, 9], [4, 11], [7, 10], [9, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_2152 s_K5_p_2153 s_K5_p_2158 s_K5_p_2161 s_K5_p_2163

theorem s_K5_p_2165 : FcLB (evalCNF [[0, 7], [2, 9], [4, 11], [7, 10], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2164

theorem s_K5_p_2166 : FcLB (evalCNF [[2, 9], [9, 11], [11, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2167 : FcLB (evalCNF [[7], [2, 9], [9, 11], [11, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2166

theorem s_K5_p_2168 : FcLB (evalCNF [[2, 9], [7, 14], [9, 11], [11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2169 : FcLB (evalCNF [[0, 7], [2, 9], [7, 14], [9, 11], [11, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2167 s_K5_p_2168

theorem s_K5_p_2170 : FcLB (evalCNF [[0, 7], [2, 9], [7, 14], [9, 11], [4, 11, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2169

theorem s_K5_p_2171 : FcLB (evalCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]]) 10 :=
  have hn : isNormCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 0 false = [[7], [2, 9], [4, 11, 14], [9, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[7], [2, 9], [4, 11, 14], [9, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 0 true = [[2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 2 false = [[9], [0, 7], [4, 11, 14], [7, 10, 14]] := rfl
  have hn0_2 : isNormCNF [[9], [0, 7], [4, 11, 14], [7, 10, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 2 true = [[0, 7], [4, 11, 14], [7, 10, 14], [9, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [4, 11, 14], [7, 10, 14], [9, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 4 false = [[0, 7], [2, 9], [11, 14], [7, 10, 14], [9, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 7], [2, 9], [11, 14], [7, 10, 14], [9, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 4 true = [[0, 7], [2, 9], [7, 10, 14], [9, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [2, 9], [7, 10, 14], [9, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 7 false = [[0], [2, 9], [10, 14], [4, 11, 14], [9, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[0], [2, 9], [10, 14], [4, 11, 14], [9, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 7 true = [[2, 9], [4, 11, 14], [9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[2, 9], [4, 11, 14], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 9 false = [[2], [0, 7], [10, 11], [4, 11, 14], [7, 10, 14]] := rfl
  have hn0_9 : isNormCNF [[2], [0, 7], [10, 11], [4, 11, 14], [7, 10, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 9 true = [[0, 7], [4, 11, 14], [7, 10, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [4, 11, 14], [7, 10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 10 false = [[0, 7], [2, 9], [7, 14], [9, 11], [4, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 7], [2, 9], [7, 14], [9, 11], [4, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 10 true = [[0, 7], [2, 9], [4, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [2, 9], [4, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 11 false = [[0, 7], [2, 9], [4, 14], [9, 10], [7, 10, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 7], [2, 9], [4, 14], [9, 10], [7, 10, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 11 true = [[0, 7], [2, 9], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [2, 9], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 14 false = [[0, 7], [2, 9], [4, 11], [7, 10], [9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 7], [2, 9], [4, 11], [7, 10], [9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] 14 true = [[0, 7], [2, 9], [9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 7], [2, 9], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 7, 9, 10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2128) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2128) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2130) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2128) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2128) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2130) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2128) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2133) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2130) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_2130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2128) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2128) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2130) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2128) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2128) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2130) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2128) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2128) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2130) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2128) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2128) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2130) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2130)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2135) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2135) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2136) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2135) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2135) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2136) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2135) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2138) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2136) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_2136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2135) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2135) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2136) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2135) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2135) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2136) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2135) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2135) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2136) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2136)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2140) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2140) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2141) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2140) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2140) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2141) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2140) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2140) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2141) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2140) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2140) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2141) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2140) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2140) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2141) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2165)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2133) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2133) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2138) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2133) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2133) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2170) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2133) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2133) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2151) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2133) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2133) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2165) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2133)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2138) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2138) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2170) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2138) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2138) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2151) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2138) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2138) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2165) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2138)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2170) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2170) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2151) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2170)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2170) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2170) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2165) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2170)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2151) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2151) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2165) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2151)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2172 : FcLB (evalCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2171

theorem s_K5_p_2173 : FcLB (evalCNF [[7], [9, 13], [11, 13], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_14

theorem s_K5_p_2174 : FcLB (evalCNF [[7, 10], [9, 13], [11, 13], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_14

theorem s_K5_p_2175 : FcLB (evalCNF [[0, 7], [7, 10], [9, 13], [11, 13], [9, 10, 11]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2173 s_K5_p_2174

theorem s_K5_p_2176 : FcLB (evalCNF [[0, 7], [7, 10], [9, 13], [4, 11, 13], [9, 10, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2175

theorem s_K5_p_2177 : FcLB (evalCNF [[0, 7], [7, 10], [2, 9, 13], [4, 11, 13], [9, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2176

theorem s_K5_p_2178 : FcLB (evalCNF [[0, 7], [7, 10], [2, 9, 13], [4, 11, 13], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2177

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2179 : FcLB (evalCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]]) 13 :=
  have hn : isNormCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 0 false = [[7], [2, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[7], [2, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 0 true = [[2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 1 false = [[0, 7], [2, 9, 13], [7, 10, 14], [9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 7], [2, 9, 13], [7, 10, 14], [9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 1 true = [[0, 7], [2, 9, 13], [7, 10, 14], [4, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 9, 13], [7, 10, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 2 false = [[0, 7], [9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 7], [9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 2 true = [[0, 7], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 4 false = [[0, 7], [2, 9, 13], [7, 10, 14], [11, 13, 14], [1, 9, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 7], [2, 9, 13], [7, 10, 14], [11, 13, 14], [1, 9, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 4 true = [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 7 false = [[0], [10, 14], [2, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0], [10, 14], [2, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 7 true = [[2, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[2, 9, 13], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 9 false = [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [4, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 9 true = [[0, 7], [7, 10, 14], [4, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [7, 10, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 10 false = [[0, 7], [7, 14], [1, 9, 11], [2, 9, 13], [4, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 7], [7, 14], [1, 9, 11], [2, 9, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 10 true = [[0, 7], [2, 9, 13], [4, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [2, 9, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 11 false = [[0, 7], [1, 9, 10], [2, 9, 13], [4, 13, 14], [7, 10, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 7], [1, 9, 10], [2, 9, 13], [4, 13, 14], [7, 10, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 11 true = [[0, 7], [2, 9, 13], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [2, 9, 13], [7, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 13 false = [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [1, 9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [1, 9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 13 true = [[0, 7], [7, 10, 14], [1, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 7], [7, 10, 14], [1, 9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 14 false = [[0, 7], [7, 10], [2, 9, 13], [4, 11, 13], [1, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 7], [7, 10], [2, 9, 13], [4, 11, 13], [1, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] 14 true = [[0, 7], [2, 9, 13], [1, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 7], [2, 9, 13], [1, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 7, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2106) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2106) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2106) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2108) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2106) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_2106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2106) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2106) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2106) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2106) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2104) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2106) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2106)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2109) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2109) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2111) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2109) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2109) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2118) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2109) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2109) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2108) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2109) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2109) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2119) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2119)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2109) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2109) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2022)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2109) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2109) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2125) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2109) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2109) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2172) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2109) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2109) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2109)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2111) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2111) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2116) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2111) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2111) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2116) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2111) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2111) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2116) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2119)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2111) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2111) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2116) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2111) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2111) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2116) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2111) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2111) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2116) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2111) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2111) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2116) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2116)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2118) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2118) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2108) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2118) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2118) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2119) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2118) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2118) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2118) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2118) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2125) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2118) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2118) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2172) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2118) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2118) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2178)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2108) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2108) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2119) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2108) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2108) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2108) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2108) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2125) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2108) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2108) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2172) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2108) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2108) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2108)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2119) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2119) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2119)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2119) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2119) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2125) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2119)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2119) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2119) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2172) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2119)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2119) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2119) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2119)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2125) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2022)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2172) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2022)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2022) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2022)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2125) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2125) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2172) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2125) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2125) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2125)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2172) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2172) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2172)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2180 : FcLB (evalCNF [[0, 7], [9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1780

theorem s_K5_p_2181 : FcLB (evalCNF [[4, 11, 14], [9, 10, 11], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2129

theorem s_K5_p_2182 : FcLB (evalCNF [[0, 7], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2181

theorem s_K5_p_2183 : FcLB (evalCNF [[2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1780

theorem s_K5_p_2184 : FcLB (evalCNF [[0, 7], [11, 14], [2, 9, 12], [9, 10, 11], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1794

theorem s_K5_p_2185 : FcLB (evalCNF [[2, 9, 12], [7, 10, 12], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_829

theorem s_K5_p_2186 : FcLB (evalCNF [[2, 9, 12], [9, 10, 11], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2185

theorem s_K5_p_2187 : FcLB (evalCNF [[0, 7], [2, 9, 12], [9, 10, 11], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2186

theorem s_K5_p_2188 : FcLB (evalCNF [[0], [2, 9, 12], [4, 11, 14], [9, 10, 11], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1805

theorem s_K5_p_2189 : FcLB (evalCNF [[0, 7], [2, 12], [10, 11], [4, 11, 14], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1937

theorem s_K5_p_2190 : FcLB (evalCNF [[9, 11], [9, 12], [7, 12, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_251

theorem s_K5_p_2191 : FcLB (evalCNF [[9, 11], [9, 12], [4, 11, 14], [7, 12, 14]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2023 s_K5_p_2190

theorem s_K5_p_2192 : FcLB (evalCNF [[9, 11], [2, 9, 12], [4, 11, 14], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2191

theorem s_K5_p_2193 : FcLB (evalCNF [[0, 7], [9, 11], [2, 9, 12], [4, 11, 14], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2192

theorem s_K5_p_2194 : FcLB (evalCNF [[0, 7], [4, 14], [9, 10], [2, 9, 12], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2069

theorem s_K5_p_2195 : FcLB (evalCNF [[4, 11], [2, 9, 12], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2126

theorem s_K5_p_2196 : FcLB (evalCNF [[7], [4, 11], [2, 9, 12], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2195

theorem s_K5_p_2197 : FcLB (evalCNF [[4, 11], [9, 12], [7, 10, 12], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_829

theorem s_K5_p_2198 : FcLB (evalCNF [[4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2197

theorem s_K5_p_2199 : FcLB (evalCNF [[4, 11], [9, 12], [10, 12], [9, 10, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_828

theorem s_K5_p_2200 : FcLB (evalCNF [[4, 11], [10, 12], [2, 9, 12], [9, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2199

theorem s_K5_p_2201 : FcLB (evalCNF [[0], [4, 11], [10, 12], [2, 9, 12], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2200

theorem s_K5_p_2202 : FcLB (evalCNF [[0, 7], [4, 11], [9, 12], [7, 10, 12], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2197

theorem s_K5_p_2203 : FcLB (evalCNF [[0, 7], [4, 11], [7, 10, 12], [9, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2204 : FcLB (evalCNF [[2, 12], [10, 11], [7, 10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2205 : FcLB (evalCNF [[0, 7], [10, 11], [7, 10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2206 : FcLB (evalCNF [[10], [2, 12]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1932

theorem s_K5_p_2207 : FcLB (evalCNF [[2, 12], [10, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2206

theorem s_K5_p_2208 : FcLB (evalCNF [[7], [2, 12], [10, 11]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2207

theorem s_K5_p_2209 : FcLB (evalCNF [[0, 7], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1701

theorem s_K5_p_2210 : FcLB (evalCNF [[12], [0, 7], [10, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2209

theorem s_K5_p_2211 : FcLB (evalCNF [[7], [12], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_453

theorem s_K5_p_2212 : FcLB (evalCNF [[0, 7], [2, 12], [10, 11], [7, 10, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_2204 s_K5_p_2205 s_K5_p_2208 s_K5_p_2210 s_K5_p_2211

theorem s_K5_p_2213 : FcLB (evalCNF [[0, 7], [2, 12], [4, 11], [10, 11], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2212

theorem s_K5_p_2214 : FcLB (evalCNF [[0, 7], [2, 9, 12], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1924

theorem s_K5_p_2215 : FcLB (evalCNF [[11], [0, 7], [2, 9, 12], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2214

theorem s_K5_p_2216 : FcLB (evalCNF [[0, 7], [2, 9, 12], [7, 10, 12], [9, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2185

theorem s_K5_p_2217 : FcLB (evalCNF [[9, 10], [2, 9, 12], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_743

theorem s_K5_p_2218 : FcLB (evalCNF [[0, 7], [9, 10], [2, 9, 12], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2217

theorem s_K5_p_2219 : FcLB (evalCNF [[4], [0, 7], [9, 10], [2, 9, 12], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2218

theorem s_K5_p_2220 : FcLB (evalCNF [[4, 11], [9, 11], [9, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2221 : FcLB (evalCNF [[7], [4, 11], [9, 11], [9, 12]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2220

theorem s_K5_p_2222 : FcLB (evalCNF [[4, 11], [7, 12], [9, 11], [9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2223 : FcLB (evalCNF [[0, 7], [4, 11], [7, 12], [9, 11], [9, 12]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2221 s_K5_p_2222

theorem s_K5_p_2224 : FcLB (evalCNF [[0, 7], [4, 11], [7, 12], [9, 11], [2, 9, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2223

theorem s_K5_p_2225 : FcLB (evalCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]]) 10 :=
  have hn : isNormCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 0 false = [[7], [4, 11], [2, 9, 12], [9, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[7], [4, 11], [2, 9, 12], [9, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 0 true = [[4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 2 false = [[0, 7], [4, 11], [9, 12], [7, 10, 12], [9, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 7], [4, 11], [9, 12], [7, 10, 12], [9, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 2 true = [[0, 7], [4, 11], [7, 10, 12], [9, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [4, 11], [7, 10, 12], [9, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 4 false = [[11], [0, 7], [2, 9, 12], [7, 10, 12]] := rfl
  have hn0_4 : isNormCNF [[11], [0, 7], [2, 9, 12], [7, 10, 12]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 4 true = [[0, 7], [2, 9, 12], [7, 10, 12], [9, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [2, 9, 12], [7, 10, 12], [9, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 7 false = [[0], [4, 11], [10, 12], [2, 9, 12], [9, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[0], [4, 11], [10, 12], [2, 9, 12], [9, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 7 true = [[4, 11], [2, 9, 12], [9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[4, 11], [2, 9, 12], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 9 false = [[0, 7], [2, 12], [4, 11], [10, 11], [7, 10, 12]] := rfl
  have hn0_9 : isNormCNF [[0, 7], [2, 12], [4, 11], [10, 11], [7, 10, 12]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 9 true = [[0, 7], [4, 11], [7, 10, 12]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [4, 11], [7, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 10 false = [[0, 7], [4, 11], [7, 12], [9, 11], [2, 9, 12]] := rfl
  have hn0_10 : isNormCNF [[0, 7], [4, 11], [7, 12], [9, 11], [2, 9, 12]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 10 true = [[0, 7], [4, 11], [2, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [4, 11], [2, 9, 12]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 11 false = [[4], [0, 7], [9, 10], [2, 9, 12], [7, 10, 12]] := rfl
  have hn0_11 : isNormCNF [[4], [0, 7], [9, 10], [2, 9, 12], [7, 10, 12]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 11 true = [[0, 7], [2, 9, 12], [7, 10, 12]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [2, 9, 12], [7, 10, 12]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 12 false = [[0, 7], [2, 9], [4, 11], [7, 10], [9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[0, 7], [2, 9], [4, 11], [7, 10], [9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] 12 true = [[0, 7], [4, 11], [9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 7], [4, 11], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 7, 9, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2196) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2196) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2198) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2196) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2196) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2198) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2196) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2201) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2198) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_2198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2196) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2196) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2198) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2196) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2196) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2198) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2196) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2196) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2198) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2196) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2196) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2198) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2198)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2202) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2202) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2203) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2202) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2202) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2203) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2202) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2202) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2203) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2202) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2202) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2203) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2202) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2202) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2203) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2202) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2202) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2203) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2165)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2215) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2215) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2216) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2215) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2215) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2216) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2215) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2215) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2216) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2215) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2219) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2216) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_K5_p_2216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2215) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2215) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2216) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2216)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2201) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2201) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2201) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2201) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2224) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2201) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2201) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2219) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2201) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2201) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2165) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2201)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2224) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2219) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2213) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2165) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2213)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2224) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2224) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2219) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2224) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2224) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2165) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2224)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2219) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2219) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2165) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2219)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2226 : FcLB (evalCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]]) 12 :=
  have hn : isNormCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 0 false = [[7], [2, 9, 12], [4, 11, 14], [9, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[7], [2, 9, 12], [4, 11, 14], [9, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 0 true = [[2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] := rfl
  have hr0_2 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 2 false = [[0, 7], [9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 7], [9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 2 true = [[0, 7], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 4 false = [[0, 7], [11, 14], [2, 9, 12], [9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 7], [11, 14], [2, 9, 12], [9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 4 true = [[0, 7], [2, 9, 12], [9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [2, 9, 12], [9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 7 false = [[0], [2, 9, 12], [4, 11, 14], [9, 10, 11], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[0], [2, 9, 12], [4, 11, 14], [9, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 7 true = [[2, 9, 12], [4, 11, 14], [9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[2, 9, 12], [4, 11, 14], [9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 9 false = [[0, 7], [2, 12], [10, 11], [4, 11, 14], [7, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 7], [2, 12], [10, 11], [4, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 9 true = [[0, 7], [4, 11, 14], [7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [4, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 10 false = [[0, 7], [9, 11], [2, 9, 12], [4, 11, 14], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 7], [9, 11], [2, 9, 12], [4, 11, 14], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 10 true = [[0, 7], [2, 9, 12], [4, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [2, 9, 12], [4, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 11 false = [[0, 7], [4, 14], [9, 10], [2, 9, 12], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 7], [4, 14], [9, 10], [2, 9, 12], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 11 true = [[0, 7], [2, 9, 12], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [2, 9, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 12 false = [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[0, 7], [2, 9], [4, 11, 14], [7, 10, 14], [9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 12 true = [[0, 7], [4, 11, 14], [9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 7], [4, 11, 14], [9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 14 false = [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7], [2, 9, 12], [4, 11, 14], [9, 10, 11], [7, 10, 12, 14]] 14 true = [[0, 7], [2, 9, 12], [9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 7], [2, 9, 12], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 7, 9, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2180) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2182) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2183) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2183)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2184) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2187) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2183) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2183)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2183) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_2183)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2183) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2183) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2183)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2193) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2183) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2183) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2183)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2194) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2183) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2183) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2183)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2171) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2183) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2183) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2183)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2225) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2183) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2183) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2183)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2180) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2180) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2182) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2182)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2180) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2180) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2182) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2182)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2180) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2180) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2182) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2180) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2180) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2182) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2182)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2180) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2180) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2182) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2182)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2180) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2180) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2182) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2180) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2180) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2182) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2182)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2184) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2184) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2187) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2184) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2184) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2187) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2184) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2184) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2187) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2184) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2184) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2187) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2184) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2184) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2187) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2184) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2184) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2187) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2225)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2193) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2194) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2171) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2188) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2225) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2188)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2193) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2194) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2171) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2189) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2225) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2189)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2193) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2193) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2194) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2193) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2193) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2171) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2193) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2193) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2225) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2225)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2194) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2194) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2171) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2194) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2194) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2225) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2194)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2171) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2171) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2225) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2171)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2227 : FcLB (evalCNF [[0, 7], [2, 9, 12], [4, 11, 14], [1, 9, 10, 11], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2226

theorem s_K5_p_2228 : FcLB (evalCNF [[1, 9, 11], [4, 11, 13], [2, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1948

theorem s_K5_p_2229 : FcLB (evalCNF [[4, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2228

theorem s_K5_p_2230 : FcLB (evalCNF [[7], [4, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2229

theorem s_K5_p_2231 : FcLB (evalCNF [[4, 11, 13], [7, 10, 12], [9, 10, 11], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1781

theorem s_K5_p_2232 : FcLB (evalCNF [[4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2231

theorem s_K5_p_2233 : FcLB (evalCNF [[10, 12], [4, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1807

theorem s_K5_p_2234 : FcLB (evalCNF [[0], [10, 12], [4, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2233

theorem s_K5_p_2235 : FcLB (evalCNF [[0, 7], [4, 11, 13], [7, 10, 12], [9, 10, 11], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2231

theorem s_K5_p_2236 : FcLB (evalCNF [[4, 11, 13], [7, 10, 12], [9, 12, 13], [1, 9, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1781

theorem s_K5_p_2237 : FcLB (evalCNF [[0, 7], [4, 11, 13], [7, 10, 12], [9, 12, 13], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2236

theorem s_K5_p_2238 : FcLB (evalCNF [[11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1796

theorem s_K5_p_2239 : FcLB (evalCNF [[0, 7], [11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2238

theorem s_K5_p_2240 : FcLB (evalCNF [[1, 9, 10], [2, 9, 12], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2217

theorem s_K5_p_2241 : FcLB (evalCNF [[0, 7], [1, 9, 10], [2, 9, 12], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2240

theorem s_K5_p_2242 : FcLB (evalCNF [[0, 7], [1, 9, 10], [7, 10, 12], [2, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2241

theorem s_K5_p_2243 : FcLB (evalCNF [[0, 7], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2242

theorem s_K5_p_2244 : FcLB (evalCNF [[0, 7], [10, 11], [11, 13], [12, 13], [7, 10, 12]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_913 s_K5_p_1939

theorem s_K5_p_2245 : FcLB (evalCNF [[7], [10, 11], [12, 13]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1768

theorem s_K5_p_2246 : FcLB (evalCNF [[0, 7], [10, 11], [12, 13], [7, 10, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_914 s_K5_p_2081 s_K5_p_2245 s_K5_p_2085 s_K5_p_2086

theorem s_K5_p_2247 : FcLB (evalCNF [[0, 7], [10, 11], [12, 13], [4, 11, 13], [7, 10, 12]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2244 s_K5_p_2246

theorem s_K5_p_2248 : FcLB (evalCNF [[0, 7], [10, 11], [2, 12, 13], [4, 11, 13], [7, 10, 12]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2247

theorem s_K5_p_2249 : FcLB (evalCNF [[0, 7], [1, 10, 11], [2, 12, 13], [4, 11, 13], [7, 10, 12]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2248

end FcKernel.Certs
