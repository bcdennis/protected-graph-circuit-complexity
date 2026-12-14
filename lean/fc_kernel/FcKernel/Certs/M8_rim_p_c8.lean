import FcKernel.CertHelpers
import FcKernel.Certs.M8_rim_p_c0
import FcKernel.Certs.M8_rim_p_c1
import FcKernel.Certs.M8_rim_p_c2
import FcKernel.Certs.M8_rim_p_c3
import FcKernel.Certs.M8_rim_p_c4
import FcKernel.Certs.M8_rim_p_c5
import FcKernel.Certs.M8_rim_p_c6
import FcKernel.Certs.M8_rim_p_c7

namespace FcKernel.Certs

theorem s_M8_rim_p_2000 : FcLB (evalCNF [[11, 15], [12, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1999

theorem s_M8_rim_p_2001 : FcLB (evalCNF [[16], [11, 15], [12, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2000

theorem s_M8_rim_p_2002 : FcLB (evalCNF [[16], [11, 15]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1266

theorem s_M8_rim_p_2003 : FcLB (evalCNF [[12], [16], [11, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2002

theorem s_M8_rim_p_2004 : FcLB (evalCNF [[1, 16], [11, 15], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1995 s_M8_rim_p_1996 s_M8_rim_p_1998 s_M8_rim_p_2001 s_M8_rim_p_2003

theorem s_M8_rim_p_2005 : FcLB (evalCNF [[1, 16], [11, 15], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2004

theorem s_M8_rim_p_2006 : FcLB (evalCNF [[1, 16], [11, 15], [13, 18], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2005

theorem s_M8_rim_p_2007 : FcLB (evalCNF [[11, 15], [12, 13], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2008 : FcLB (evalCNF [[11], [12, 13]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1169

theorem s_M8_rim_p_2009 : FcLB (evalCNF [[11, 15], [12, 13]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2008

theorem s_M8_rim_p_2010 : FcLB (evalCNF [[16], [11, 15], [12, 13]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2009

theorem s_M8_rim_p_2011 : FcLB (evalCNF [[1, 16], [11, 15], [12, 13], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1995 s_M8_rim_p_2007 s_M8_rim_p_1998 s_M8_rim_p_2010 s_M8_rim_p_2003

theorem s_M8_rim_p_2012 : FcLB (evalCNF [[1, 16], [11, 15], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2011

theorem s_M8_rim_p_2013 : FcLB (evalCNF [[1, 16], [9, 17], [11, 15], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2012

theorem s_M8_rim_p_2014 : FcLB (evalCNF [[13], [1, 16], [11, 15], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1995

theorem s_M8_rim_p_2015 : FcLB (evalCNF [[1, 16], [11, 15], [13, 18], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2014

theorem s_M8_rim_p_2016 : FcLB (evalCNF [[17], [1, 16], [11, 15], [13, 18], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2015

theorem s_M8_rim_p_2017 : FcLB (evalCNF [[9], [1, 16], [11, 15], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1995

theorem s_M8_rim_p_2018 : FcLB (evalCNF [[1, 16], [9, 17], [11, 15], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2017

theorem s_M8_rim_p_2019 : FcLB (evalCNF [[13], [1, 16], [9, 17], [11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2018

theorem s_M8_rim_p_2020 : FcLB (evalCNF [[1, 16], [11, 15], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2021 : FcLB (evalCNF [[17], [1, 16], [11, 15], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2020

theorem s_M8_rim_p_2022 : FcLB (evalCNF [[13], [17], [1, 16], [11, 15], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2021

theorem s_M8_rim_p_2023 : FcLB (evalCNF [[1, 16], [9, 17], [11, 15], [13, 18], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2006 s_M8_rim_p_2013 s_M8_rim_p_2016 s_M8_rim_p_2019 s_M8_rim_p_2022

theorem s_M8_rim_p_2024 : FcLB (evalCNF [[1, 16], [9, 17], [11, 15], [13, 18], [3, 9, 18], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1994 s_M8_rim_p_2023

theorem s_M8_rim_p_2025 : FcLB (evalCNF [[1, 16], [11, 15], [13, 18], [2, 9, 17], [3, 9, 18], [11, 12, 16], [12, 13, 17]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2024

theorem s_M8_rim_p_2026 : FcLB (evalCNF [[1, 16], [11, 15], [2, 9, 17], [3, 9, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2025

theorem s_M8_rim_p_2027 : FcLB (evalCNF [[1, 16], [10, 11], [13, 14], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1944

theorem s_M8_rim_p_2028 : FcLB (evalCNF [[14], [1, 16], [10, 11], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1825

theorem s_M8_rim_p_2029 : FcLB (evalCNF [[1, 16], [10, 11], [13, 14], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2028

theorem s_M8_rim_p_2030 : FcLB (evalCNF [[17], [1, 16], [10, 11], [13, 14], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2029

theorem s_M8_rim_p_2031 : FcLB (evalCNF [[1, 16], [2, 17], [10, 11], [13, 14], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1943 s_M8_rim_p_2027 s_M8_rim_p_1948 s_M8_rim_p_2030 s_M8_rim_p_1954

theorem s_M8_rim_p_2032 : FcLB (evalCNF [[1, 16], [2, 17], [13, 14], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2031

theorem s_M8_rim_p_2033 : FcLB (evalCNF [[1, 16], [13, 14], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2032

theorem s_M8_rim_p_2034 : FcLB (evalCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2033

theorem s_M8_rim_p_2035 : FcLB (evalCNF [[10, 11], [11, 12], [13, 18], [2, 9, 17], [9, 10, 18], [12, 13, 17]]) 11 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1634 s_M8_rim_p_1637

theorem s_M8_rim_p_2036 : FcLB (evalCNF [[10, 11], [11, 12], [13, 18], [2, 9, 17], [12, 13, 17], [3, 9, 10, 18]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2035

theorem s_M8_rim_p_2037 : FcLB (evalCNF [[10, 11], [11, 12], [2, 9, 17], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2036

theorem s_M8_rim_p_2038 : FcLB (evalCNF [[11, 12], [2, 9, 17], [10, 11, 15], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 14 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2037

theorem s_M8_rim_p_2039 : FcLB (evalCNF [[2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 15 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2038

theorem s_M8_rim_p_2040 : FcLB (evalCNF [[9, 17], [12, 16], [13, 18], [3, 9, 18], [12, 13, 17]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_376 s_M8_rim_p_192

theorem s_M8_rim_p_2041 : FcLB (evalCNF [[12, 16], [13, 18], [2, 9, 17], [3, 9, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2040

theorem s_M8_rim_p_2042 : FcLB (evalCNF [[12, 16], [2, 9, 17], [3, 9, 18], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2041

theorem s_M8_rim_p_2043 : FcLB (evalCNF [[2, 9, 17], [3, 9, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2042

theorem s_M8_rim_p_2044 : FcLB (evalCNF [[1, 16], [2, 9, 17], [3, 9, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2043

theorem s_M8_rim_p_2045 : FcLB (evalCNF [[1, 16], [2, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 14 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2044

theorem s_M8_rim_p_2046 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [12, 17], [2, 9, 17]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1708

theorem s_M8_rim_p_2047 : FcLB (evalCNF [[10, 11], [11, 12], [12, 17], [2, 9, 17], [3, 9, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2046

theorem s_M8_rim_p_2048 : FcLB (evalCNF [[10, 11], [12, 17], [2, 9, 17], [3, 9, 10], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2047

theorem s_M8_rim_p_2049 : FcLB (evalCNF [[12, 17], [2, 9, 17], [3, 9, 10], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2048

theorem s_M8_rim_p_2050 : FcLB (evalCNF [[2, 9, 17], [3, 9, 10], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2049

theorem s_M8_rim_p_2051 : FcLB (evalCNF [[1, 16], [2, 9, 17], [3, 9, 10], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2050

theorem s_M8_rim_p_2052 : FcLB (evalCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [3, 9, 10, 18]]) 14 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2051

theorem s_M8_rim_p_2053 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 18]]) 7 :=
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
  cnf_first_gate (vs := [10, 11, 12, 13, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1596 rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_537)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1596 rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_537)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1596 rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_537)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1596 rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_537) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_537)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1597 rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1595 rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1597 rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1592)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1595 rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1594 rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_429) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_429)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1595 rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_534) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1593)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2054 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2053

theorem s_M8_rim_p_2055 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2054

theorem s_M8_rim_p_2056 : FcLB (evalCNF [[10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2055

theorem s_M8_rim_p_2057 : FcLB (evalCNF [[12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2056

theorem s_M8_rim_p_2058 : FcLB (evalCNF [[9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2057

theorem s_M8_rim_p_2059 : FcLB (evalCNF [[1, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2058

theorem s_M8_rim_p_2060 : FcLB (evalCNF [[1, 16], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2059

theorem s_M8_rim_p_2061 : FcLB (evalCNF [[9, 17], [13, 17], [9, 10, 18]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1070

theorem s_M8_rim_p_2062 : FcLB (evalCNF [[9, 17], [13, 17], [9, 10, 18], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_598 s_M8_rim_p_2061

theorem s_M8_rim_p_2063 : FcLB (evalCNF [[11], [9, 17], [13, 17], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2062

theorem s_M8_rim_p_2064 : FcLB (evalCNF [[9, 17], [13, 17], [13, 14, 18]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_78

theorem s_M8_rim_p_2065 : FcLB (evalCNF [[9, 17], [13, 17], [9, 10, 18], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_388 s_M8_rim_p_2064

theorem s_M8_rim_p_2066 : FcLB (evalCNF [[9, 17], [10, 11], [13, 17], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2065

theorem s_M8_rim_p_2067 : FcLB (evalCNF [[9, 17], [10, 11], [11, 16], [13, 17], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2063 s_M8_rim_p_2066

theorem s_M8_rim_p_2068 : FcLB (evalCNF [[9, 17], [10, 11], [11, 16], [13, 17], [13, 14, 18], [3, 9, 10, 18]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2067

theorem s_M8_rim_p_2069 : FcLB (evalCNF [[10, 11], [11, 16], [13, 17], [2, 9, 17], [13, 14, 18], [3, 9, 10, 18]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2068

theorem s_M8_rim_p_2070 : FcLB (evalCNF [[11, 16], [13, 17], [2, 9, 17], [10, 11, 15], [13, 14, 18], [3, 9, 10, 18]]) 13 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2069

theorem s_M8_rim_p_2071 : FcLB (evalCNF [[1, 16], [11, 16], [13, 17], [2, 9, 17], [10, 11, 15], [13, 14, 18], [3, 9, 10, 18]]) 14 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2070

theorem s_M8_rim_p_2072 : FcLB (evalCNF [[9, 17], [13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1725

theorem s_M8_rim_p_2073 : FcLB (evalCNF [[9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2072

theorem s_M8_rim_p_2074 : FcLB (evalCNF [[2, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2073

theorem s_M8_rim_p_2075 : FcLB (evalCNF [[1, 16], [2, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2074

theorem s_M8_rim_p_2076 : FcLB (evalCNF [[9, 17], [10, 11], [13, 18], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_766 s_M8_rim_p_916

theorem s_M8_rim_p_2077 : FcLB (evalCNF [[9, 17], [10, 11], [13, 18], [9, 10, 18], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_630 s_M8_rim_p_2076

theorem s_M8_rim_p_2078 : FcLB (evalCNF [[9, 17], [10, 11], [13, 18], [11, 12, 16], [12, 13, 17], [3, 9, 10, 18]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2077

theorem s_M8_rim_p_2079 : FcLB (evalCNF [[9, 17], [10, 11], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2078

theorem s_M8_rim_p_2080 : FcLB (evalCNF [[10, 11], [2, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2079

theorem s_M8_rim_p_2081 : FcLB (evalCNF [[1, 16], [10, 11], [2, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 15 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2080

theorem s_M8_rim_p_2082 : FcLB (evalCNF [[9, 17], [11, 12], [10, 11, 15], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 13 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1862

theorem s_M8_rim_p_2083 : FcLB (evalCNF [[9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 14 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2082

theorem s_M8_rim_p_2084 : FcLB (evalCNF [[1, 16], [9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 15 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2083

theorem s_M8_rim_p_2085 : FcLB (evalCNF [[11, 12], [13, 18], [2, 9, 17], [10, 11, 15], [12, 13, 17], [3, 9, 10, 18]]) 13 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2036

theorem s_M8_rim_p_2086 : FcLB (evalCNF [[13, 18], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [3, 9, 10, 18]]) 14 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2085

theorem s_M8_rim_p_2087 : FcLB (evalCNF [[1, 16], [13, 18], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [3, 9, 10, 18]]) 15 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2086

theorem s_M8_rim_p_2088 : FcLB (evalCNF [[9, 17], [10, 15], [13, 18], [12, 13, 17], [3, 9, 10, 18]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_691

theorem s_M8_rim_p_2089 : FcLB (evalCNF [[10, 15], [13, 18], [2, 9, 17], [12, 13, 17], [3, 9, 10, 18]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2088

theorem s_M8_rim_p_2090 : FcLB (evalCNF [[10, 15], [2, 9, 17], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2089

theorem s_M8_rim_p_2091 : FcLB (evalCNF [[2, 9, 17], [10, 11, 15], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2090

theorem s_M8_rim_p_2092 : FcLB (evalCNF [[16], [2, 9, 17], [10, 11, 15], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 14 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2091

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_2093 : FcLB (evalCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 17 :=
  have hn : isNormCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr0_1 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 1 false = [[16], [2, 9, 17], [10, 11, 15], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] := rfl
  have hn0_1 : isNormCNF [[16], [2, 9, 17], [10, 11, 15], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr1_1 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 1 true = [[2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] := rfl
  have hn1_1 : isNormCNF [[2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr0_2 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 2 false = [[1, 16], [9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] := rfl
  have hn0_2 : isNormCNF [[1, 16], [9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr1_2 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 2 true = [[1, 16], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] := rfl
  have hn1_2 : isNormCNF [[1, 16], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr0_3 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 3 false = [[1, 16], [2, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_3 : isNormCNF [[1, 16], [2, 9, 17], [9, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_3 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 3 true = [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_3 : isNormCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 9 false = [[1, 16], [2, 17], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[1, 16], [2, 17], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 9 true = [[1, 16], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[1, 16], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 10 false = [[1, 16], [11, 15], [2, 9, 17], [3, 9, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[1, 16], [11, 15], [2, 9, 17], [3, 9, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 10 true = [[1, 16], [2, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[1, 16], [2, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 11 false = [[1, 16], [10, 15], [12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] := rfl
  have hn0_11 : isNormCNF [[1, 16], [10, 15], [12, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr1_11 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 11 true = [[1, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] := rfl
  have hn1_11 : isNormCNF [[1, 16], [2, 9, 17], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr0_12 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 12 false = [[1, 16], [11, 16], [13, 17], [2, 9, 17], [10, 11, 15], [13, 14, 18], [3, 9, 10, 18]] := rfl
  have hn0_12 : isNormCNF [[1, 16], [11, 16], [13, 17], [2, 9, 17], [10, 11, 15], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr1_12 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 12 true = [[1, 16], [2, 9, 17], [10, 11, 15], [13, 14, 18], [3, 9, 10, 18]] := rfl
  have hn1_12 : isNormCNF [[1, 16], [2, 9, 17], [10, 11, 15], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr0_13 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 13 false = [[1, 16], [12, 17], [14, 18], [2, 9, 17], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18]] := rfl
  have hn0_13 : isNormCNF [[1, 16], [12, 17], [14, 18], [2, 9, 17], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 13 true = [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18]] := rfl
  have hn1_13 : isNormCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18]] = true := rfl
  have hr0_14 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 14 false = [[1, 16], [13, 18], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [3, 9, 10, 18]] := rfl
  have hr1_14 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 14 true = [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [3, 9, 10, 18]] := rfl
  have hn1_14 : isNormCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [3, 9, 10, 18]] = true := rfl
  have hr0_15 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 15 false = [[1, 16], [10, 11], [2, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] := rfl
  have hn0_15 : isNormCNF [[1, 16], [10, 11], [2, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr1_15 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 15 true = [[1, 16], [2, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] := rfl
  have hn1_15 : isNormCNF [[1, 16], [2, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr0_16 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 16 false = [[1], [11, 12], [2, 9, 17], [10, 11, 15], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] := rfl
  have hn0_16 : isNormCNF [[1], [11, 12], [2, 9, 17], [10, 11, 15], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr1_16 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 16 true = [[2, 9, 17], [10, 11, 15], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] := rfl
  have hn1_16 : isNormCNF [[2, 9, 17], [10, 11, 15], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr0_17 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 17 false = [[1, 16], [2, 9], [12, 13], [10, 11, 15], [11, 12, 16], [13, 14, 18], [3, 9, 10, 18]] := rfl
  have hn0_17 : isNormCNF [[1, 16], [2, 9], [12, 13], [10, 11, 15], [11, 12, 16], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr1_17 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 17 true = [[1, 16], [10, 11, 15], [11, 12, 16], [13, 14, 18], [3, 9, 10, 18]] := rfl
  have hn1_17 : isNormCNF [[1, 16], [10, 11, 15], [11, 12, 16], [13, 14, 18], [3, 9, 10, 18]] = true := rfl
  have hr0_18 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 18 false = [[1, 16], [13, 14], [2, 9, 17], [3, 9, 10], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[1, 16], [13, 14], [2, 9, 17], [3, 9, 10], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]] 18 true = [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[1, 16], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn0_1 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn1_1 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km4 hn hn0_1 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1865) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_M8_rim_p_2039)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn1_18 hr0_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2092) (fg_km1_d2 hn hn0_18 hr1_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039) (fg_km1_d2 hn hn1_18 hr1_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2039)) forall_mem_nil)))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2060) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2060)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2060) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2060)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2060)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2060) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2060)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2060) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2060)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn0_2 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn1_2 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km2_d2 hn hn0_2 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045) (fg_km2_d2 hn hn1_2 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km2_d2 hn hn1_2 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km1_d2 hn hn0_16 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2060) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2060)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km2_d2 hn hn1_2 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km4 hn hn1_2 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km1_d2 hn hn1_18 hr0_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2084) (fg_km1_d2 hn hn0_18 hr1_2 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2060) (fg_km1_d2 hn hn1_18 hr1_2 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2060)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_M8_rim_p_2075) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2075) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_M8_rim_p_2075) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2034) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2026)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2075) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2075) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2075) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2034) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2075) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2075) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2034) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2034)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn0_3 hr0_3 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn1_3 hr1_3 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km2_d2 hn hn0_3 hr0_3 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045) (fg_km2_d2 hn hn1_3 hr1_3 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km2_d2 hn hn1_3 hr1_3 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_3 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2075) (fg_km1_d2 hn hn1_16 hr0_3 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2075) (fg_km1_d2 hn hn0_16 hr1_3 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2034) (fg_km1_d2 hn hn1_16 hr1_3 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2034)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km1_d2 hn hn1_17 hr0_3 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2075) (fg_km2_d2 hn hn1_3 hr1_3 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km1_d2 hn hn1_17 hr1_3 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_3 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2075) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_M8_rim_p_2075) (fg_km1_d2 hn hn0_18 hr1_3 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2034) (fg_km4 hn hn1_3 hr1_3 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1983)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2026) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2071) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1865) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1983) (fg_km3 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1958)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2026) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2026) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2026) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2071) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2026)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2026) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2026)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1865) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2026) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1865) (fg_km4 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1865)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2026) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2026) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2026) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1983) (fg_km3 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2026)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2071) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1865) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1983) (fg_km3 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1938)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2071) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1865) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2071) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1865) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1865)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2071) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1983) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2071) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1983) (fg_km4 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1983)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1865) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1983) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1844)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km1_d1 hn hr0_14 rfl (le_of_ble rfl) s_M8_rim_p_2087) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2052) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1983)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2081) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2045)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1865) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km4 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1865) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1865) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1983) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1865)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1983) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1861)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2094 : FcLB (evalCNF [[1, 16], [0, 14, 15], [2, 9, 17], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18], [3, 9, 10, 18]]) 19 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1819 s_M8_rim_p_2093

theorem s_M8_rim_p_2095 : FcLB (evalCNF [[1, 16], [0, 14, 15], [2, 9, 17], [10, 11, 15], [11, 12, 16], [13, 14, 18], [3, 9, 10, 18], [6, 12, 13, 17]]) 20 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2094

theorem s_M8_rim_p_2096 : FcLB (evalCNF [[1, 16], [0, 14, 15], [2, 9, 17], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18], [6, 12, 13, 17], [7, 13, 14, 18]]) 21 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2095

theorem s_M8_rim_p_2097 : FcLB (evalCNF [[8, 16], [8, 17], [11, 12, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_137

theorem s_M8_rim_p_2098 : FcLB (evalCNF [[8, 16], [8, 17], [11, 12, 16], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_494 s_M8_rim_p_2097

theorem s_M8_rim_p_2099 : FcLB (evalCNF [[15], [8, 16], [8, 17], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2098

theorem s_M8_rim_p_2100 : FcLB (evalCNF [[8, 16], [8, 17], [12, 16], [12, 13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2101 : FcLB (evalCNF [[8, 16], [8, 17], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2102 : FcLB (evalCNF [[8, 16], [8, 17], [12, 13, 17]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2101

theorem s_M8_rim_p_2103 : FcLB (evalCNF [[8, 16], [8, 17], [11, 12, 16], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2100 s_M8_rim_p_2102

theorem s_M8_rim_p_2104 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2103

theorem s_M8_rim_p_2105 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [14, 15], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2099 s_M8_rim_p_2104

theorem s_M8_rim_p_2106 : FcLB (evalCNF [[8, 16], [8, 17], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2105

theorem s_M8_rim_p_2107 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [13, 17], [14, 15], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1363 s_M8_rim_p_1364

theorem s_M8_rim_p_2108 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [14, 15], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2107

theorem s_M8_rim_p_2109 : FcLB (evalCNF [[10, 15], [10, 18], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2110 : FcLB (evalCNF [[13], [10, 15], [10, 18], [14, 15]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2109

theorem s_M8_rim_p_2111 : FcLB (evalCNF [[10, 15], [10, 18], [12, 13], [14, 15], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2110 s_M8_rim_p_241

theorem s_M8_rim_p_2112 : FcLB (evalCNF [[10, 18], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2111 s_M8_rim_p_1466

theorem s_M8_rim_p_2113 : FcLB (evalCNF [[10, 18], [14, 15], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2112

theorem s_M8_rim_p_2114 : FcLB (evalCNF [[8, 17], [10, 18], [14, 15], [10, 11, 15], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2113

theorem s_M8_rim_p_2115 : FcLB (evalCNF [[10, 18], [11, 16], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2116 : FcLB (evalCNF [[10], [11, 16]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_785

theorem s_M8_rim_p_2117 : FcLB (evalCNF [[10, 18], [11, 16]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2116

theorem s_M8_rim_p_2118 : FcLB (evalCNF [[15], [10, 18], [11, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2117

theorem s_M8_rim_p_2119 : FcLB (evalCNF [[10, 18], [11, 16], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2115 s_M8_rim_p_1141 s_M8_rim_p_2118 s_M8_rim_p_1801 s_M8_rim_p_1802

theorem s_M8_rim_p_2120 : FcLB (evalCNF [[8], [10, 18], [11, 16], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2119

theorem s_M8_rim_p_2121 : FcLB (evalCNF [[8, 16], [10, 18], [11, 16], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2119

theorem s_M8_rim_p_2122 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [11, 16], [14, 15], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2120 s_M8_rim_p_2121

theorem s_M8_rim_p_2123 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2122

theorem s_M8_rim_p_2124 : FcLB (evalCNF [[10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1479

theorem s_M8_rim_p_2125 : FcLB (evalCNF [[8, 16], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2124

theorem s_M8_rim_p_2126 : FcLB (evalCNF [[14], [8, 16], [8, 17], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2103

theorem s_M8_rim_p_2127 : FcLB (evalCNF [[8, 16], [8, 17], [13, 14], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2098

theorem s_M8_rim_p_2128 : FcLB (evalCNF [[8, 16], [8, 17], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2126 s_M8_rim_p_2127

theorem s_M8_rim_p_2129 : FcLB (evalCNF [[8, 16], [8, 17], [14, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2128

theorem s_M8_rim_p_2130 : FcLB (evalCNF [[18], [8, 16], [8, 17], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2103

theorem s_M8_rim_p_2131 : FcLB (evalCNF [[8, 16], [8, 17], [13, 18], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2098

theorem s_M8_rim_p_2132 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [13, 18], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2130 s_M8_rim_p_2131

theorem s_M8_rim_p_2133 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2132

theorem s_M8_rim_p_2134 : FcLB (evalCNF [[10], [8, 16], [8, 17], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2098

theorem s_M8_rim_p_2135 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [11, 12, 16], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2103

theorem s_M8_rim_p_2136 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2134 s_M8_rim_p_2135

theorem s_M8_rim_p_2137 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2136

theorem s_M8_rim_p_2138 : FcLB (evalCNF [[10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1480

theorem s_M8_rim_p_2139 : FcLB (evalCNF [[10], [8, 16], [8, 17], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2128

theorem s_M8_rim_p_2140 : FcLB (evalCNF [[10, 15], [10, 18], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2141 : FcLB (evalCNF [[13], [10, 15], [10, 18], [14, 15]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2140

theorem s_M8_rim_p_2142 : FcLB (evalCNF [[10, 15], [10, 18], [13, 17], [14, 15], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2141 s_M8_rim_p_1178

theorem s_M8_rim_p_2143 : FcLB (evalCNF [[10, 18], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2142 s_M8_rim_p_1362

theorem s_M8_rim_p_2144 : FcLB (evalCNF [[10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2143

theorem s_M8_rim_p_2145 : FcLB (evalCNF [[8, 16], [8, 17], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2146 : FcLB (evalCNF [[15], [8, 16], [8, 17], [11, 16]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2145

theorem s_M8_rim_p_2147 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2148 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [11, 16], [14, 15]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2146 s_M8_rim_p_2147

theorem s_M8_rim_p_2149 : FcLB (evalCNF [[8, 16], [8, 17], [11, 16], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2148

theorem s_M8_rim_p_2150 : FcLB (evalCNF [[8, 16], [8, 17], [11, 16], [13, 17], [14, 15], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2149

theorem s_M8_rim_p_2151 : FcLB (evalCNF [[10, 18], [11, 16], [14, 15], [14, 18], [10, 11, 15]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1470 s_M8_rim_p_1140

theorem s_M8_rim_p_2152 : FcLB (evalCNF [[11, 16], [14, 15], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2153 : FcLB (evalCNF [[11, 16], [14, 15]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_786

theorem s_M8_rim_p_2154 : FcLB (evalCNF [[10], [11, 16], [14, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2153

theorem s_M8_rim_p_2155 : FcLB (evalCNF [[10, 18], [11, 16], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2152 s_M8_rim_p_1444 s_M8_rim_p_2154 s_M8_rim_p_1476 s_M8_rim_p_1477

theorem s_M8_rim_p_2156 : FcLB (evalCNF [[10, 18], [11, 16], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2151 s_M8_rim_p_2155

theorem s_M8_rim_p_2157 : FcLB (evalCNF [[8, 16], [10, 18], [11, 16], [14, 15], [10, 11, 15], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2156

theorem s_M8_rim_p_2158 : FcLB (evalCNF [[8, 17], [10, 18], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2143

theorem s_M8_rim_p_2159 : FcLB (evalCNF [[14], [8, 16], [8, 17], [13, 17]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_457

theorem s_M8_rim_p_2160 : FcLB (evalCNF [[8, 16], [8, 17], [13, 14], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2161 : FcLB (evalCNF [[8, 16], [8, 17], [13, 14], [13, 17], [14, 15]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2159 s_M8_rim_p_2160

theorem s_M8_rim_p_2162 : FcLB (evalCNF [[8, 16], [8, 17], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2161

theorem s_M8_rim_p_2163 : FcLB (evalCNF [[8, 16], [8, 17], [11, 16], [13, 17], [14, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2162

theorem s_M8_rim_p_2164 : FcLB (evalCNF [[8], [10, 18], [11, 16], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2155

theorem s_M8_rim_p_2165 : FcLB (evalCNF [[8, 16], [10, 18], [11, 16], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2155

theorem s_M8_rim_p_2166 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [11, 16], [14, 15], [10, 11, 15]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2164 s_M8_rim_p_2165

theorem s_M8_rim_p_2167 : FcLB (evalCNF [[8, 16], [8, 17], [13, 17], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2168 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [13, 17], [13, 18]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_458 s_M8_rim_p_2167

theorem s_M8_rim_p_2169 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2168

theorem s_M8_rim_p_2170 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2169

theorem s_M8_rim_p_2171 : FcLB (evalCNF [[8, 16], [8, 17], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2172 : FcLB (evalCNF [[11], [8, 16], [8, 17], [13, 17]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2171

theorem s_M8_rim_p_2173 : FcLB (evalCNF [[8, 16], [8, 17], [11, 16], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2174 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 17]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2172 s_M8_rim_p_2173

theorem s_M8_rim_p_2175 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 17], [14, 15]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2174

theorem s_M8_rim_p_2176 : FcLB (evalCNF [[18], [8, 16], [8, 17], [11, 15], [11, 16], [13, 17], [14, 15]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2175

theorem s_M8_rim_p_2177 : FcLB (evalCNF [[11, 16], [14, 15], [10, 11, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2178 : FcLB (evalCNF [[10, 18], [11, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1148

theorem s_M8_rim_p_2179 : FcLB (evalCNF [[15], [10, 18], [11, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2178

theorem s_M8_rim_p_2180 : FcLB (evalCNF [[11, 16], [14, 15]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1151

theorem s_M8_rim_p_2181 : FcLB (evalCNF [[10], [11, 16], [14, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2180

theorem s_M8_rim_p_2182 : FcLB (evalCNF [[10], [15], [11, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2116

theorem s_M8_rim_p_2183 : FcLB (evalCNF [[10, 18], [11, 16], [14, 15], [10, 11, 15]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_779 s_M8_rim_p_2177 s_M8_rim_p_2179 s_M8_rim_p_2181 s_M8_rim_p_2182

theorem s_M8_rim_p_2184 : FcLB (evalCNF [[13], [10, 18], [11, 16], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2183

theorem s_M8_rim_p_2185 : FcLB (evalCNF [[8], [13], [10, 18], [11, 16], [14, 15], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2184

theorem s_M8_rim_p_2186 : FcLB (evalCNF [[10, 18], [11, 16], [14, 15], [14, 18], [10, 11, 15]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1794 s_M8_rim_p_1161

theorem s_M8_rim_p_2187 : FcLB (evalCNF [[8, 16], [10, 18], [11, 16], [14, 15], [14, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2186

theorem s_M8_rim_p_2188 : FcLB (evalCNF [[17], [8, 16], [10, 18], [11, 16], [14, 15], [14, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2187

theorem s_M8_rim_p_2189 : FcLB (evalCNF [[8, 16], [8, 17], [11, 16], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2190 : FcLB (evalCNF [[8, 16], [8, 17], [11, 16], [13, 14], [13, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_463 s_M8_rim_p_2189

theorem s_M8_rim_p_2191 : FcLB (evalCNF [[8, 16], [8, 17], [11, 16], [13, 14], [13, 17], [14, 15]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2190

theorem s_M8_rim_p_2192 : FcLB (evalCNF [[10], [8, 16], [8, 17], [11, 16], [13, 14], [13, 17], [14, 15]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2191

theorem s_M8_rim_p_2193 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [11, 16], [13, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2172 s_M8_rim_p_2173

theorem s_M8_rim_p_2194 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2193

theorem s_M8_rim_p_2195 : FcLB (evalCNF [[14], [8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2194

theorem s_M8_rim_p_2196 : FcLB (evalCNF [[10, 15], [10, 18], [13, 17], [14, 15], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2110 s_M8_rim_p_241

theorem s_M8_rim_p_2197 : FcLB (evalCNF [[8, 17], [10, 15], [10, 18], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2196

theorem s_M8_rim_p_2198 : FcLB (evalCNF [[16], [8, 17], [10, 15], [10, 18], [13, 17], [14, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2197

theorem s_M8_rim_p_2199 : FcLB (evalCNF [[10, 18], [13, 17], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2200 : FcLB (evalCNF [[18], [13, 17]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1080

theorem s_M8_rim_p_2201 : FcLB (evalCNF [[10, 18], [13, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2200

theorem s_M8_rim_p_2202 : FcLB (evalCNF [[14], [10, 18], [13, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2201

theorem s_M8_rim_p_2203 : FcLB (evalCNF [[10, 18], [13, 17], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2199 s_M8_rim_p_1458 s_M8_rim_p_2202 s_M8_rim_p_1464 s_M8_rim_p_1465

theorem s_M8_rim_p_2204 : FcLB (evalCNF [[11], [10, 18], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2203

theorem s_M8_rim_p_2205 : FcLB (evalCNF [[8], [11], [10, 18], [13, 17], [14, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2204

theorem s_M8_rim_p_2206 : FcLB (evalCNF [[10, 18], [14, 15], [10, 11, 15], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1178 s_M8_rim_p_1458

theorem s_M8_rim_p_2207 : FcLB (evalCNF [[17], [10, 18], [14, 15], [10, 11, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2206

theorem s_M8_rim_p_2208 : FcLB (evalCNF [[16], [17], [10, 18], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2207

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_2209 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]]) 12 :=
  have hn : isNormCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 8 false = [[16], [17], [10, 18], [14, 15], [10, 11, 15], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[16], [17], [10, 18], [14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 8 true = [[10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 10 false = [[18], [8, 16], [8, 17], [11, 15], [11, 16], [13, 17], [14, 15]] := rfl
  have hn0_10 : isNormCNF [[18], [8, 16], [8, 17], [11, 15], [11, 16], [13, 17], [14, 15]] = true := rfl
  have hr1_10 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 10 true = [[8, 16], [8, 17], [11, 16], [13, 17], [14, 15], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 16], [8, 17], [11, 16], [13, 17], [14, 15], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 11 false = [[16], [8, 17], [10, 15], [10, 18], [13, 17], [14, 15], [13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[16], [8, 17], [10, 15], [10, 18], [13, 17], [14, 15], [13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 11 true = [[8, 16], [8, 17], [10, 18], [13, 17], [14, 15], [13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [8, 17], [10, 18], [13, 17], [14, 15], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 13 false = [[17], [8, 16], [10, 18], [11, 16], [14, 15], [14, 18], [10, 11, 15]] := rfl
  have hn0_13 : isNormCNF [[17], [8, 16], [10, 18], [11, 16], [14, 15], [14, 18], [10, 11, 15]] = true := rfl
  have hr1_13 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 13 true = [[8, 16], [8, 17], [10, 18], [11, 16], [14, 15], [10, 11, 15]] := rfl
  have hn1_13 : isNormCNF [[8, 16], [8, 17], [10, 18], [11, 16], [14, 15], [10, 11, 15]] = true := rfl
  have hr0_14 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 14 false = [[15], [8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [13, 18]] := rfl
  have hn0_14 : isNormCNF [[15], [8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [13, 18]] = true := rfl
  have hr1_14 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 14 true = [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [10, 11, 15]] := rfl
  have hn1_14 : isNormCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [10, 11, 15]] = true := rfl
  have hr0_15 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 15 false = [[14], [8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [8, 16], [8, 17], [10, 11], [10, 18], [11, 16], [13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 15 true = [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [13, 14, 18]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 16 false = [[8], [11], [10, 18], [13, 17], [14, 15], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [10, 18], [13, 17], [14, 15], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 16 true = [[8, 17], [10, 18], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 17], [10, 18], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 17 false = [[8], [13], [10, 18], [11, 16], [14, 15], [10, 11, 15]] := rfl
  have hr1_17 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 17 true = [[8, 16], [10, 18], [11, 16], [14, 15], [10, 11, 15], [13, 14, 18]] := rfl
  have hr0_18 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 18 false = [[10], [8, 16], [8, 17], [11, 16], [13, 14], [13, 17], [14, 15]] := rfl
  have hn0_18 : isNormCNF [[10], [8, 16], [8, 17], [11, 16], [13, 14], [13, 17], [14, 15]] = true := rfl
  have hr1_18 : restrictCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] 18 true = [[8, 16], [8, 17], [11, 16], [13, 17], [14, 15], [10, 11, 15]] := rfl
  have hn1_18 : isNormCNF [[8, 16], [8, 17], [11, 16], [13, 17], [14, 15], [10, 11, 15]] = true := rfl
  cnf_first_gate (vs := [8, 10, 11, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2208) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2208) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2144) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2208) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2208) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2144) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2208) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2208) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2144) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2208) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2208) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2144) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2208) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2208) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2144) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2208) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2208) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2144) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2208) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2208) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2144) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2144)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2176) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2176) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2163) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2163)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2188) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2166) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2188) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2176) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2176) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2163) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2176) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2176) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2163) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2176) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2176) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2163) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2163)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2176) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2176) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2163) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2163)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2188) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2166) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2188) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2198) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2198) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2107) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2198) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2198) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2107) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2107)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2205) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2158) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2205) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2158)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2192) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2150) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2192) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2150)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2188) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2188) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2166) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2188) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2188) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2166) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2188) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2188) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2166) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2166)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2188) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2188) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2166) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2166)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2195) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2170) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2195) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2170)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2205) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2158) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2205) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2158)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2192) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2150) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2192) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2150)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2205) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2158) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2205) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2158)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2192) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2150) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2192) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2150)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2205) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2205) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2158) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2158)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2185) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2157)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2210 : FcLB (evalCNF [[15], [8, 16], [8, 17], [10, 18], [13, 18], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2132

theorem s_M8_rim_p_2211 : FcLB (evalCNF [[14], [8, 16], [8, 17], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2136

theorem s_M8_rim_p_2212 : FcLB (evalCNF [[18], [8, 16], [8, 17], [11, 15], [14, 15], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2105

theorem s_M8_rim_p_2213 : FcLB (evalCNF [[8, 16], [10, 18], [11, 16], [14, 15], [14, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2151

theorem s_M8_rim_p_2214 : FcLB (evalCNF [[17], [8, 16], [10, 18], [11, 16], [14, 15], [14, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2213

theorem s_M8_rim_p_2215 : FcLB (evalCNF [[10, 18], [11, 12], [12, 17], [14, 15], [14, 18], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1471

theorem s_M8_rim_p_2216 : FcLB (evalCNF [[8], [10, 18], [11, 12], [12, 17], [14, 15], [14, 18], [10, 11, 15]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2215

theorem s_M8_rim_p_2217 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [14, 15], [14, 18], [10, 11, 15]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2218 : FcLB (evalCNF [[8, 17], [10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2219 : FcLB (evalCNF [[17], [10, 18], [14, 15], [14, 18], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1161

theorem s_M8_rim_p_2220 : FcLB (evalCNF [[8, 17], [10, 18], [14, 15], [14, 18], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2219

theorem s_M8_rim_p_2221 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 16) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2214 s_M8_rim_p_2216 s_M8_rim_p_2217 s_M8_rim_p_2218 s_M8_rim_p_2220

theorem s_M8_rim_p_2222 : FcLB (evalCNF [[15], [8, 16], [8, 17], [10, 18], [12, 16], [13, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_142

theorem s_M8_rim_p_2223 : FcLB (evalCNF [[8, 16], [8, 17], [12, 16], [13, 14], [12, 13, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_138 s_M8_rim_p_139

theorem s_M8_rim_p_2224 : FcLB (evalCNF [[8, 16], [8, 17], [12, 16], [13, 14], [14, 15], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2223

theorem s_M8_rim_p_2225 : FcLB (evalCNF [[10], [8, 16], [8, 17], [12, 16], [13, 14], [14, 15], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2224

theorem s_M8_rim_p_2226 : FcLB (evalCNF [[8, 16], [8, 17], [10, 15], [10, 18], [12, 16], [12, 13, 17]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2227 : FcLB (evalCNF [[8, 16], [8, 17], [10, 15], [12, 16], [14, 15], [12, 13, 17]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2228 : FcLB (evalCNF [[15], [8, 16], [8, 17], [12, 16], [12, 13, 17]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2100

theorem s_M8_rim_p_2229 : FcLB (evalCNF [[8, 16], [8, 17], [10, 15], [12, 16], [12, 13, 17]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2228

theorem s_M8_rim_p_2230 : FcLB (evalCNF [[8, 16], [8, 17], [10, 15], [10, 18], [12, 16], [14, 15], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 18) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2222 s_M8_rim_p_2225 s_M8_rim_p_2226 s_M8_rim_p_2227 s_M8_rim_p_2229

theorem s_M8_rim_p_2231 : FcLB (evalCNF [[10, 18], [12, 13], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2232 : FcLB (evalCNF [[12, 13], [14, 15], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2233 : FcLB (evalCNF [[10, 18], [12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_544

theorem s_M8_rim_p_2234 : FcLB (evalCNF [[14], [10, 18], [12, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2233

theorem s_M8_rim_p_2235 : FcLB (evalCNF [[13], [14, 15]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1185

theorem s_M8_rim_p_2236 : FcLB (evalCNF [[12, 13], [14, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2235

theorem s_M8_rim_p_2237 : FcLB (evalCNF [[18], [12, 13], [14, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2236

theorem s_M8_rim_p_2238 : FcLB (evalCNF [[14], [18], [12, 13]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1459

theorem s_M8_rim_p_2239 : FcLB (evalCNF [[10, 18], [12, 13], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2231 s_M8_rim_p_2232 s_M8_rim_p_2234 s_M8_rim_p_2237 s_M8_rim_p_2238

theorem s_M8_rim_p_2240 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2241 : FcLB (evalCNF [[10], [11, 12], [12, 13], [13, 14], [14, 15]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2240

theorem s_M8_rim_p_2242 : FcLB (evalCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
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
  have hr1_14 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 14 true = [[10, 18], [11, 12], [12, 13], [10, 11, 15]] := rfl
  have hr0_15 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 15 false = [[14], [10, 11], [10, 18], [11, 12], [12, 13]] := rfl
  have hn0_15 : isNormCNF [[14], [10, 11], [10, 18], [11, 12], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 15 true = [[10, 18], [11, 12], [12, 13], [13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[10, 18], [11, 12], [12, 13], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 18 false = [[10], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hn0_18 : isNormCNF [[10], [11, 12], [12, 13], [13, 14], [14, 15]] = true := rfl
  have hr1_18 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 18 true = [[11, 12], [12, 13], [14, 15], [10, 11, 15]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [12, 13], [14, 15], [10, 11, 15]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14, 15, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2206) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2206)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1467) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2206) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2239) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2206)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1467) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1467) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2239) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2241) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2241) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1452) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1478) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2206) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2206)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2206) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2206)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2241) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2206) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2206)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2241) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2241) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1160) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2243 : FcLB (evalCNF [[10, 18], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2242 s_M8_rim_p_2112

theorem s_M8_rim_p_2244 : FcLB (evalCNF [[8], [10, 18], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2243

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_2245 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  have hn : isNormCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 8 false = [[16], [17], [10, 18], [14, 15], [10, 11, 15], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[16], [17], [10, 18], [14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 8 true = [[10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 10 false = [[18], [8, 16], [8, 17], [11, 15], [14, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_10 : isNormCNF [[18], [8, 16], [8, 17], [11, 15], [14, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 10 true = [[8, 16], [8, 17], [14, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 16], [8, 17], [14, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 11 false = [[8, 16], [8, 17], [10, 15], [10, 18], [12, 16], [14, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hr1_11 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 11 true = [[8, 16], [8, 17], [10, 18], [14, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hr0_12 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 12 false = [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] := rfl
  have hn0_12 : isNormCNF [[8, 16], [8, 17], [10, 18], [11, 16], [13, 17], [14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 12 true = [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 13 false = [[8, 16], [8, 17], [10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_13 : isNormCNF [[8, 16], [8, 17], [10, 18], [12, 17], [14, 15], [14, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 13 true = [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_14 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 14 false = [[15], [8, 16], [8, 17], [10, 18], [13, 18], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [8, 16], [8, 17], [10, 18], [13, 18], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 14 true = [[8, 16], [8, 17], [10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 16], [8, 17], [10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 15 false = [[14], [8, 16], [8, 17], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [8, 16], [8, 17], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 15 true = [[8, 16], [8, 17], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [8, 17], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 16 false = [[8], [10, 18], [11, 12], [14, 15], [10, 11, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [10, 18], [11, 12], [14, 15], [10, 11, 15], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 16 true = [[8, 17], [10, 18], [14, 15], [10, 11, 15], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 17], [10, 18], [14, 15], [10, 11, 15], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 17 false = [[8], [10, 18], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]] := rfl
  have hn0_17 : isNormCNF [[8], [10, 18], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 17 true = [[8, 16], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 18 false = [[10], [8, 16], [8, 17], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[10], [8, 16], [8, 17], [13, 14], [14, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 18 true = [[8, 16], [8, 17], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 16], [8, 17], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [8, 10, 11, 12, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2129) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_12 rfl (le_of_ble rfl) s_M8_rim_p_2209) (fg_km3 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2138) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2209) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2138)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2221) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2123) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2221) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2123)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2210) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2137) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2210) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2137)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2211) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2133) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2211) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2133)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1481) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2114) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1481) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2114)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2106) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2106)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2129) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2129) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2129) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2211) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2133) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2211) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2212) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2129) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2106) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2106)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2230) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2108)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2209) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2209) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2221) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2209) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2209) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2210) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2137)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2211) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2133) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2211) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2209) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2209) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1481) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2114)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2106) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2106)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2221) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2221) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2123) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2123)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2211) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2133) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2211) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2221) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2221) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2123) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2123)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2106) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2106)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2211) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2133) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2211) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2133)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1481) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2114) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1481) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2114)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2106) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2106)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2211) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2211) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2133) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2133)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2211) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2211) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2133) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2133)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2106) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2139) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2106)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2244) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2125)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2246 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2245

theorem s_M8_rim_p_2247 : FcLB (evalCNF [[8, 16], [8, 17], [10, 18], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 16 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2246

theorem s_M8_rim_p_2248 : FcLB (evalCNF [[8, 16], [8, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 17 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2247

theorem s_M8_rim_p_2249 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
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
  have hn1_14 : isNormCNF [[11, 12], [11, 15], [12, 13]] = true := rfl
  have hr0_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 false = [[11], [14], [12, 13]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 true = [[11, 12], [12, 13], [13, 14]] := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1187 rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1184 rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1020 rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1021 rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_25) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1187 rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1187 rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1021 rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1020 rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1021 rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1021 rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1012)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

end FcKernel.Certs
