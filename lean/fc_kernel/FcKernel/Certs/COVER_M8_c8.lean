import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c1
import FcKernel.Certs.COVER_M8_c2
import FcKernel.Certs.COVER_M8_c3
import FcKernel.Certs.COVER_M8_c4
import FcKernel.Certs.COVER_M8_c5
import FcKernel.Certs.COVER_M8_c6
import FcKernel.Certs.COVER_M8_c7

namespace FcKernel.Certs

theorem s_COVER_M8_2000 : FcLB (evalCNF [[1, 9], [4, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1434

theorem s_COVER_M8_2001 : FcLB (evalCNF [[5], [1, 9], [4, 8]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2000

theorem s_COVER_M8_2002 : FcLB (evalCNF [[4], [5, 6]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1067

theorem s_COVER_M8_2003 : FcLB (evalCNF [[4, 8], [5, 6]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2002

theorem s_COVER_M8_2004 : FcLB (evalCNF [[9], [4, 8], [5, 6]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2003

theorem s_COVER_M8_2005 : FcLB (evalCNF [[9], [4, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1595

theorem s_COVER_M8_2006 : FcLB (evalCNF [[5], [9], [4, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2005

theorem s_COVER_M8_2007 : FcLB (evalCNF [[1, 9], [4, 8], [5, 6], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1999 s_COVER_M8_1606 s_COVER_M8_2001 s_COVER_M8_2004 s_COVER_M8_2006

theorem s_COVER_M8_2008 : FcLB (evalCNF [[2], [1, 9], [4, 8], [5, 6], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2007

theorem s_COVER_M8_2009 : FcLB (evalCNF [[1, 2], [1, 9], [4, 8], [5, 6], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2007

theorem s_COVER_M8_2010 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [4, 8], [5, 6], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2008 s_COVER_M8_2009

theorem s_COVER_M8_2011 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [4, 8], [5, 6], [7, 8], [4, 5, 9], [6, 7, 11]]) 12 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1998 s_COVER_M8_2010

theorem s_COVER_M8_2012 : FcLB (evalCNF [[1, 2], [1, 9], [3, 4], [5, 6], [2, 3, 11], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1981

theorem s_COVER_M8_2013 : FcLB (evalCNF [[7], [1, 2], [1, 9], [3, 4], [5, 6], [2, 3, 11], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2012

theorem s_COVER_M8_2014 : FcLB (evalCNF [[3, 11], [7, 8], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2015 : FcLB (evalCNF [[7, 8], [7, 11], [2, 3, 11]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2014

theorem s_COVER_M8_2016 : FcLB (evalCNF [[7, 8], [7, 11], [2, 3, 11], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_35 s_COVER_M8_2015

theorem s_COVER_M8_2017 : FcLB (evalCNF [[1], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2016

theorem s_COVER_M8_2018 : FcLB (evalCNF [[7, 8], [7, 11], [3, 4, 8]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_133

theorem s_COVER_M8_2019 : FcLB (evalCNF [[7, 8], [7, 11], [2, 3, 11], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1883 s_COVER_M8_2018

theorem s_COVER_M8_2020 : FcLB (evalCNF [[1, 2], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2019

theorem s_COVER_M8_2021 : FcLB (evalCNF [[1, 2], [1, 9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2017 s_COVER_M8_2020

theorem s_COVER_M8_2022 : FcLB (evalCNF [[5], [1, 2], [1, 9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2021

theorem s_COVER_M8_2023 : FcLB (evalCNF [[1, 2], [1, 9], [4, 9], [2, 3, 11], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1419

theorem s_COVER_M8_2024 : FcLB (evalCNF [[1, 2], [1, 9], [4, 9], [7, 8], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2023

theorem s_COVER_M8_2025 : FcLB (evalCNF [[6], [1, 2], [1, 9], [4, 9], [7, 8], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2024

theorem s_COVER_M8_2026 : FcLB (evalCNF [[3, 11], [7, 8], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2027 : FcLB (evalCNF [[3, 11], [7, 8], [3, 4, 8], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1904 s_COVER_M8_2026

theorem s_COVER_M8_2028 : FcLB (evalCNF [[3, 11], [4, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1727

theorem s_COVER_M8_2029 : FcLB (evalCNF [[8], [3, 11], [4, 5]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2028

theorem s_COVER_M8_2030 : FcLB (evalCNF [[7, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_43

theorem s_COVER_M8_2031 : FcLB (evalCNF [[4], [7, 8]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2030

theorem s_COVER_M8_2032 : FcLB (evalCNF [[4, 5], [7, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2031

theorem s_COVER_M8_2033 : FcLB (evalCNF [[3], [4, 5], [7, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2032

theorem s_COVER_M8_2034 : FcLB (evalCNF [[3], [8], [4, 5]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1754

theorem s_COVER_M8_2035 : FcLB (evalCNF [[3, 11], [4, 5], [7, 8], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1889 s_COVER_M8_1888 s_COVER_M8_2029 s_COVER_M8_2033 s_COVER_M8_2034

theorem s_COVER_M8_2036 : FcLB (evalCNF [[5], [3, 11], [7, 8], [7, 11], [3, 4, 8]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1883

theorem s_COVER_M8_2037 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2038 : FcLB (evalCNF [[11], [4, 5], [4, 8], [5, 6], [7, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2037

theorem s_COVER_M8_2039 : FcLB (evalCNF [[5, 6], [7, 8], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2040 : FcLB (evalCNF [[3, 11], [7, 8], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2041 : FcLB (evalCNF [[5, 6], [7, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1068

theorem s_COVER_M8_2042 : FcLB (evalCNF [[11], [5, 6], [7, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2041

theorem s_COVER_M8_2043 : FcLB (evalCNF [[7], [3, 11]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1726

theorem s_COVER_M8_2044 : FcLB (evalCNF [[3, 11], [7, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2043

theorem s_COVER_M8_2045 : FcLB (evalCNF [[6], [3, 11], [7, 8]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2044

theorem s_COVER_M8_2046 : FcLB (evalCNF [[6], [7, 8]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2030

theorem s_COVER_M8_2047 : FcLB (evalCNF [[6], [11], [7, 8]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2046

theorem s_COVER_M8_2048 : FcLB (evalCNF [[3, 11], [5, 6], [7, 8], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2039 s_COVER_M8_2040 s_COVER_M8_2042 s_COVER_M8_2045 s_COVER_M8_2047

theorem s_COVER_M8_2049 : FcLB (evalCNF [[5], [3, 8], [3, 11], [7, 8], [6, 7, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_661

theorem s_COVER_M8_2050 : FcLB (evalCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  have hn : isNormCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 3 false = [[11], [4, 5], [4, 8], [5, 6], [7, 8]] := rfl
  have hn0_3 : isNormCNF [[11], [4, 5], [4, 8], [5, 6], [7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 3 true = [[4, 5], [5, 6], [7, 8], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[4, 5], [5, 6], [7, 8], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 4 false = [[5], [3, 8], [3, 11], [7, 8], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [3, 8], [3, 11], [7, 8], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 4 true = [[3, 11], [5, 6], [7, 8], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 11], [5, 6], [7, 8], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 5 false = [[4], [6], [3, 11], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [3, 11], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 5 true = [[3, 11], [7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[3, 11], [7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 6 false = [[5], [3, 11], [7, 8], [7, 11], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [3, 11], [7, 8], [7, 11], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 6 true = [[3, 11], [4, 5], [7, 8], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[3, 11], [4, 5], [7, 8], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 7 false = [[8], [3, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn0_7 : isNormCNF [[8], [3, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr1_7 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 7 true = [[3, 11], [4, 5], [5, 6], [3, 4, 8]] := rfl
  have hn1_7 : isNormCNF [[3, 11], [4, 5], [5, 6], [3, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 8 false = [[7], [3, 4], [3, 11], [4, 5], [5, 6]] := rfl
  have hr1_8 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 8 true = [[3, 11], [4, 5], [5, 6], [6, 7, 11]] := rfl
  have hr0_11 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 11 false = [[3], [4, 5], [5, 6], [6, 7], [7, 8]] := rfl
  have hn0_11 : isNormCNF [[3], [4, 5], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr1_11 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 11 true = [[4, 5], [5, 6], [7, 8], [3, 4, 8]] := rfl
  have hn1_11 : isNormCNF [[4, 5], [5, 6], [7, 8], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 7, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2038) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2038) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2038) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2027) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2038) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2038) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2049) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2027) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2048) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2027)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2036) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2035) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2036) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2035)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2036) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2035) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2027) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2027)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2027) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2027)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2027) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2027)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1901) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2051 : FcLB (evalCNF [[4, 5], [4, 8], [5, 6], [6, 7], [7, 8]]) 7 :=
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
  cnf_first_gate (vs := [4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1454 rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1450)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1457 rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1926 rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1927 rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1050) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1454 rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1450)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1454 rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1450)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1454 rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1450) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1450)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1457 rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1448)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1927 rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1448) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1927 rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1451) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1646)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2052 : FcLB (evalCNF [[4, 5], [5, 6], [6, 7], [7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2051

theorem s_COVER_M8_2053 : FcLB (evalCNF [[4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2052

theorem s_COVER_M8_2054 : FcLB (evalCNF [[4, 5], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2050 s_COVER_M8_2053

theorem s_COVER_M8_2055 : FcLB (evalCNF [[1], [4, 5], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2054

theorem s_COVER_M8_2056 : FcLB (evalCNF [[6], [1, 2], [1, 9], [4, 9], [7, 8], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2024

theorem s_COVER_M8_2057 : FcLB (evalCNF [[3, 11], [7, 8], [3, 4, 8], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1000 s_COVER_M8_2040

theorem s_COVER_M8_2058 : FcLB (evalCNF [[5, 6], [7, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2046

theorem s_COVER_M8_2059 : FcLB (evalCNF [[11], [5, 6], [7, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2058

theorem s_COVER_M8_2060 : FcLB (evalCNF [[6], [3, 11]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1726

theorem s_COVER_M8_2061 : FcLB (evalCNF [[3, 11], [5, 6]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2060

theorem s_COVER_M8_2062 : FcLB (evalCNF [[7], [3, 11], [5, 6]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2061

theorem s_COVER_M8_2063 : FcLB (evalCNF [[7], [11], [5, 6]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1068

theorem s_COVER_M8_2064 : FcLB (evalCNF [[3, 11], [5, 6], [7, 8], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1934 s_COVER_M8_1949 s_COVER_M8_2059 s_COVER_M8_2062 s_COVER_M8_2063

theorem s_COVER_M8_2065 : FcLB (evalCNF [[3, 11], [4, 5], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2066 : FcLB (evalCNF [[8], [3, 11], [4, 5], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2065

theorem s_COVER_M8_2067 : FcLB (evalCNF [[3, 11], [4, 5], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2068 : FcLB (evalCNF [[3, 11], [4, 5]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1754

theorem s_COVER_M8_2069 : FcLB (evalCNF [[8], [3, 11], [4, 5]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2068

theorem s_COVER_M8_2070 : FcLB (evalCNF [[3], [7, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2030

theorem s_COVER_M8_2071 : FcLB (evalCNF [[3, 11], [7, 8]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2070

theorem s_COVER_M8_2072 : FcLB (evalCNF [[4], [3, 11], [7, 8]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2071

theorem s_COVER_M8_2073 : FcLB (evalCNF [[4], [8], [3, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1727

theorem s_COVER_M8_2074 : FcLB (evalCNF [[3, 11], [4, 5], [7, 8], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2067 s_COVER_M8_2026 s_COVER_M8_2069 s_COVER_M8_2072 s_COVER_M8_2073

theorem s_COVER_M8_2075 : FcLB (evalCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  have hn : isNormCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 3 false = [[11], [4, 5], [4, 8], [5, 6], [7, 8]] := rfl
  have hn0_3 : isNormCNF [[11], [4, 5], [4, 8], [5, 6], [7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 3 true = [[4, 5], [5, 6], [7, 8], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[4, 5], [5, 6], [7, 8], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 4 false = [[5], [3, 8], [3, 11], [7, 8], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[5], [3, 8], [3, 11], [7, 8], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 4 true = [[3, 11], [5, 6], [7, 8], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 11], [5, 6], [7, 8], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 5 false = [[4], [6], [3, 11], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [3, 11], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 5 true = [[3, 11], [7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[3, 11], [7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 6 false = [[5], [3, 11], [7, 8], [7, 11], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [3, 11], [7, 8], [7, 11], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 6 true = [[3, 11], [4, 5], [7, 8], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[3, 11], [4, 5], [7, 8], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 7 false = [[8], [3, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn0_7 : isNormCNF [[8], [3, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr1_7 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 7 true = [[3, 11], [4, 5], [5, 6], [3, 4, 8]] := rfl
  have hn1_7 : isNormCNF [[3, 11], [4, 5], [5, 6], [3, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 8 false = [[7], [3, 4], [3, 11], [4, 5], [5, 6]] := rfl
  have hn0_8 : isNormCNF [[7], [3, 4], [3, 11], [4, 5], [5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 8 true = [[3, 11], [4, 5], [5, 6], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[3, 11], [4, 5], [5, 6], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 11 false = [[3], [4, 5], [5, 6], [6, 7], [7, 8]] := rfl
  have hr1_11 : restrictCNF [[3, 11], [4, 5], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] 11 true = [[4, 5], [5, 6], [7, 8], [3, 4, 8]] := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 7, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2057) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2057)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1909) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1887) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1887)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2049) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2057) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2064) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2057)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2049) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2049) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2064) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2064)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2066) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2066) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2036) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2074) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2057) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2057)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2066) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2057) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2057)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2057) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2057)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2066) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2066) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1886)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1954) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1899)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1903) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1882)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2076 : FcLB (evalCNF [[6], [3, 8], [3, 11], [7, 8]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1004

theorem s_COVER_M8_2077 : FcLB (evalCNF [[3, 8], [3, 11], [5, 6], [7, 8], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2076 s_COVER_M8_661

theorem s_COVER_M8_2078 : FcLB (evalCNF [[3, 11], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2077 s_COVER_M8_2048

theorem s_COVER_M8_2079 : FcLB (evalCNF [[3, 11], [5, 6], [7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2075 s_COVER_M8_2078

theorem s_COVER_M8_2080 : FcLB (evalCNF [[1], [3, 11], [5, 6], [7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2079

theorem s_COVER_M8_2081 : FcLB (evalCNF [[1, 2], [1, 9], [5, 6], [5, 9], [6, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_647

theorem s_COVER_M8_2082 : FcLB (evalCNF [[1, 2], [1, 9], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2081

theorem s_COVER_M8_2083 : FcLB (evalCNF [[8], [1, 2], [1, 9], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2082

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_2084 : FcLB (evalCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]]) 14 :=
  have hn : isNormCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 1 false = [[2], [9], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [5, 6], [7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 1 true = [[5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 2 false = [[1], [3, 11], [5, 6], [7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 11], [5, 6], [7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 2 true = [[1, 9], [5, 6], [7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [5, 6], [7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 3 false = [[1, 2], [1, 9], [2, 11], [4, 8], [5, 6], [7, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn0_3 : isNormCNF [[1, 2], [1, 9], [2, 11], [4, 8], [5, 6], [7, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 3 true = [[1, 2], [1, 9], [5, 6], [7, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 9], [5, 6], [7, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 4 false = [[1, 2], [1, 9], [3, 8], [5, 6], [5, 9], [7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 4 true = [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 5 false = [[6], [1, 2], [1, 9], [4, 9], [7, 8], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [1, 2], [1, 9], [4, 9], [7, 8], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 5 true = [[1, 2], [1, 9], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 6 false = [[5], [1, 2], [1, 9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [1, 2], [1, 9], [7, 8], [7, 11], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 6 true = [[1, 2], [1, 9], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 9], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 7 false = [[8], [1, 2], [1, 9], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[8], [1, 2], [1, 9], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 7 true = [[1, 2], [1, 9], [5, 6], [2, 3, 11], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 9], [5, 6], [2, 3, 11], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 8 false = [[7], [1, 2], [1, 9], [3, 4], [5, 6], [2, 3, 11], [4, 5, 9]] := rfl
  have hn0_8 : isNormCNF [[7], [1, 2], [1, 9], [3, 4], [5, 6], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 8 true = [[1, 2], [1, 9], [5, 6], [2, 3, 11], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 9], [5, 6], [2, 3, 11], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 9 false = [[1], [4, 5], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[1], [4, 5], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 9 true = [[1, 2], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 11 false = [[1, 2], [1, 9], [2, 3], [5, 6], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[1, 2], [1, 9], [2, 3], [5, 6], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 9], [5, 6], [7, 8], [2, 3, 11], [3, 4, 8], [4, 5, 9], [6, 7, 11]] 11 true = [[1, 2], [1, 9], [5, 6], [7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 9], [5, 6], [7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2080) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1932) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1970) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1970)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2011) (fg_km4 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2011) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2011) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1970)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1947) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1947)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2056) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1987) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2056) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1987)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2022) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1995) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1970) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1970)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1983) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1983)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1974) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1974)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2055) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1997) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2055) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1997)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1970)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2011) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2080) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2011) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1932)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1947) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1947)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2056) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1987) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2056) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1987)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2022) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1995) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2022) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1995)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1983) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1983)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1974) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1974)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2055) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1997) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2055) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1997)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2080) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1932)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1947) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2011) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2011) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2025) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1987)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2011) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2011) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2022) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1995)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1983) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2011) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2011) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1974)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2055) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1997) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2055) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1997)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2011) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2011) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2011)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1947) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1947) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1947) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1947) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1947) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1314) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1947) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1947)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2056) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2056) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1987) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1987)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1983) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2056) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2056) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1987) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1987)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2055) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1997) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2055) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1997)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2056) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2056) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1987) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1987)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1983) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1983)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1974) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1974)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2055) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1997) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2055) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1997)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2022) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1995)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1983) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1983) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2083) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1983) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1983)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2055) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1997) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2055) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1997)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1447) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1974)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2055) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2055) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1997) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1997)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2085 : FcLB (evalCNF [[0, 7], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_996

theorem s_COVER_M8_2086 : FcLB (evalCNF [[0, 7], [5, 6], [0, 1, 9], [4, 5, 9], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2085

theorem s_COVER_M8_2087 : FcLB (evalCNF [[0, 7], [1, 2], [5, 6], [0, 1, 9], [4, 5, 9], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2086

theorem s_COVER_M8_2088 : FcLB (evalCNF [[0, 1], [1, 2], [2, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2089 : FcLB (evalCNF [[0], [11], [1, 2]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_810

theorem s_COVER_M8_2090 : FcLB (evalCNF [[2, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_14

theorem s_COVER_M8_2091 : FcLB (evalCNF [[1], [2, 11]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2090

theorem s_COVER_M8_2092 : FcLB (evalCNF [[1], [7], [2, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2091

theorem s_COVER_M8_2093 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]]) 7 :=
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
  cnf_first_gate (vs := [0, 1, 2, 7, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1355 rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1349)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1354 rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2089 rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2092 rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1352)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1354 rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2089 rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1355 rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1349)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1354 rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1351)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1354 rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1351)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2089 rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1348) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2088)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2094 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 11], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2093

theorem s_COVER_M8_2095 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3, 11], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2094

theorem s_COVER_M8_2096 : FcLB (evalCNF [[0, 7], [1, 2], [0, 1, 9], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2095

theorem s_COVER_M8_2097 : FcLB (evalCNF [[0, 7], [1, 2], [5, 6], [0, 1, 9], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2096

theorem s_COVER_M8_2098 : FcLB (evalCNF [[3, 4], [4, 5], [5, 6], [2, 3, 11], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1736

theorem s_COVER_M8_2099 : FcLB (evalCNF [[3, 4], [5, 6], [2, 3, 11], [4, 5, 9], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2098

theorem s_COVER_M8_2100 : FcLB (evalCNF [[1, 2], [3, 4], [5, 6], [2, 3, 11], [4, 5, 9], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2099

theorem s_COVER_M8_2101 : FcLB (evalCNF [[3, 4], [5, 6], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2102 : FcLB (evalCNF [[1, 9], [5, 6], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2103 : FcLB (evalCNF [[3, 4], [5, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1756

theorem s_COVER_M8_2104 : FcLB (evalCNF [[9], [3, 4], [5, 6]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2103

theorem s_COVER_M8_2105 : FcLB (evalCNF [[5], [1, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1976

theorem s_COVER_M8_2106 : FcLB (evalCNF [[1, 9], [5, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2105

theorem s_COVER_M8_2107 : FcLB (evalCNF [[4], [1, 9], [5, 6]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2106

theorem s_COVER_M8_2108 : FcLB (evalCNF [[4], [9], [5, 6]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1608

theorem s_COVER_M8_2109 : FcLB (evalCNF [[1, 9], [3, 4], [5, 6], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2101 s_COVER_M8_2102 s_COVER_M8_2104 s_COVER_M8_2107 s_COVER_M8_2108

theorem s_COVER_M8_2110 : FcLB (evalCNF [[3, 4], [5, 6], [0, 1, 9], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2109

theorem s_COVER_M8_2111 : FcLB (evalCNF [[0, 7], [3, 4], [5, 6], [0, 1, 9], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2110

theorem s_COVER_M8_2112 : FcLB (evalCNF [[0, 9], [5, 6], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2113 : FcLB (evalCNF [[5], [0, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_59

theorem s_COVER_M8_2114 : FcLB (evalCNF [[0, 9], [5, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2113

theorem s_COVER_M8_2115 : FcLB (evalCNF [[4], [0, 9], [5, 6]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2114

theorem s_COVER_M8_2116 : FcLB (evalCNF [[0, 9], [3, 4], [5, 6], [4, 5, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2101 s_COVER_M8_2112 s_COVER_M8_2104 s_COVER_M8_2115 s_COVER_M8_2108

theorem s_COVER_M8_2117 : FcLB (evalCNF [[3, 4], [5, 6], [0, 1, 9], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2116

theorem s_COVER_M8_2118 : FcLB (evalCNF [[1, 2], [3, 4], [5, 6], [0, 1, 9], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2117

theorem s_COVER_M8_2119 : FcLB (evalCNF [[0], [3, 4], [5, 6], [4, 5, 9]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2101

theorem s_COVER_M8_2120 : FcLB (evalCNF [[0, 7], [3, 4], [5, 6], [4, 5, 9]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2119

theorem s_COVER_M8_2121 : FcLB (evalCNF [[1], [0, 7], [3, 4], [5, 6], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2120

theorem s_COVER_M8_2122 : FcLB (evalCNF [[2], [3, 4], [5, 6], [4, 5, 9]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2101

theorem s_COVER_M8_2123 : FcLB (evalCNF [[1, 2], [3, 4], [5, 6], [4, 5, 9]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2122

theorem s_COVER_M8_2124 : FcLB (evalCNF [[0], [1, 2], [3, 4], [5, 6], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2123

theorem s_COVER_M8_2125 : FcLB (evalCNF [[3, 4], [5, 6], [4, 5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2126 : FcLB (evalCNF [[1], [3, 4], [5, 6], [4, 5, 9]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2125

theorem s_COVER_M8_2127 : FcLB (evalCNF [[0], [1], [3, 4], [5, 6], [4, 5, 9]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2126

theorem s_COVER_M8_2128 : FcLB (evalCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [4, 5, 9]]) 11 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2111 s_COVER_M8_2118 s_COVER_M8_2121 s_COVER_M8_2124 s_COVER_M8_2127

theorem s_COVER_M8_2129 : FcLB (evalCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]]) 7 :=
  have hn : isNormCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 false = [[7], [9], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 true = [[5, 6], [5, 9], [6, 7]] := rfl
  have hr0_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 false = [[6], [9], [0, 7]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [0, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 true = [[0, 7], [0, 9], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [0, 9], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 false = [[5], [7], [0, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 true = [[0, 7], [0, 9], [5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [0, 9], [5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 false = [[0], [6], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 true = [[0, 9], [5, 6], [5, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [5, 6], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 false = [[0], [5], [6, 7]] := rfl
  have hn0_9 : isNormCNF [[0], [5], [6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 true = [[0, 7], [5, 6], [6, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [5, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_993 rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_993 rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_993 rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_993 rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_260)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_990 rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_986)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_990 rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_986)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_990 rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_986)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_994 rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_989 rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_987)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_994 rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_985)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2130 : FcLB (evalCNF [[0, 7], [0, 9], [5, 6], [6, 7], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2129

theorem s_COVER_M8_2131 : FcLB (evalCNF [[0, 7], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2130

theorem s_COVER_M8_2132 : FcLB (evalCNF [[0, 7], [5, 6], [0, 1, 9], [4, 5, 9], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2131

theorem s_COVER_M8_2133 : FcLB (evalCNF [[0, 7], [3, 4], [5, 6], [0, 1, 9], [4, 5, 9], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2132

theorem s_COVER_M8_2134 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]]) 7 :=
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
  have hr0_11 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 11 false = [[2], [7], [0, 1]] := rfl
  have hn0_11 : isNormCNF [[2], [7], [0, 1]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 11], [7, 11]] 11 true = [[0, 1], [0, 7], [1, 2]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 7], [1, 2]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2092 rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1352)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1354 rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2089 rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2092 rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1352) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1352)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1354 rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1351)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2089 rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1355 rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1349) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1349)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2089 rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2088)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1354 rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1351) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1351)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2089 rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1559) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2088) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2088)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2135 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2134

theorem s_COVER_M8_2136 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3, 11], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2135

theorem s_COVER_M8_2137 : FcLB (evalCNF [[0, 7], [1, 2], [0, 1, 9], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2136

theorem s_COVER_M8_2138 : FcLB (evalCNF [[0, 7], [1, 2], [3, 4], [0, 1, 9], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2137

theorem s_COVER_M8_2139 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 false = [[2], [9], [3, 4]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 4]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 true = [[2, 3], [3, 4], [4, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 false = [[1], [3], [4, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [4, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 true = [[1, 9], [3, 4], [4, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 4], [4, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 false = [[2], [4], [1, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 true = [[1, 2], [1, 9], [4, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 9], [4, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 false = [[3], [9], [1, 2]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [1, 2]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 true = [[1, 2], [1, 9], [2, 3]] := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 false = [[1], [4], [2, 3]] := rfl
  have hn0_9 : isNormCNF [[1], [4], [2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 true = [[1, 2], [2, 3], [3, 4]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 4]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1412 rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1407)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1412 rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1975 rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1412 rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1407)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1978 rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1408)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1975 rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1415 rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1406)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1975 rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1978 rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1408)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1975 rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_430)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2140 : FcLB (evalCNF [[1, 2], [2, 3], [3, 4], [4, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2139

theorem s_COVER_M8_2141 : FcLB (evalCNF [[1, 2], [2, 3], [3, 4], [0, 1, 9], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2140

theorem s_COVER_M8_2142 : FcLB (evalCNF [[1, 2], [3, 4], [0, 1, 9], [2, 3, 11], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2141

theorem s_COVER_M8_2143 : FcLB (evalCNF [[0, 7], [1, 2], [3, 4], [0, 1, 9], [2, 3, 11], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2142

theorem s_COVER_M8_2144 : FcLB (evalCNF [[1, 2], [3, 4], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2145 : FcLB (evalCNF [[1, 2], [3, 4]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1989

theorem s_COVER_M8_2146 : FcLB (evalCNF [[11], [1, 2], [3, 4]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2145

theorem s_COVER_M8_2147 : FcLB (evalCNF [[1, 2], [6, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_882

theorem s_COVER_M8_2148 : FcLB (evalCNF [[3], [1, 2], [6, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2147

theorem s_COVER_M8_2149 : FcLB (evalCNF [[1, 2], [3, 4], [6, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2144 s_COVER_M8_802 s_COVER_M8_2146 s_COVER_M8_2148 s_COVER_M8_246

theorem s_COVER_M8_2150 : FcLB (evalCNF [[1, 2], [3, 4], [2, 3, 11], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2149

theorem s_COVER_M8_2151 : FcLB (evalCNF [[0, 7], [1, 2], [3, 4], [2, 3, 11], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2150

theorem s_COVER_M8_2152 : FcLB (evalCNF [[1, 2], [3, 4], [7, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2144 s_COVER_M8_240 s_COVER_M8_2146 s_COVER_M8_245 s_COVER_M8_246

theorem s_COVER_M8_2153 : FcLB (evalCNF [[1, 2], [3, 4], [2, 3, 11], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2152

theorem s_COVER_M8_2154 : FcLB (evalCNF [[1, 2], [3, 4], [5, 6], [2, 3, 11], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2153

theorem s_COVER_M8_2155 : FcLB (evalCNF [[7], [1, 2], [3, 4], [2, 3, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2144

theorem s_COVER_M8_2156 : FcLB (evalCNF [[0, 7], [1, 2], [3, 4], [2, 3, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2155

theorem s_COVER_M8_2157 : FcLB (evalCNF [[6], [0, 7], [1, 2], [3, 4], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2156

theorem s_COVER_M8_2158 : FcLB (evalCNF [[5], [1, 2], [3, 4], [2, 3, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2144

theorem s_COVER_M8_2159 : FcLB (evalCNF [[1, 2], [3, 4], [5, 6], [2, 3, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2158

theorem s_COVER_M8_2160 : FcLB (evalCNF [[7], [1, 2], [3, 4], [5, 6], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2159

theorem s_COVER_M8_2161 : FcLB (evalCNF [[1, 2], [3, 4], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2162 : FcLB (evalCNF [[6], [1, 2], [3, 4], [2, 3, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2161

theorem s_COVER_M8_2163 : FcLB (evalCNF [[6], [7], [1, 2], [3, 4], [2, 3, 11]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2162

theorem s_COVER_M8_2164 : FcLB (evalCNF [[0, 7], [1, 2], [3, 4], [5, 6], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2151 s_COVER_M8_2154 s_COVER_M8_2157 s_COVER_M8_2160 s_COVER_M8_2163

theorem s_COVER_M8_2165 : FcLB (evalCNF [[1, 2], [2, 3], [3, 4], [0, 1, 9], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1980

theorem s_COVER_M8_2166 : FcLB (evalCNF [[1, 2], [3, 4], [0, 1, 9], [2, 3, 11], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2165

theorem s_COVER_M8_2167 : FcLB (evalCNF [[1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2166

theorem s_COVER_M8_2168 : FcLB (evalCNF [[0, 7], [1, 2], [2, 11], [0, 1, 9], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2094

theorem s_COVER_M8_2169 : FcLB (evalCNF [[0, 7], [1, 2], [2, 11], [5, 6], [0, 1, 9], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2168

theorem s_COVER_M8_2170 : FcLB (evalCNF [[4], [0, 7], [1, 2], [2, 11], [5, 6], [0, 1, 9], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2169

theorem s_COVER_M8_2171 : FcLB (evalCNF [[4], [0, 1], [0, 7], [1, 2], [2, 3]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1552

theorem s_COVER_M8_2172 : FcLB (evalCNF [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2171

theorem s_COVER_M8_2173 : FcLB (evalCNF [[0], [3, 4], [4, 5], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1584

theorem s_COVER_M8_2174 : FcLB (evalCNF [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2173

theorem s_COVER_M8_2175 : FcLB (evalCNF [[3], [0, 7], [4, 5], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1577

theorem s_COVER_M8_2176 : FcLB (evalCNF [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2175

theorem s_COVER_M8_2177 : FcLB (evalCNF [[1], [2, 3], [3, 4], [4, 5], [5, 6]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1653

theorem s_COVER_M8_2178 : FcLB (evalCNF [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2177

theorem s_COVER_M8_2179 : FcLB (evalCNF [[5], [0, 1], [1, 2], [2, 3], [3, 4]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1548

theorem s_COVER_M8_2180 : FcLB (evalCNF [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2179

theorem s_COVER_M8_2181 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 11 :=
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
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2180 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1572) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1572)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2172 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2180 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2174 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1558)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2180 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1568) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1568)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1558)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2180 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1581 rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1558) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1558)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1554) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1554)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2180 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2172 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2180 rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1550) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1563) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1563)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2182 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [3, 4], [4, 5], [5, 6], [2, 3, 11], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2181

theorem s_COVER_M8_2183 : FcLB (evalCNF [[0, 7], [1, 2], [7, 11], [0, 1, 9], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2135

theorem s_COVER_M8_2184 : FcLB (evalCNF [[0, 7], [1, 2], [3, 4], [7, 11], [0, 1, 9], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2183

theorem s_COVER_M8_2185 : FcLB (evalCNF [[5], [0, 7], [1, 2], [3, 4], [7, 11], [0, 1, 9], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2184

theorem s_COVER_M8_2186 : FcLB (evalCNF [[1, 2], [3, 4], [4, 9], [0, 1, 9], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2140

theorem s_COVER_M8_2187 : FcLB (evalCNF [[0, 7], [1, 2], [3, 4], [4, 9], [0, 1, 9], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2186

theorem s_COVER_M8_2188 : FcLB (evalCNF [[6], [0, 7], [1, 2], [3, 4], [4, 9], [0, 1, 9], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2187

theorem s_COVER_M8_2189 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]]) 7 :=
  have hn : isNormCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 false = [[4], [11], [5, 6]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 true = [[4, 5], [5, 6], [6, 11]] := rfl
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
  have hn1_11 : isNormCNF [[3, 4], [4, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1733 rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1724)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1733 rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1724)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1733 rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1724)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1733 rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1724)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1734 rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1722)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1731 rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1734 rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1722) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1722)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1731 rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1723)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1728 rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1725) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1725)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1731 rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1723) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1723)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_2190 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2189

theorem s_COVER_M8_2191 : FcLB (evalCNF [[3, 4], [3, 11], [5, 6], [4, 5, 9], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2190

theorem s_COVER_M8_2192 : FcLB (evalCNF [[0, 7], [3, 4], [3, 11], [5, 6], [4, 5, 9], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2191

theorem s_COVER_M8_2193 : FcLB (evalCNF [[1], [0, 7], [3, 4], [3, 11], [5, 6], [4, 5, 9], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2192

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_2194 : FcLB (evalCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]]) 14 :=
  have hn : isNormCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 0 false = [[7], [1, 2], [1, 9], [3, 4], [5, 6], [2, 3, 11], [4, 5, 9]] := rfl
  have hn0_0 : isNormCNF [[7], [1, 2], [1, 9], [3, 4], [5, 6], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 0 true = [[1, 2], [3, 4], [5, 6], [2, 3, 11], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [3, 4], [5, 6], [2, 3, 11], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 1 false = [[2], [0, 7], [0, 9], [3, 4], [5, 6], [4, 5, 9], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 7], [0, 9], [3, 4], [5, 6], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 1 true = [[0, 7], [3, 4], [5, 6], [2, 3, 11], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [3, 4], [5, 6], [2, 3, 11], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 2 false = [[1], [0, 7], [3, 4], [3, 11], [5, 6], [4, 5, 9], [6, 7, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [0, 7], [3, 4], [3, 11], [5, 6], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 2 true = [[0, 7], [3, 4], [5, 6], [0, 1, 9], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [3, 4], [5, 6], [0, 1, 9], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 3 false = [[4], [0, 7], [1, 2], [2, 11], [5, 6], [0, 1, 9], [6, 7, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [0, 7], [1, 2], [2, 11], [5, 6], [0, 1, 9], [6, 7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 3 true = [[0, 7], [1, 2], [5, 6], [0, 1, 9], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [1, 2], [5, 6], [0, 1, 9], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 4 false = [[3], [0, 7], [1, 2], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]] := rfl
  have hr1_4 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 4 true = [[0, 7], [1, 2], [5, 6], [0, 1, 9], [2, 3, 11], [6, 7, 11]] := rfl
  have hr0_5 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 5 false = [[6], [0, 7], [1, 2], [3, 4], [4, 9], [0, 1, 9], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 7], [1, 2], [3, 4], [4, 9], [0, 1, 9], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 5 true = [[0, 7], [1, 2], [3, 4], [0, 1, 9], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [1, 2], [3, 4], [0, 1, 9], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 6 false = [[5], [0, 7], [1, 2], [3, 4], [7, 11], [0, 1, 9], [2, 3, 11]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 7], [1, 2], [3, 4], [7, 11], [0, 1, 9], [2, 3, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 6 true = [[0, 7], [1, 2], [3, 4], [0, 1, 9], [2, 3, 11], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [1, 2], [3, 4], [0, 1, 9], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 7 false = [[0], [1, 2], [3, 4], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [1, 2], [3, 4], [5, 6], [6, 11], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 7 true = [[1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 9 false = [[0, 1], [0, 7], [1, 2], [3, 4], [4, 5], [5, 6], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [0, 7], [1, 2], [3, 4], [4, 5], [5, 6], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 9 true = [[0, 7], [1, 2], [3, 4], [5, 6], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [1, 2], [3, 4], [5, 6], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 11 false = [[0, 7], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]] := rfl
  have hn0_11 : isNormCNF [[0, 7], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7], [0, 1, 9], [4, 5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [2, 3, 11], [4, 5, 9], [6, 7, 11]] 11 true = [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [4, 5, 9]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [1, 2], [3, 4], [5, 6], [0, 1, 9], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2100) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2100)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2193) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2133) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2193) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2133)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2087) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2087)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2097) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2097)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2138) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2100) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2100) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2013) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2100) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2100)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2193) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2133) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2193) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2133)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2087) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2087)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2097) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2097)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2138) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2138)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2185) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2143) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2185) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2143)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1826) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2167) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1826) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2167)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2164) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2164)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2087) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2087)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2097) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2097)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2138) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2193) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2193) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2133) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2193) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2193) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2133) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2193) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2193) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2133) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2133)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2097) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2097)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2138) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2087) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2087)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2087) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2087)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2170) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2087) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2087)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2097) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2097)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2097) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2097)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2097) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2097)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2097) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2097)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2097) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2097)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2138) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2138) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2138) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2138)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1826) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2167) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1826) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2167)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2164) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2182) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2164)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1826) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1826) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2167) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2167)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1678) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2128)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2195 : FcLB (evalCNF [[0, 1], [1, 2], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1078

theorem s_COVER_M8_2196 : FcLB (evalCNF [[0, 1], [1, 2], [4, 5], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2195

theorem s_COVER_M8_2197 : FcLB (evalCNF [[4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2053

theorem s_COVER_M8_2198 : FcLB (evalCNF [[0, 1], [4, 5], [5, 6], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2197

theorem s_COVER_M8_2199 : FcLB (evalCNF [[4, 5], [5, 6], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1922

theorem s_COVER_M8_2200 : FcLB (evalCNF [[1, 2], [4, 5], [5, 6], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2199

theorem s_COVER_M8_2201 : FcLB (evalCNF [[7], [3, 4], [4, 5], [5, 6]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1751

theorem s_COVER_M8_2202 : FcLB (evalCNF [[3, 4], [4, 5], [5, 6], [6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2203 : FcLB (evalCNF [[0, 7], [3, 4], [4, 5], [5, 6], [6, 7]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2201 s_COVER_M8_2202

theorem s_COVER_M8_2204 : FcLB (evalCNF [[0, 1], [0, 7], [3, 4], [4, 5], [5, 6], [6, 7]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2203

theorem s_COVER_M8_2205 : FcLB (evalCNF [[2, 3], [3, 4], [4, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2206 : FcLB (evalCNF [[1], [2, 3], [3, 4], [4, 5]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2205

theorem s_COVER_M8_2207 : FcLB (evalCNF [[1, 2], [2, 3], [3, 4], [4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2208 : FcLB (evalCNF [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2206 s_COVER_M8_2207

theorem s_COVER_M8_2209 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2208

theorem s_COVER_M8_2210 : FcLB (evalCNF [[2], [3, 4], [4, 5], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2202

theorem s_COVER_M8_2211 : FcLB (evalCNF [[0], [2], [3, 4], [4, 5], [5, 6], [6, 7]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2210

theorem s_COVER_M8_2212 : FcLB (evalCNF [[6], [0, 1], [0, 7], [1, 2], [2, 3]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1561

theorem s_COVER_M8_2213 : FcLB (evalCNF [[4], [6], [0, 1], [0, 7], [1, 2], [2, 3]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2212

theorem s_COVER_M8_2214 : FcLB (evalCNF [[2], [0, 1], [0, 7], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1660

theorem s_COVER_M8_2215 : FcLB (evalCNF [[2], [4], [0, 1], [0, 7], [5, 6], [6, 7]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2214

theorem s_COVER_M8_2216 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 11 :=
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
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2178 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2211 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2180 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2211 rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1658) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1658)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2176 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2215 rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1650)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2180 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1676 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2180 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2213 rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1667) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1667)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2180 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2217 : FcLB (evalCNF [[0, 1], [1, 2], [2, 3], [4, 5], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2216

theorem s_COVER_M8_2218 : FcLB (evalCNF [[7], [2, 3], [3, 4], [4, 5], [5, 6]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1544

theorem s_COVER_M8_2219 : FcLB (evalCNF [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2218

theorem s_COVER_M8_2220 : FcLB (evalCNF [[7], [0, 1], [1, 2], [2, 3], [3, 4]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1539

theorem s_COVER_M8_2221 : FcLB (evalCNF [[5], [7], [0, 1], [1, 2], [2, 3], [3, 4]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2220

theorem s_COVER_M8_2222 : FcLB (evalCNF [[0], [1, 2], [2, 3], [3, 4], [4, 5]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2207

theorem s_COVER_M8_2223 : FcLB (evalCNF [[0], [6], [1, 2], [2, 3], [3, 4], [4, 5]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2222

theorem s_COVER_M8_2224 : FcLB (evalCNF [[1], [0, 7], [4, 5], [5, 6], [6, 7]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1648

theorem s_COVER_M8_2225 : FcLB (evalCNF [[1], [3], [0, 7], [4, 5], [5, 6], [6, 7]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2224

theorem s_COVER_M8_2226 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 false = [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] 0 true = [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]] := rfl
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
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2219 rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1670) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1670)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2174 rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1546)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2174 rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1546)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2221 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1546) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2225 rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2204) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2204)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2172 rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2221 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1650) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1583 rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1662)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1662) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2221 rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2209)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1541) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2223 rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2209) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1655)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2227 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [3, 4], [4, 5], [5, 6], [2, 3, 11], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2226

theorem s_COVER_M8_2228 : FcLB (evalCNF [[0, 1], [1, 2], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1360

theorem s_COVER_M8_2229 : FcLB (evalCNF [[0, 1], [1, 2], [5, 6], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2228

theorem s_COVER_M8_2230 : FcLB (evalCNF [[0, 1], [1, 2], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1079

theorem s_COVER_M8_2231 : FcLB (evalCNF [[11], [0, 8], [4, 5], [4, 8], [5, 6]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1854

theorem s_COVER_M8_2232 : FcLB (evalCNF [[1], [11], [0, 8], [4, 5], [4, 8], [5, 6]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2231

theorem s_COVER_M8_2233 : FcLB (evalCNF [[2], [4, 5], [4, 8], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1781

theorem s_COVER_M8_2234 : FcLB (evalCNF [[0], [2], [4, 5], [4, 8], [5, 6], [6, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2233

theorem s_COVER_M8_2235 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2236 : FcLB (evalCNF [[4], [0, 1], [0, 8], [1, 2], [2, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2235

theorem s_COVER_M8_2237 : FcLB (evalCNF [[4], [6], [0, 1], [0, 8], [1, 2], [2, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2236

theorem s_COVER_M8_2238 : FcLB (evalCNF [[11], [0, 1], [0, 8], [1, 2], [4, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1859

theorem s_COVER_M8_2239 : FcLB (evalCNF [[5], [11], [0, 1], [0, 8], [1, 2], [4, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2238

theorem s_COVER_M8_2240 : FcLB (evalCNF [[0, 1], [1, 2], [2, 11], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2241 : FcLB (evalCNF [[5], [0, 1], [1, 2], [2, 11], [6, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2240

theorem s_COVER_M8_2242 : FcLB (evalCNF [[5], [8], [0, 1], [1, 2], [2, 11], [6, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2241

theorem s_COVER_M8_2243 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]]) 11 :=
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
  have hn1_6 : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 8 false = [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn0_8 : isNormCNF [[0], [4], [1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 8 true = [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [2, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 11 false = [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [0, 1], [0, 8], [4, 5], [4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [6, 11]] 11 true = [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 8], [1, 2], [4, 5], [4, 8], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2232 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1869 rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1774) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1774)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2232 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1792)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2234 rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1856)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2239 rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2234 rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1856)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1873 rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1856) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2232 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2232 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2232 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2232 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2232 rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1783) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1783)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1792)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1792)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2242 rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1792)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1873 rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1792) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2239 rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1779)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2237 rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1861)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1873 rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1861) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2239 rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1779)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1873 rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1779) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1873 rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1788) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1806)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_2244 : FcLB (evalCNF [[0, 1], [1, 2], [2, 11], [4, 5], [4, 8], [5, 6], [0, 7, 8], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2243

theorem s_COVER_M8_2245 : FcLB (evalCNF [[5], [0, 1], [1, 2], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1361

theorem s_COVER_M8_2246 : FcLB (evalCNF [[4, 8], [6, 7], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2247 : FcLB (evalCNF [[4, 5], [4, 8], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2248 : FcLB (evalCNF [[5], [8], [6, 7]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1509

theorem s_COVER_M8_2249 : FcLB (evalCNF [[4], [6], [7, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2046

end FcKernel.Certs
