import FcKernel.CertHelpers
import FcKernel.Certs.M8_rng_p_c0
import FcKernel.Certs.M8_rng_p_c1
import FcKernel.Certs.M8_rng_p_c2
import FcKernel.Certs.M8_rng_p_c3
import FcKernel.Certs.M8_rng_p_c4
import FcKernel.Certs.M8_rng_p_c5
import FcKernel.Certs.M8_rng_p_c6
import FcKernel.Certs.M8_rng_p_c7

namespace FcKernel.Certs

theorem s_M8_rng_p_2000 : FcLB (evalCNF [[10, 17], [15, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1020

theorem s_M8_rng_p_2001 : FcLB (evalCNF [[11], [10, 17], [15, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2000

theorem s_M8_rng_p_2002 : FcLB (evalCNF [[10], [11], [15, 18]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1577

theorem s_M8_rng_p_2003 : FcLB (evalCNF [[10, 17], [11, 12], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1996 s_M8_rng_p_1997 s_M8_rng_p_1999 s_M8_rng_p_2001 s_M8_rng_p_2002

theorem s_M8_rng_p_2004 : FcLB (evalCNF [[16], [10, 17], [11, 12], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2003

theorem s_M8_rng_p_2005 : FcLB (evalCNF [[10, 17], [11, 12], [12, 16], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2003

theorem s_M8_rng_p_2006 : FcLB (evalCNF [[8, 16], [10, 17], [11, 12], [12, 16], [15, 18], [10, 11, 18]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2004 s_M8_rng_p_2005

theorem s_M8_rng_p_2007 : FcLB (evalCNF [[8, 16], [10, 17], [11, 12], [12, 16], [15, 18], [0, 8, 15], [10, 11, 18]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1995 s_M8_rng_p_2006

theorem s_M8_rng_p_2008 : FcLB (evalCNF [[8, 16], [10, 17], [11, 12], [12, 16], [0, 8, 15], [10, 11, 18], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2007

theorem s_M8_rng_p_2009 : FcLB (evalCNF [[15], [9, 10], [10, 11], [11, 12], [12, 16], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1968

theorem s_M8_rng_p_2010 : FcLB (evalCNF [[8, 15], [9, 10], [10, 11], [11, 12], [12, 16], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1968

theorem s_M8_rng_p_2011 : FcLB (evalCNF [[8, 15], [9, 10], [10, 11], [11, 12], [12, 16], [14, 15], [8, 9, 16]]) 11 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2009 s_M8_rng_p_2010

theorem s_M8_rng_p_2012 : FcLB (evalCNF [[8, 15], [10, 11], [11, 12], [12, 16], [14, 15], [8, 9, 16], [9, 10, 17]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2011

theorem s_M8_rng_p_2013 : FcLB (evalCNF [[10, 11], [11, 12], [12, 16], [14, 15], [0, 8, 15], [8, 9, 16], [9, 10, 17]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2012

theorem s_M8_rng_p_2014 : FcLB (evalCNF [[15], [9, 10], [9, 16], [11, 12], [12, 16], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1947

theorem s_M8_rng_p_2015 : FcLB (evalCNF [[9, 10], [9, 16], [11, 12], [12, 16], [15, 18], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1947

theorem s_M8_rng_p_2016 : FcLB (evalCNF [[0, 15], [9, 10], [9, 16], [11, 12], [12, 16], [15, 18], [10, 11, 18]]) 11 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2014 s_M8_rng_p_2015

theorem s_M8_rng_p_2017 : FcLB (evalCNF [[0, 15], [9, 16], [11, 12], [12, 16], [15, 18], [9, 10, 17], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2016

theorem s_M8_rng_p_2018 : FcLB (evalCNF [[0, 15], [9, 16], [11, 12], [12, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2017

theorem s_M8_rng_p_2019 : FcLB (evalCNF [[8, 15], [9, 17], [11, 12], [11, 18], [12, 16], [15, 18], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1502

theorem s_M8_rng_p_2020 : FcLB (evalCNF [[8, 15], [9, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1983

theorem s_M8_rng_p_2021 : FcLB (evalCNF [[16], [8, 15], [9, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2020

theorem s_M8_rng_p_2022 : FcLB (evalCNF [[8, 15], [9, 17], [12, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1669 s_M8_rng_p_970 s_M8_rng_p_1671 s_M8_rng_p_2021 s_M8_rng_p_917

theorem s_M8_rng_p_2023 : FcLB (evalCNF [[11], [8, 15], [9, 17], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2022

theorem s_M8_rng_p_2024 : FcLB (evalCNF [[8, 15], [9, 17], [11, 12], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2022

theorem s_M8_rng_p_2025 : FcLB (evalCNF [[8, 15], [9, 17], [11, 12], [11, 18], [12, 16], [8, 9, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2023 s_M8_rng_p_2024

theorem s_M8_rng_p_2026 : FcLB (evalCNF [[8, 15], [9, 17], [11, 12], [11, 18], [12, 16], [8, 9, 16], [14, 15, 18]]) 12 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2019 s_M8_rng_p_2025

theorem s_M8_rng_p_2027 : FcLB (evalCNF [[9, 17], [11, 12], [11, 18], [12, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2026

theorem s_M8_rng_p_2028 : FcLB (evalCNF [[10, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_434

theorem s_M8_rng_p_2029 : FcLB (evalCNF [[18], [10, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2028

theorem s_M8_rng_p_2030 : FcLB (evalCNF [[10, 17], [11, 12], [14, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1336 s_M8_rng_p_1034 s_M8_rng_p_2029 s_M8_rng_p_1039 s_M8_rng_p_1042

theorem s_M8_rng_p_2031 : FcLB (evalCNF [[10, 17], [11, 12], [10, 11, 18], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2030

theorem s_M8_rng_p_2032 : FcLB (evalCNF [[0, 15], [10, 17], [11, 12], [10, 11, 18], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2031

theorem s_M8_rng_p_2033 : FcLB (evalCNF [[10, 17], [11, 12], [0, 8, 15], [10, 11, 18], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2032

theorem s_M8_rng_p_2034 : FcLB (evalCNF [[11, 12], [0, 8, 15], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2033

theorem s_M8_rng_p_2035 : FcLB (evalCNF [[12], [8, 9], [0, 8, 15], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1907

theorem s_M8_rng_p_2036 : FcLB (evalCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1765

theorem s_M8_rng_p_2037 : FcLB (evalCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1964

theorem s_M8_rng_p_2038 : FcLB (evalCNF [[11, 12], [12, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1777

theorem s_M8_rng_p_2039 : FcLB (evalCNF [[11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2038

theorem s_M8_rng_p_2040 : FcLB (evalCNF [[8, 15], [10, 18], [8, 9, 16], [9, 10, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1416

theorem s_M8_rng_p_2041 : FcLB (evalCNF [[10, 18], [0, 8, 15], [8, 9, 16], [9, 10, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2040

theorem s_M8_rng_p_2042 : FcLB (evalCNF [[12], [10, 18], [0, 8, 15], [8, 9, 16], [9, 10, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2041

theorem s_M8_rng_p_2043 : FcLB (evalCNF [[9, 17], [12, 16], [0, 8, 15], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1954

theorem s_M8_rng_p_2044 : FcLB (evalCNF [[9, 17], [12, 16], [15, 18], [0, 8, 15], [8, 9, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2043

theorem s_M8_rng_p_2045 : FcLB (evalCNF [[9, 17], [12, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2044

theorem s_M8_rng_p_2046 : FcLB (evalCNF [[12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2045

theorem s_M8_rng_p_2047 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [12, 16], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1691

theorem s_M8_rng_p_2048 : FcLB (evalCNF [[9, 10], [11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [10, 11, 18], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2047

theorem s_M8_rng_p_2049 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1673

theorem s_M8_rng_p_2050 : FcLB (evalCNF [[11, 12], [12, 16], [15, 18], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2049

theorem s_M8_rng_p_2051 : FcLB (evalCNF [[18], [9, 10]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_421

theorem s_M8_rng_p_2052 : FcLB (evalCNF [[9, 10], [15, 18]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2051

theorem s_M8_rng_p_2053 : FcLB (evalCNF [[11], [9, 10], [15, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2052

theorem s_M8_rng_p_2054 : FcLB (evalCNF [[9, 10], [11, 12], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1996 s_M8_rng_p_1522 s_M8_rng_p_1999 s_M8_rng_p_2053 s_M8_rng_p_2002

theorem s_M8_rng_p_2055 : FcLB (evalCNF [[8, 15], [9, 10], [11, 12], [12, 16], [15, 18], [8, 9, 16], [10, 11, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 8) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1679 s_M8_rng_p_1678 s_M8_rng_p_1687 s_M8_rng_p_1680 s_M8_rng_p_2054

theorem s_M8_rng_p_2056 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [15, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2055

theorem s_M8_rng_p_2057 : FcLB (evalCNF [[8, 15], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2056

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_2058 : FcLB (evalCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 15 :=
  have hn : isNormCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_0 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 0 false = [[8, 15], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_0 : isNormCNF [[8, 15], [11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_0 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 0 true = [[11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_0 : isNormCNF [[11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_8 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 8 false = [[0, 15], [9, 16], [11, 12], [12, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_8 : isNormCNF [[0, 15], [9, 16], [11, 12], [12, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_8 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 8 true = [[11, 12], [12, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [12, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 9 false = [[8, 16], [10, 17], [11, 12], [12, 16], [0, 8, 15], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_9 : isNormCNF [[8, 16], [10, 17], [11, 12], [12, 16], [0, 8, 15], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 9 true = [[11, 12], [12, 16], [0, 8, 15], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_9 : isNormCNF [[11, 12], [12, 16], [0, 8, 15], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 10 false = [[9, 17], [11, 12], [11, 18], [12, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] := rfl
  have hr1_10 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 10 true = [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [14, 15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 11 false = [[12], [10, 18], [0, 8, 15], [8, 9, 16], [9, 10, 17], [14, 15, 18]] := rfl
  have hn0_11 : isNormCNF [[12], [10, 18], [0, 8, 15], [8, 9, 16], [9, 10, 17], [14, 15, 18]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 11 true = [[12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [14, 15, 18]] := rfl
  have hn1_11 : isNormCNF [[12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [14, 15, 18]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 12 false = [[11], [16], [0, 8, 15], [9, 10, 17], [14, 15, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [0, 8, 15], [9, 10, 17], [14, 15, 18]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 12 true = [[0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_12 : isNormCNF [[0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 14 false = [[11, 12], [12, 16], [15, 18], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_14 : isNormCNF [[11, 12], [12, 16], [15, 18], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 14 true = [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_15 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 15 false = [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_15 : isNormCNF [[0, 8], [11, 12], [12, 16], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 15 true = [[11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [12, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_16 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 16 false = [[12], [8, 9], [0, 8, 15], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_16 : isNormCNF [[12], [8, 9], [0, 8, 15], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 16 true = [[11, 12], [0, 8, 15], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_16 : isNormCNF [[11, 12], [0, 8, 15], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_17 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 17 false = [[9, 10], [11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_17 : isNormCNF [[9, 10], [11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_17 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 17 true = [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_17 : isNormCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 18 false = [[10, 11], [11, 12], [12, 16], [14, 15], [0, 8, 15], [8, 9, 16], [9, 10, 17]] := rfl
  have hn0_18 : isNormCNF [[10, 11], [11, 12], [12, 16], [14, 15], [0, 8, 15], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr1_18 : restrictCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]] 18 true = [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [12, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17]] = true := rfl
  cnf_first_gate (vs := [0, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rng_p_2057) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2057) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2057) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2057) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2039)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2057) (fg_km2_d2 hn hn0_0 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2039) (fg_km2_d2 hn hn1_0 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2050) (fg_km2_d2 hn hn0_0 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2037) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2050) (fg_km2_d2 hn hn1_0 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2037)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rng_p_2057) (fg_km2_d2 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994) (fg_km4 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2057) (fg_km2_d2 hn hn1_0 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2048) (fg_km2_d2 hn hn0_0 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2036) (fg_km2_d2 hn hn1_0 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2048) (fg_km2_d2 hn hn1_0 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2036)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2057) (fg_km2_d2 hn hn1_0 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2039)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km3 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2050) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994) (fg_km3 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km3 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2048) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2036)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013) (fg_km3 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2018)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2050) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994) (fg_km3 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_2048) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013) (fg_km3 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2008)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km3 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2050) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_2048) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013) (fg_km3 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2027)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908) (fg_km5 hn hn0_12 hr1_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2046 rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2050) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994) (fg_km4 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km6 hn hn1_11 hr1_11 hr1_16 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2034 rfl (le_of_ble rfl) s_M8_rng_p_2035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2048) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2036)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2042) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013) (fg_km4 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2050) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2037) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994) (fg_km4 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km6 hn hn0_12 hr0_12 hr1_16 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2034 rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2048) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2036) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013) (fg_km4 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1908)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2050) (fg_km1_d1 hn hr0_14 rfl (le_of_ble rfl) s_M8_rng_p_2050) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_2037) (fg_km4 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2050) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2050) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2050) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2037) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2050) (fg_km1_d1 hn hr0_14 rfl (le_of_ble rfl) s_M8_rng_p_2050) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2037) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2048) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2036)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1994) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013) (fg_km4 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2048) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2036)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2035) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2048) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2013) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2036)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2059 : FcLB (evalCNF [[11, 12], [12, 16], [0, 8, 15], [6, 14, 17], [8, 9, 16], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 17 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1902 s_M8_rng_p_2058

theorem s_M8_rng_p_2060 : FcLB (evalCNF [[11, 12], [12, 16], [0, 8, 15], [6, 14, 17], [8, 9, 16], [10, 11, 18], [14, 15, 18], [2, 9, 10, 17]]) 18 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2059

theorem s_M8_rng_p_2061 : FcLB (evalCNF [[12, 16], [0, 8, 15], [4, 11, 12], [6, 14, 17], [8, 9, 16], [10, 11, 18], [14, 15, 18], [2, 9, 10, 17]]) 19 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2060

theorem s_M8_rng_p_2062 : FcLB (evalCNF [[17], [11, 12], [11, 18], [14, 18]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_475

theorem s_M8_rng_p_2063 : FcLB (evalCNF [[11, 12], [11, 18], [14, 17], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2064 : FcLB (evalCNF [[9, 17], [11, 12], [11, 18], [14, 17], [14, 18]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2062 s_M8_rng_p_2063

theorem s_M8_rng_p_2065 : FcLB (evalCNF [[17], [9, 16], [11, 12], [12, 16]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_413

theorem s_M8_rng_p_2066 : FcLB (evalCNF [[9, 16], [9, 17], [11, 12], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2067 : FcLB (evalCNF [[9, 16], [9, 17], [11, 12], [12, 16], [14, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2065 s_M8_rng_p_2066

theorem s_M8_rng_p_2068 : FcLB (evalCNF [[9, 16], [9, 17], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2069 : FcLB (evalCNF [[18], [9, 16], [9, 17], [14, 17]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2068

theorem s_M8_rng_p_2070 : FcLB (evalCNF [[9, 16], [9, 17], [14, 17], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2071 : FcLB (evalCNF [[9, 16], [9, 17], [11, 18], [14, 17], [14, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2069 s_M8_rng_p_2070

theorem s_M8_rng_p_2072 : FcLB (evalCNF [[11, 12], [11, 18], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2073 : FcLB (evalCNF [[14], [11, 12], [11, 18], [12, 16]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2072

theorem s_M8_rng_p_2074 : FcLB (evalCNF [[11, 12], [11, 18], [12, 16], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2075 : FcLB (evalCNF [[11, 12], [11, 18], [12, 16], [14, 17], [14, 18]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2073 s_M8_rng_p_2074

theorem s_M8_rng_p_2076 : FcLB (evalCNF [[9, 16], [9, 17], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2077 : FcLB (evalCNF [[14], [9, 16], [9, 17], [12, 16]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2076

theorem s_M8_rng_p_2078 : FcLB (evalCNF [[9, 16], [9, 17], [12, 16], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2079 : FcLB (evalCNF [[9, 16], [9, 17], [12, 16], [14, 17], [14, 18]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2077 s_M8_rng_p_2078

theorem s_M8_rng_p_2080 : FcLB (evalCNF [[9, 16], [9, 17], [12, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2081 : FcLB (evalCNF [[11], [9, 16], [9, 17], [12, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2080

theorem s_M8_rng_p_2082 : FcLB (evalCNF [[9, 16], [9, 17], [11, 12], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2083 : FcLB (evalCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2081 s_M8_rng_p_2082

theorem s_M8_rng_p_2084 : FcLB (evalCNF [[11, 12], [11, 18], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2085 : FcLB (evalCNF [[16], [11, 12], [11, 18], [14, 18]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2084

theorem s_M8_rng_p_2086 : FcLB (evalCNF [[11, 12], [11, 18], [12, 16], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2087 : FcLB (evalCNF [[9, 16], [11, 12], [11, 18], [12, 16], [14, 18]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2085 s_M8_rng_p_2086

theorem s_M8_rng_p_2088 : FcLB (evalCNF [[18], [9, 16], [11, 12], [12, 16]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_413

theorem s_M8_rng_p_2089 : FcLB (evalCNF [[17], [18], [9, 16], [11, 12], [12, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2088

theorem s_M8_rng_p_2090 : FcLB (evalCNF [[14], [9, 16], [9, 17], [12, 16]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2080

theorem s_M8_rng_p_2091 : FcLB (evalCNF [[11], [14], [9, 16], [9, 17], [12, 16]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2090

theorem s_M8_rng_p_2092 : FcLB (evalCNF [[9, 17], [14, 17], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2093 : FcLB (evalCNF [[16], [9, 17], [14, 17], [14, 18]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2092

theorem s_M8_rng_p_2094 : FcLB (evalCNF [[11], [16], [9, 17], [14, 17], [14, 18]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2093

theorem s_M8_rng_p_2095 : FcLB (evalCNF [[16], [17], [11, 12], [11, 18], [14, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2085

theorem s_M8_rng_p_2096 : FcLB (evalCNF [[12], [18], [9, 16], [9, 17], [14, 17]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2069

theorem s_M8_rng_p_2097 : FcLB (evalCNF [[11, 18], [14, 17], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2098 : FcLB (evalCNF [[9], [11, 18], [14, 17], [14, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2097

theorem s_M8_rng_p_2099 : FcLB (evalCNF [[9], [12], [11, 18], [14, 17], [14, 18]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2098

theorem s_M8_rng_p_2100 : FcLB (evalCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]]) 10 :=
  have hn : isNormCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 9 false = [[16], [17], [11, 12], [11, 18], [14, 18]] := rfl
  have hn0_9 : isNormCNF [[16], [17], [11, 12], [11, 18], [14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 9 true = [[11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] := rfl
  have hr0_11 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 11 false = [[12], [18], [9, 16], [9, 17], [14, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [18], [9, 16], [9, 17], [14, 17]] = true := rfl
  have hr1_11 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 11 true = [[9, 16], [9, 17], [12, 16], [14, 17], [14, 18]] := rfl
  have hn1_11 : isNormCNF [[9, 16], [9, 17], [12, 16], [14, 17], [14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 12 false = [[11], [16], [9, 17], [14, 17], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [16], [9, 17], [14, 17], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 12 true = [[9, 16], [9, 17], [11, 18], [14, 17], [14, 18]] := rfl
  have hn1_12 : isNormCNF [[9, 16], [9, 17], [11, 18], [14, 17], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 14 false = [[17], [18], [9, 16], [11, 12], [12, 16]] := rfl
  have hn0_14 : isNormCNF [[17], [18], [9, 16], [11, 12], [12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 14 true = [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16]] := rfl
  have hn1_14 : isNormCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16]] = true := rfl
  have hr0_16 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 16 false = [[9], [12], [11, 18], [14, 17], [14, 18]] := rfl
  have hn0_16 : isNormCNF [[9], [12], [11, 18], [14, 17], [14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 16 true = [[9, 17], [11, 12], [11, 18], [14, 17], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[9, 17], [11, 12], [11, 18], [14, 17], [14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 17 false = [[9], [14], [11, 12], [11, 18], [12, 16]] := rfl
  have hn0_17 : isNormCNF [[9], [14], [11, 12], [11, 18], [12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 17 true = [[9, 16], [11, 12], [11, 18], [12, 16], [14, 18]] := rfl
  have hn1_17 : isNormCNF [[9, 16], [11, 12], [11, 18], [12, 16], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 18 false = [[11], [14], [9, 16], [9, 17], [12, 16]] := rfl
  have hn0_18 : isNormCNF [[11], [14], [9, 16], [9, 17], [12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[9, 16], [9, 17], [11, 12], [11, 18], [12, 16], [14, 17], [14, 18]] 18 true = [[9, 16], [9, 17], [11, 12], [12, 16], [14, 17]] := rfl
  have hn1_18 : isNormCNF [[9, 16], [9, 17], [11, 12], [12, 16], [14, 17]] = true := rfl
  cnf_first_gate (vs := [9, 11, 12, 14, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2095 rfl (le_of_ble rfl) s_M8_rng_p_2075) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2079) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2075) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2075)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2095 rfl (le_of_ble rfl) s_M8_rng_p_2075) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2071) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2075) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2075)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2095 rfl (le_of_ble rfl) s_M8_rng_p_2075) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2083) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2075) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2075)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2095 rfl (le_of_ble rfl) s_M8_rng_p_2075) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2075) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2075)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2095 rfl (le_of_ble rfl) s_M8_rng_p_2075) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2087) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2075) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2075)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2095 rfl (le_of_ble rfl) s_M8_rng_p_2075) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2075) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2075)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2094 rfl (le_of_ble rfl) s_M8_rng_p_2071) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2071) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2079) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2071)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2089 rfl (le_of_ble rfl) s_M8_rng_p_2083) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2083) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2079) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2083)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2099 rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2079) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2096 rfl (le_of_ble rfl) s_M8_rng_p_2079) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2087) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2079) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2079)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2091 rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2079) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2094 rfl (le_of_ble rfl) s_M8_rng_p_2071) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2083) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2071) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2071)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2094 rfl (le_of_ble rfl) s_M8_rng_p_2071) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2071) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2071)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2094 rfl (le_of_ble rfl) s_M8_rng_p_2071) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2087) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2071) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2071)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2091 rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2071) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2099 rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2083) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2089 rfl (le_of_ble rfl) s_M8_rng_p_2083) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2087) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2083) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2083)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2091 rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2083) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2099 rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2087) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2091 rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2064) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2091 rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2087) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2067)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2101 : FcLB (evalCNF [[9, 16], [11, 12], [12, 16], [14, 17], [14, 18], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2100

theorem s_M8_rng_p_2102 : FcLB (evalCNF [[9, 16], [11, 12], [14, 18], [9, 10, 17], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2101

theorem s_M8_rng_p_2103 : FcLB (evalCNF [[10, 17], [11, 12], [12, 13], [10, 11, 18]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2104 : FcLB (evalCNF [[10, 17], [14, 18], [10, 11, 18], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1162 s_M8_rng_p_1034

theorem s_M8_rng_p_2105 : FcLB (evalCNF [[11, 12], [12, 13], [14, 18], [10, 11, 18]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2106 : FcLB (evalCNF [[10, 17], [11, 12], [12, 13], [13, 14, 17]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2107 : FcLB (evalCNF [[10, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1041

theorem s_M8_rng_p_2108 : FcLB (evalCNF [[18], [10, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2107

theorem s_M8_rng_p_2109 : FcLB (evalCNF [[10, 17], [11, 12], [14, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1620 s_M8_rng_p_1927 s_M8_rng_p_2108 s_M8_rng_p_1932 s_M8_rng_p_1933

theorem s_M8_rng_p_2110 : FcLB (evalCNF [[11, 12], [12, 13], [14, 18], [13, 14, 17]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2111 : FcLB (evalCNF [[11, 12], [12, 13], [13, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2112 : FcLB (evalCNF [[10], [11, 12], [12, 13], [13, 14], [14, 18]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2111

theorem s_M8_rng_p_2113 : FcLB (evalCNF [[10, 17], [11, 12], [12, 13], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2114 : FcLB (evalCNF [[18], [10, 17], [11, 12], [12, 13], [13, 17]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2113

theorem s_M8_rng_p_2115 : FcLB (evalCNF [[12], [10, 17], [14, 17], [14, 18], [10, 11, 18]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1031

theorem s_M8_rng_p_2116 : FcLB (evalCNF [[11, 12], [11, 18], [12, 13], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2117 : FcLB (evalCNF [[17], [11, 12], [11, 18], [12, 13], [14, 18]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2116

theorem s_M8_rng_p_2118 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2119 : FcLB (evalCNF [[14], [10, 11], [10, 17], [11, 12], [12, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2118

theorem s_M8_rng_p_2120 : FcLB (evalCNF [[12, 13], [14, 18], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2121 : FcLB (evalCNF [[12, 13]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_141

theorem s_M8_rng_p_2122 : FcLB (evalCNF [[14], [12, 13]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2121

theorem s_M8_rng_p_2123 : FcLB (evalCNF [[12, 13], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2122

theorem s_M8_rng_p_2124 : FcLB (evalCNF [[17], [12, 13], [14, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2123

theorem s_M8_rng_p_2125 : FcLB (evalCNF [[10, 17], [12, 13], [14, 18], [13, 14, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2120 s_M8_rng_p_1179 s_M8_rng_p_2124 s_M8_rng_p_1184 s_M8_rng_p_1185

theorem s_M8_rng_p_2126 : FcLB (evalCNF [[12], [10, 17], [10, 18], [14, 18], [13, 14, 17]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1176

theorem s_M8_rng_p_2127 : FcLB (evalCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]]) 9 :=
  have hn : isNormCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr0_10 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 10 false = [[17], [11, 12], [11, 18], [12, 13], [14, 18]] := rfl
  have hn0_10 : isNormCNF [[17], [11, 12], [11, 18], [12, 13], [14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 10 true = [[11, 12], [12, 13], [14, 18], [13, 14, 17]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [12, 13], [14, 18], [13, 14, 17]] = true := rfl
  have hr0_11 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 11 false = [[12], [10, 17], [10, 18], [14, 18], [13, 14, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [10, 17], [10, 18], [14, 18], [13, 14, 17]] = true := rfl
  have hr1_11 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 11 true = [[10, 17], [12, 13], [14, 18], [13, 14, 17]] := rfl
  have hn1_11 : isNormCNF [[10, 17], [12, 13], [14, 18], [13, 14, 17]] = true := rfl
  have hr0_12 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 12 false = [[11], [13], [10, 17], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 17], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 12 true = [[10, 17], [14, 18], [10, 11, 18], [13, 14, 17]] := rfl
  have hn1_12 : isNormCNF [[10, 17], [14, 18], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr0_13 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 13 false = [[12], [10, 17], [14, 17], [14, 18], [10, 11, 18]] := rfl
  have hn0_13 : isNormCNF [[12], [10, 17], [14, 17], [14, 18], [10, 11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 13 true = [[10, 17], [11, 12], [14, 18], [10, 11, 18]] := rfl
  have hn1_13 : isNormCNF [[10, 17], [11, 12], [14, 18], [10, 11, 18]] = true := rfl
  have hr0_14 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 14 false = [[18], [10, 17], [11, 12], [12, 13], [13, 17]] := rfl
  have hn0_14 : isNormCNF [[18], [10, 17], [11, 12], [12, 13], [13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 14 true = [[10, 17], [11, 12], [12, 13], [10, 11, 18]] := rfl
  have hn1_14 : isNormCNF [[10, 17], [11, 12], [12, 13], [10, 11, 18]] = true := rfl
  have hr0_17 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 17 false = [[10], [11, 12], [12, 13], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[10], [11, 12], [12, 13], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 17 true = [[11, 12], [12, 13], [14, 18], [10, 11, 18]] := rfl
  have hn1_17 : isNormCNF [[11, 12], [12, 13], [14, 18], [10, 11, 18]] = true := rfl
  have hr0_18 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 18 false = [[14], [10, 11], [10, 17], [11, 12], [12, 13]] := rfl
  have hr1_18 : restrictCNF [[10, 17], [11, 12], [12, 13], [14, 18], [10, 11, 18], [13, 14, 17]] 18 true = [[10, 17], [11, 12], [12, 13], [13, 14, 17]] := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2117) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2117) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2117) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2104) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2117) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2117) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2110)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2126) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2104) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2125) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_2104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2115) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2109) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2115) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2109)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2115) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2109) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2104) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2104) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2104) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2114) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2112) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2105)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2119) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2106)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2128 : FcLB (evalCNF [[10, 17], [11, 12], [14, 17], [14, 18], [10, 11, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1030 s_M8_rng_p_1031

theorem s_M8_rng_p_2129 : FcLB (evalCNF [[10, 17], [11, 12], [14, 18], [10, 11, 18], [13, 14, 17]]) 9 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2128 s_M8_rng_p_2030

theorem s_M8_rng_p_2130 : FcLB (evalCNF [[10, 17], [11, 12], [14, 18], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2127 s_M8_rng_p_2129

theorem s_M8_rng_p_2131 : FcLB (evalCNF [[11, 12], [14, 18], [9, 10, 17], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2130

theorem s_M8_rng_p_2132 : FcLB (evalCNF [[11, 12], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 14 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2102 s_M8_rng_p_2131

theorem s_M8_rng_p_2133 : FcLB (evalCNF [[0, 8], [11, 12], [14, 18], [8, 9, 16], [9, 10, 17], [10, 11, 18], [12, 13, 16], [13, 14, 17]]) 15 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2132

theorem s_M8_rng_p_2134 : FcLB (evalCNF [[0, 8], [13, 16], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2135 : FcLB (evalCNF [[0, 8], [13, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_726

theorem s_M8_rng_p_2136 : FcLB (evalCNF [[9], [0, 8], [13, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2135

theorem s_M8_rng_p_2137 : FcLB (evalCNF [[0, 8], [9, 17], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2134 s_M8_rng_p_1541 s_M8_rng_p_2136 s_M8_rng_p_1545 s_M8_rng_p_665

theorem s_M8_rng_p_2138 : FcLB (evalCNF [[0, 8], [13, 16], [8, 9, 16], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2137

theorem s_M8_rng_p_2139 : FcLB (evalCNF [[0, 8], [10, 18], [13, 16], [8, 9, 16], [9, 10, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2138

theorem s_M8_rng_p_2140 : FcLB (evalCNF [[0, 8], [9, 17], [13, 16], [13, 17], [8, 9, 16]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_998 s_M8_rng_p_981

theorem s_M8_rng_p_2141 : FcLB (evalCNF [[9], [0, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_725

theorem s_M8_rng_p_2142 : FcLB (evalCNF [[0, 8], [9, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2141

theorem s_M8_rng_p_2143 : FcLB (evalCNF [[16], [0, 8], [9, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2142

theorem s_M8_rng_p_2144 : FcLB (evalCNF [[0, 8], [9, 17], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1951 s_M8_rng_p_966 s_M8_rng_p_2143 s_M8_rng_p_1005 s_M8_rng_p_1006

theorem s_M8_rng_p_2145 : FcLB (evalCNF [[0, 8], [9, 17], [13, 16], [8, 9, 16], [13, 14, 17]]) 9 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2140 s_M8_rng_p_2144

theorem s_M8_rng_p_2146 : FcLB (evalCNF [[0, 8], [13, 16], [8, 9, 16], [9, 10, 17], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2145

theorem s_M8_rng_p_2147 : FcLB (evalCNF [[10, 18], [13, 14], [13, 16], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2148 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2149 : FcLB (evalCNF [[13, 14], [14, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_2150 : FcLB (evalCNF [[16], [13, 14], [14, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2149

theorem s_M8_rng_p_2151 : FcLB (evalCNF [[10], [16], [13, 14], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2150

theorem s_M8_rng_p_2152 : FcLB (evalCNF [[9, 10], [9, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_2153 : FcLB (evalCNF [[18], [9, 10], [9, 16]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2152

theorem s_M8_rng_p_2154 : FcLB (evalCNF [[13], [18], [9, 10], [9, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2153

theorem s_M8_rng_p_2155 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 9 false = [[10], [16], [13, 14], [14, 18]] := rfl
  have hn0_9 : isNormCNF [[10], [16], [13, 14], [14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 9 true = [[10, 18], [13, 14], [13, 16], [14, 18]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 10 false = [[9], [18], [13, 14], [13, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [18], [13, 14], [13, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 10 true = [[9, 16], [13, 14], [13, 16], [14, 18]] := rfl
  have hn1_10 : isNormCNF [[9, 16], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 13 false = [[14], [16], [9, 10], [10, 18]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [9, 10], [10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 13 true = [[9, 10], [9, 16], [10, 18], [14, 18]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 16], [10, 18], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 false = [[13], [18], [9, 10], [9, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [9, 10], [9, 16]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 true = [[9, 10], [9, 16], [10, 18], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 16], [10, 18], [13, 16]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 false = [[9], [13], [10, 18], [14, 18]] := rfl
  have hn0_16 : isNormCNF [[9], [13], [10, 18], [14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 true = [[9, 10], [10, 18], [13, 14], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 18], [13, 14], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 false = [[10], [14], [9, 16], [13, 16]] := rfl
  have hn0_18 : isNormCNF [[10], [14], [9, 16], [13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 true = [[9, 10], [9, 16], [13, 14], [13, 16]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [9, 16], [13, 14], [13, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2151 rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2151 rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2151 rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2151 rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2151 rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2147)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2154 rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1087 rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_226 rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2154 rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_226 rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2154 rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2154 rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2148)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_226 rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2156 : FcLB (evalCNF [[9, 16], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2155

theorem s_M8_rng_p_2157 : FcLB (evalCNF [[0], [9, 16], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2156

theorem s_M8_rng_p_2158 : FcLB (evalCNF [[0, 8], [8, 16], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2159 : FcLB (evalCNF [[14], [0, 8], [8, 16], [13, 16]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2158

theorem s_M8_rng_p_2160 : FcLB (evalCNF [[0, 8], [8, 16], [13, 14], [13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2161 : FcLB (evalCNF [[0, 8], [8, 16], [13, 14], [13, 16], [14, 18]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2159 s_M8_rng_p_2160

theorem s_M8_rng_p_2162 : FcLB (evalCNF [[0, 8], [8, 16], [13, 16], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2161

theorem s_M8_rng_p_2163 : FcLB (evalCNF [[0, 8], [13, 16], [14, 18], [8, 9, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2162

theorem s_M8_rng_p_2164 : FcLB (evalCNF [[10, 18], [14, 18], [9, 10, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1174

theorem s_M8_rng_p_2165 : FcLB (evalCNF [[10, 18], [14, 18], [9, 10, 17], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_192 s_M8_rng_p_2164

theorem s_M8_rng_p_2166 : FcLB (evalCNF [[0], [10, 18], [14, 18], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2165

theorem s_M8_rng_p_2167 : FcLB (evalCNF [[0, 8], [10, 18], [14, 18], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2166

theorem s_M8_rng_p_2168 : FcLB (evalCNF [[10, 17], [10, 18], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2169 : FcLB (evalCNF [[13], [10, 17], [10, 18], [14, 18]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2168

theorem s_M8_rng_p_2170 : FcLB (evalCNF [[10, 17], [10, 18], [13, 16], [14, 18], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2169 s_M8_rng_p_178

theorem s_M8_rng_p_2171 : FcLB (evalCNF [[8], [10, 17], [10, 18], [13, 16], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2170

theorem s_M8_rng_p_2172 : FcLB (evalCNF [[8, 16], [10, 17], [10, 18], [13, 16], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2170

theorem s_M8_rng_p_2173 : FcLB (evalCNF [[0, 8], [8, 16], [10, 17], [10, 18], [13, 16], [14, 18], [13, 14, 17]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2171 s_M8_rng_p_2172

theorem s_M8_rng_p_2174 : FcLB (evalCNF [[10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2156

theorem s_M8_rng_p_2175 : FcLB (evalCNF [[0, 8], [13, 16], [13, 17], [8, 9, 16], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1410

theorem s_M8_rng_p_2176 : FcLB (evalCNF [[18], [0, 8], [13, 16], [13, 17], [8, 9, 16], [9, 10, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2175

theorem s_M8_rng_p_2177 : FcLB (evalCNF [[0, 8], [8, 9], [10, 18], [14, 18], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1975

theorem s_M8_rng_p_2178 : FcLB (evalCNF [[13], [0, 8], [8, 9], [10, 18], [14, 18], [9, 10, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2177

theorem s_M8_rng_p_2179 : FcLB (evalCNF [[18], [0, 8], [9, 17], [13, 16], [8, 9, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2145

theorem s_M8_rng_p_2180 : FcLB (evalCNF [[0, 8], [9, 10], [10, 18], [13, 14], [13, 16], [14, 18], [8, 9, 16]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_851

theorem s_M8_rng_p_2181 : FcLB (evalCNF [[10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2165

theorem s_M8_rng_p_2182 : FcLB (evalCNF [[8], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2181

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_2183 : FcLB (evalCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]]) 12 :=
  have hn : isNormCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 0 false = [[8], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hn0_0 : isNormCNF [[8], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 0 true = [[10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_0 : isNormCNF [[10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 8 false = [[0], [9, 16], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hr1_8 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 8 true = [[10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_8 : isNormCNF [[10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 9 false = [[0, 8], [8, 16], [10, 17], [10, 18], [13, 16], [14, 18], [13, 14, 17]] := rfl
  have hn0_9 : isNormCNF [[0, 8], [8, 16], [10, 17], [10, 18], [13, 16], [14, 18], [13, 14, 17]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 9 true = [[0, 8], [10, 18], [13, 16], [14, 18], [13, 14, 17]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [10, 18], [13, 16], [14, 18], [13, 14, 17]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 10 false = [[18], [0, 8], [9, 17], [13, 16], [8, 9, 16], [13, 14, 17]] := rfl
  have hn0_10 : isNormCNF [[18], [0, 8], [9, 17], [13, 16], [8, 9, 16], [13, 14, 17]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 10 true = [[0, 8], [13, 16], [14, 18], [8, 9, 16], [13, 14, 17]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [13, 16], [14, 18], [8, 9, 16], [13, 14, 17]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 13 false = [[16], [0, 8], [10, 18], [14, 17], [14, 18], [9, 10, 17]] := rfl
  have hn0_13 : isNormCNF [[16], [0, 8], [10, 18], [14, 17], [14, 18], [9, 10, 17]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 13 true = [[0, 8], [10, 18], [14, 18], [8, 9, 16], [9, 10, 17]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [10, 18], [14, 18], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 14 false = [[18], [0, 8], [13, 16], [13, 17], [8, 9, 16], [9, 10, 17]] := rfl
  have hn0_14 : isNormCNF [[18], [0, 8], [13, 16], [13, 17], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 14 true = [[0, 8], [10, 18], [13, 16], [8, 9, 16], [9, 10, 17]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [10, 18], [13, 16], [8, 9, 16], [9, 10, 17]] = true := rfl
  have hr0_16 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 16 false = [[13], [0, 8], [8, 9], [10, 18], [14, 18], [9, 10, 17]] := rfl
  have hn0_16 : isNormCNF [[13], [0, 8], [8, 9], [10, 18], [14, 18], [9, 10, 17]] = true := rfl
  have hr1_16 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 16 true = [[0, 8], [10, 18], [14, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_16 : isNormCNF [[0, 8], [10, 18], [14, 18], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr0_17 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 17 false = [[0, 8], [9, 10], [10, 18], [13, 14], [13, 16], [14, 18], [8, 9, 16]] := rfl
  have hn0_17 : isNormCNF [[0, 8], [9, 10], [10, 18], [13, 14], [13, 16], [14, 18], [8, 9, 16]] = true := rfl
  have hr1_17 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 17 true = [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16]] := rfl
  have hn1_17 : isNormCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16]] = true := rfl
  have hr0_18 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 18 false = [[10], [14], [0, 8], [13, 16], [8, 9, 16]] := rfl
  have hn0_18 : isNormCNF [[10], [14], [0, 8], [13, 16], [8, 9, 16]] = true := rfl
  have hr1_18 : restrictCNF [[0, 8], [10, 18], [13, 16], [14, 18], [8, 9, 16], [9, 10, 17], [13, 14, 17]] 18 true = [[0, 8], [13, 16], [8, 9, 16], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_18 : isNormCNF [[0, 8], [13, 16], [8, 9, 16], [9, 10, 17], [13, 14, 17]] = true := rfl
  cnf_first_gate (vs := [0, 8, 9, 10, 13, 14, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_M8_rng_p_2174)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2182) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2174)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2182) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2182) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2174) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2174)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2182) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2182) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2174) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2174)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2182) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2182) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2174) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2174)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2182) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2182) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2174) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2174)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2182) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2182) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2174) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2174)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2182) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2182) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2174) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2174)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2179) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km3 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1965)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2176) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2178) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2180) (fg_km3 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km3 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2157) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2146)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2179) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_2163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km3 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1965)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2176) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2178) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2180) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km3 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2173) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2146)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2179) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2179) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2163) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_2163)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2176) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2139) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2176) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2179) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2179) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2163) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2179) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2179) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2163) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2179) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2179) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2163) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2163)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2176) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2139) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2176) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_2139)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2178) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2167) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2178) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2167)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2180) (fg_km4 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2180) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2180) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1965)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2146) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2146) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1965) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2146)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2176) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2176) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2139) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_2139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2176) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2176) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2139) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2176) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2176) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2139) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2139)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2180) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2178) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2180) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_2167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2178) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2146) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2167) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2146)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_2180) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2146) (fg_km4 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2146) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_2146)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_2184 : FcLB (evalCNF [[0, 8], [10, 18], [14, 18], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 13 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2183

theorem s_M8_rng_p_2185 : FcLB (evalCNF [[9, 17], [12, 13], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2186 : FcLB (evalCNF [[12, 13], [14, 18], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2187 : FcLB (evalCNF [[13], [9, 17]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1542

theorem s_M8_rng_p_2188 : FcLB (evalCNF [[9, 17], [12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2187

theorem s_M8_rng_p_2189 : FcLB (evalCNF [[14], [9, 17], [12, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2188

theorem s_M8_rng_p_2190 : FcLB (evalCNF [[13], [14, 18]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1023

theorem s_M8_rng_p_2191 : FcLB (evalCNF [[12, 13], [14, 18]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2190

theorem s_M8_rng_p_2192 : FcLB (evalCNF [[17], [12, 13], [14, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2191

theorem s_M8_rng_p_2193 : FcLB (evalCNF [[17], [12, 13]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2121

theorem s_M8_rng_p_2194 : FcLB (evalCNF [[14], [17], [12, 13]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2193

theorem s_M8_rng_p_2195 : FcLB (evalCNF [[9, 17], [12, 13], [14, 18], [13, 14, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2185 s_M8_rng_p_2186 s_M8_rng_p_2189 s_M8_rng_p_2192 s_M8_rng_p_2194

theorem s_M8_rng_p_2196 : FcLB (evalCNF [[8], [9, 17], [12, 13], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2195

theorem s_M8_rng_p_2197 : FcLB (evalCNF [[8, 9], [9, 17], [12, 13], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2195

theorem s_M8_rng_p_2198 : FcLB (evalCNF [[0, 8], [8, 9], [9, 17], [12, 13], [14, 18], [13, 14, 17]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2196 s_M8_rng_p_2197

theorem s_M8_rng_p_2199 : FcLB (evalCNF [[0, 8], [8, 9], [12, 13], [14, 18], [9, 10, 17], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2198

theorem s_M8_rng_p_2200 : FcLB (evalCNF [[8], [10, 17], [13, 16], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1186

theorem s_M8_rng_p_2201 : FcLB (evalCNF [[8, 16], [10, 17], [13, 16], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1186

theorem s_M8_rng_p_2202 : FcLB (evalCNF [[0, 8], [8, 16], [10, 17], [13, 16], [14, 18], [13, 14, 17]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2200 s_M8_rng_p_2201

theorem s_M8_rng_p_2203 : FcLB (evalCNF [[0, 8], [8, 16], [10, 17], [14, 18], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2202

theorem s_M8_rng_p_2204 : FcLB (evalCNF [[0, 8], [9, 10], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2205 : FcLB (evalCNF [[0, 8], [9, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_914

theorem s_M8_rng_p_2206 : FcLB (evalCNF [[16], [0, 8], [9, 10]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2205

theorem s_M8_rng_p_2207 : FcLB (evalCNF [[0, 8], [9, 10], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_718 s_M8_rng_p_2204 s_M8_rng_p_721 s_M8_rng_p_2206 s_M8_rng_p_727

theorem s_M8_rng_p_2208 : FcLB (evalCNF [[14], [0, 8], [9, 10], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2207

theorem s_M8_rng_p_2209 : FcLB (evalCNF [[0, 8], [9, 10], [13, 14], [13, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2207

theorem s_M8_rng_p_2210 : FcLB (evalCNF [[0, 8], [9, 10], [13, 14], [13, 16], [14, 18], [8, 9, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2208 s_M8_rng_p_2209

theorem s_M8_rng_p_2211 : FcLB (evalCNF [[0, 8], [9, 10], [13, 14], [14, 18], [8, 9, 16], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2210

theorem s_M8_rng_p_2212 : FcLB (evalCNF [[0, 8], [9, 17]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_972

theorem s_M8_rng_p_2213 : FcLB (evalCNF [[16], [0, 8], [9, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2212

theorem s_M8_rng_p_2214 : FcLB (evalCNF [[8], [12, 16]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_415

theorem s_M8_rng_p_2215 : FcLB (evalCNF [[0, 8], [12, 16]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2214

theorem s_M8_rng_p_2216 : FcLB (evalCNF [[9], [0, 8], [12, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2215

theorem s_M8_rng_p_2217 : FcLB (evalCNF [[9], [16], [0, 8]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2141

theorem s_M8_rng_p_2218 : FcLB (evalCNF [[0, 8], [9, 17], [12, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1980 s_M8_rng_p_1979 s_M8_rng_p_2213 s_M8_rng_p_2216 s_M8_rng_p_2217

theorem s_M8_rng_p_2219 : FcLB (evalCNF [[14], [0, 8], [9, 17], [12, 16], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2218

theorem s_M8_rng_p_2220 : FcLB (evalCNF [[0, 8], [9, 17], [12, 16], [14, 17], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2218

theorem s_M8_rng_p_2221 : FcLB (evalCNF [[0, 8], [9, 17], [12, 16], [14, 17], [14, 18], [8, 9, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2219 s_M8_rng_p_2220

theorem s_M8_rng_p_2222 : FcLB (evalCNF [[0, 8], [12, 16], [14, 17], [14, 18], [8, 9, 16], [9, 10, 17]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2221

theorem s_M8_rng_p_2223 : FcLB (evalCNF [[0, 8], [9, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_859

theorem s_M8_rng_p_2224 : FcLB (evalCNF [[16], [0, 8], [9, 10]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2223

theorem s_M8_rng_p_2225 : FcLB (evalCNF [[0, 8], [9, 10], [12, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_2204 s_M8_rng_p_1979 s_M8_rng_p_2224 s_M8_rng_p_2216 s_M8_rng_p_2217

theorem s_M8_rng_p_2226 : FcLB (evalCNF [[0, 8], [9, 10], [8, 9, 16], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2225

theorem s_M8_rng_p_2227 : FcLB (evalCNF [[0, 8], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2226

theorem s_M8_rng_p_2228 : FcLB (evalCNF [[9, 16], [13, 17], [9, 10, 17], [12, 13, 16]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_323 s_M8_rng_p_1271

theorem s_M8_rng_p_2229 : FcLB (evalCNF [[13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2228

theorem s_M8_rng_p_2230 : FcLB (evalCNF [[0, 8], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2229

theorem s_M8_rng_p_2231 : FcLB (evalCNF [[18], [0, 8], [13, 17], [8, 9, 16], [9, 10, 17], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2230

theorem s_M8_rng_p_2232 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2233 : FcLB (evalCNF [[8], [13, 14], [13, 16], [14, 18]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2232

theorem s_M8_rng_p_2234 : FcLB (evalCNF [[8, 16], [13, 14], [13, 16], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2235 : FcLB (evalCNF [[0, 8], [8, 16], [13, 14], [13, 16], [14, 18]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2233 s_M8_rng_p_2234

theorem s_M8_rng_p_2236 : FcLB (evalCNF [[0, 8], [13, 14], [13, 16], [14, 18], [8, 9, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2235

theorem s_M8_rng_p_2237 : FcLB (evalCNF [[0, 8], [13, 16], [14, 18], [8, 9, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2236

theorem s_M8_rng_p_2238 : FcLB (evalCNF [[0, 8], [14, 18], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2237

theorem s_M8_rng_p_2239 : FcLB (evalCNF [[8], [9, 17], [13, 16], [13, 17]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1408

theorem s_M8_rng_p_2240 : FcLB (evalCNF [[0, 8], [9, 17], [13, 16], [13, 17], [8, 9, 16]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2239 s_M8_rng_p_965

theorem s_M8_rng_p_2241 : FcLB (evalCNF [[0, 8], [9, 17], [13, 16], [8, 9, 16], [13, 14, 17]]) 9 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2240 s_M8_rng_p_2137

theorem s_M8_rng_p_2242 : FcLB (evalCNF [[0, 8], [9, 17], [8, 9, 16], [12, 13, 16], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2241

theorem s_M8_rng_p_2243 : FcLB (evalCNF [[0, 8], [8, 9, 16], [9, 10, 17], [12, 13, 16], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2242

theorem s_M8_rng_p_2244 : FcLB (evalCNF [[0, 8], [8, 9], [9, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2245 : FcLB (evalCNF [[14], [0, 8], [8, 9], [9, 17]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2244

theorem s_M8_rng_p_2246 : FcLB (evalCNF [[0, 8], [8, 9], [9, 17], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_2247 : FcLB (evalCNF [[0, 8], [8, 9], [9, 17], [14, 17], [14, 18]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_2245 s_M8_rng_p_2246

theorem s_M8_rng_p_2248 : FcLB (evalCNF [[0, 8], [8, 9], [9, 17], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2247

theorem s_M8_rng_p_2249 : FcLB (evalCNF [[0, 8], [9, 17], [14, 18], [8, 9, 16], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_2248

end FcKernel.Certs
