import FcKernel.CertHelpers
import FcKernel.Certs.M8_rim_p_c0
import FcKernel.Certs.M8_rim_p_c1
import FcKernel.Certs.M8_rim_p_c2
import FcKernel.Certs.M8_rim_p_c3
import FcKernel.Certs.M8_rim_p_c4
import FcKernel.Certs.M8_rim_p_c5
import FcKernel.Certs.M8_rim_p_c6
import FcKernel.Certs.M8_rim_p_c7
import FcKernel.Certs.M8_rim_p_c8
import FcKernel.Certs.M8_rim_p_c9
import FcKernel.Certs.M8_rim_p_c10
import FcKernel.Certs.M8_rim_p_c11
import FcKernel.Certs.M8_rim_p_c12
import FcKernel.Certs.M8_rim_p_c13
import FcKernel.Certs.M8_rim_p_c14
import FcKernel.Certs.M8_rim_p_c15

namespace FcKernel.Certs

theorem s_M8_rim_p_4000 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [12, 13], [13, 14], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3999

theorem s_M8_rim_p_4001 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [13, 14], [6, 12, 13], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4000

theorem s_M8_rim_p_4002 : FcLB (evalCNF [[13], [8, 9], [8, 16], [10, 11], [11, 16], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3957

theorem s_M8_rim_p_4003 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [11, 16], [13, 18], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3957

theorem s_M8_rim_p_4004 : FcLB (evalCNF [[6, 13], [8, 9], [8, 16], [10, 11], [11, 16], [13, 18], [9, 10, 18]]) 11 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4002 s_M8_rim_p_4003

theorem s_M8_rim_p_4005 : FcLB (evalCNF [[6, 13], [8, 9], [8, 16], [11, 16], [13, 18], [9, 10, 18], [10, 11, 15]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4004

theorem s_M8_rim_p_4006 : FcLB (evalCNF [[6, 13], [8, 9], [8, 16], [11, 16], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4005

theorem s_M8_rim_p_4007 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [12, 13], [13, 18], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2611

theorem s_M8_rim_p_4008 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [12, 13], [13, 18], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4007

theorem s_M8_rim_p_4009 : FcLB (evalCNF [[11, 15], [12, 13], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4010 : FcLB (evalCNF [[8, 16], [12, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2263

theorem s_M8_rim_p_4011 : FcLB (evalCNF [[11], [8, 16], [12, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4010

theorem s_M8_rim_p_4012 : FcLB (evalCNF [[11, 15], [12, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2471

theorem s_M8_rim_p_4013 : FcLB (evalCNF [[16], [11, 15], [12, 13]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4012

theorem s_M8_rim_p_4014 : FcLB (evalCNF [[11], [16], [12, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2256

theorem s_M8_rim_p_4015 : FcLB (evalCNF [[8, 16], [11, 15], [12, 13], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2414 s_M8_rim_p_4009 s_M8_rim_p_4011 s_M8_rim_p_4013 s_M8_rim_p_4014

theorem s_M8_rim_p_4016 : FcLB (evalCNF [[9], [8, 16], [11, 15], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4015

theorem s_M8_rim_p_4017 : FcLB (evalCNF [[8, 9], [8, 16], [11, 15], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4015

theorem s_M8_rim_p_4018 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [12, 13], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4016 s_M8_rim_p_4017

theorem s_M8_rim_p_4019 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [12, 13], [11, 12, 16], [13, 14, 18]]) 12 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4008 s_M8_rim_p_4018

theorem s_M8_rim_p_4020 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [6, 12, 13], [11, 12, 16], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4019

theorem s_M8_rim_p_4021 : FcLB (evalCNF [[8, 9], [10, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1619

theorem s_M8_rim_p_4022 : FcLB (evalCNF [[18], [8, 9], [10, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4021

theorem s_M8_rim_p_4023 : FcLB (evalCNF [[8, 9], [10, 15], [14, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_395 s_M8_rim_p_312 s_M8_rim_p_4022 s_M8_rim_p_319 s_M8_rim_p_320

theorem s_M8_rim_p_4024 : FcLB (evalCNF [[8, 9], [10, 15], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4023

theorem s_M8_rim_p_4025 : FcLB (evalCNF [[6, 13], [8, 9], [10, 15], [9, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4024

theorem s_M8_rim_p_4026 : FcLB (evalCNF [[8, 9], [10, 15], [6, 12, 13], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4025

theorem s_M8_rim_p_4027 : FcLB (evalCNF [[8, 9], [6, 12, 13], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4026

theorem s_M8_rim_p_4028 : FcLB (evalCNF [[8], [11, 12], [6, 12, 13], [9, 10, 18], [10, 11, 15], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3921

theorem s_M8_rim_p_4029 : FcLB (evalCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3853

theorem s_M8_rim_p_4030 : FcLB (evalCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3967

theorem s_M8_rim_p_4031 : FcLB (evalCNF [[8, 9], [8, 16], [13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3862

theorem s_M8_rim_p_4032 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4031

theorem s_M8_rim_p_4033 : FcLB (evalCNF [[10, 18], [12, 13], [13, 18], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1785

theorem s_M8_rim_p_4034 : FcLB (evalCNF [[10, 18], [12, 13], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4033

theorem s_M8_rim_p_4035 : FcLB (evalCNF [[10, 18], [6, 12, 13], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4034

theorem s_M8_rim_p_4036 : FcLB (evalCNF [[8], [10, 18], [6, 12, 13], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4035

theorem s_M8_rim_p_4037 : FcLB (evalCNF [[8, 16], [11, 15], [6, 12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3405

theorem s_M8_rim_p_4038 : FcLB (evalCNF [[8, 16], [11, 15], [13, 18], [6, 12, 13], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4037

theorem s_M8_rim_p_4039 : FcLB (evalCNF [[8, 16], [11, 15], [6, 12, 13], [11, 12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4038

theorem s_M8_rim_p_4040 : FcLB (evalCNF [[8, 16], [6, 12, 13], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4039

theorem s_M8_rim_p_4041 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [6, 12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3048

theorem s_M8_rim_p_4042 : FcLB (evalCNF [[8], [10, 11], [10, 18], [12, 13], [13, 18], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1846

theorem s_M8_rim_p_4043 : FcLB (evalCNF [[8, 16], [10, 11], [12, 13], [13, 18], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3042

theorem s_M8_rim_p_4044 : FcLB (evalCNF [[10, 11], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2008

theorem s_M8_rim_p_4045 : FcLB (evalCNF [[16], [10, 11], [12, 13]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4044

theorem s_M8_rim_p_4046 : FcLB (evalCNF [[8, 16], [10, 11], [12, 13], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_475 s_M8_rim_p_3039 s_M8_rim_p_3137 s_M8_rim_p_4045 s_M8_rim_p_3140

theorem s_M8_rim_p_4047 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4046

theorem s_M8_rim_p_4048 : FcLB (evalCNF [[10, 11], [12, 13], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4049 : FcLB (evalCNF [[10, 11], [12, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2479

theorem s_M8_rim_p_4050 : FcLB (evalCNF [[16], [10, 11], [12, 13]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4049

theorem s_M8_rim_p_4051 : FcLB (evalCNF [[8, 16], [10, 11], [12, 13], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2414 s_M8_rim_p_4048 s_M8_rim_p_4011 s_M8_rim_p_4050 s_M8_rim_p_4014

theorem s_M8_rim_p_4052 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [12, 13], [13, 18], [9, 10, 18], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 18) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4042 s_M8_rim_p_3025 s_M8_rim_p_4043 s_M8_rim_p_4047 s_M8_rim_p_4051

theorem s_M8_rim_p_4053 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4052

theorem s_M8_rim_p_4054 : FcLB (evalCNF [[8, 9], [8, 16], [13, 18], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4053

theorem s_M8_rim_p_4055 : FcLB (evalCNF [[18], [10, 11]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_485

theorem s_M8_rim_p_4056 : FcLB (evalCNF [[10, 11], [13, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4055

theorem s_M8_rim_p_4057 : FcLB (evalCNF [[9], [10, 11], [13, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4056

theorem s_M8_rim_p_4058 : FcLB (evalCNF [[8, 9], [10, 11], [13, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_759 s_M8_rim_p_892 s_M8_rim_p_3987 s_M8_rim_p_4057 s_M8_rim_p_3990

theorem s_M8_rim_p_4059 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [12, 13], [13, 18], [9, 10, 18], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 12) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1600 s_M8_rim_p_3008 s_M8_rim_p_3013 s_M8_rim_p_3009 s_M8_rim_p_4058

theorem s_M8_rim_p_4060 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [13, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4059

theorem s_M8_rim_p_4061 : FcLB (evalCNF [[8, 9], [8, 16], [12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4060

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_4062 : FcLB (evalCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 15 :=
  have hn : isNormCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_6 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 6 false = [[8, 9], [8, 16], [12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] := rfl
  have hn0_6 : isNormCNF [[8, 9], [8, 16], [12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr1_6 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 6 true = [[8, 9], [8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_6 : isNormCNF [[8, 9], [8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 8 false = [[9], [16], [6, 12, 13], [10, 11, 15], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [6, 12, 13], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 8 true = [[6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 9 false = [[8], [10, 18], [6, 12, 13], [10, 11, 15], [11, 12, 16], [13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [10, 18], [6, 12, 13], [10, 11, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 9 true = [[8, 16], [6, 12, 13], [10, 11, 15], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [6, 12, 13], [10, 11, 15], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 10 false = [[8, 9], [8, 16], [9, 18], [11, 15], [6, 12, 13], [11, 12, 16], [13, 14, 18]] := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 10 true = [[8, 9], [8, 16], [6, 12, 13], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 16], [6, 12, 13], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 11 false = [[8, 9], [8, 16], [10, 15], [12, 16], [6, 12, 13], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[8, 9], [8, 16], [10, 15], [12, 16], [6, 12, 13], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 11 true = [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 12 false = [[6, 13], [8, 9], [8, 16], [11, 16], [9, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hn0_12 : isNormCNF [[6, 13], [8, 9], [8, 16], [11, 16], [9, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 12 true = [[8, 9], [8, 16], [9, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 16], [9, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 13 false = [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_13 : isNormCNF [[6, 12], [8, 9], [8, 16], [14, 18], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 13 true = [[8, 9], [8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 16], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 14 false = [[8, 9], [8, 16], [13, 18], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_14 : isNormCNF [[8, 9], [8, 16], [13, 18], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 14 true = [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 15 false = [[8, 9], [8, 16], [10, 11], [6, 12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] := rfl
  have hn0_15 : isNormCNF [[8, 9], [8, 16], [10, 11], [6, 12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 15 true = [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 16 false = [[8], [11, 12], [6, 12, 13], [9, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [11, 12], [6, 12, 13], [9, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 16 true = [[8, 9], [6, 12, 13], [9, 10, 18], [10, 11, 15], [13, 14, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [6, 12, 13], [9, 10, 18], [10, 11, 15], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 18 false = [[8, 9], [8, 16], [9, 10], [13, 14], [6, 12, 13], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_18 : isNormCNF [[8, 9], [8, 16], [9, 10], [13, 14], [6, 12, 13], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 16], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]] 18 true = [[8, 9], [8, 16], [6, 12, 13], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 16], [6, 12, 13], [10, 11, 15], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4061) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4032) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4061) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4032)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4061) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4032)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4061) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4032)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_M8_rim_p_4061) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_M8_rim_p_4061) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4054) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4030) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4054) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4030)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4041) (fg_km2_d2 hn hn0_6 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4029) (fg_km2_d2 hn hn1_6 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4041) (fg_km2_d2 hn hn1_6 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4029)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4061) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4032)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001) (fg_km1_d2 hn hn1_18 hr0_6 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4061) (fg_km2_d2 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001) (fg_km1_d2 hn hn1_18 hr1_6 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4032)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km6 hn hn0_8 hr0_8 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4040 rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4054) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4030) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4041) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4029) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km6 hn hn0_8 hr0_8 hr1_16 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4027 rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001) (fg_km4 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3922)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4054) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4041) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4029)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km6 hn hn1_9 hr1_9 hr1_16 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4027 rfl (le_of_ble rfl) s_M8_rim_p_4028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4036) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4054) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_M8_rim_p_4041) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001) (fg_km3 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4020)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4054) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_M8_rim_p_4041) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001) (fg_km3 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3996)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4054) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4041) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4029)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001) (fg_km3 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4006)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4054) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_4030) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_M8_rim_p_4054) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4041) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4029)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3985) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001) (fg_km4 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4054) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4054) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4030) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4030)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4054) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4054) (fg_km1_d1 hn hr0_14 rfl (le_of_ble rfl) s_M8_rim_p_4054) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4030) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4041) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4029)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4041) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4029)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4028) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_4001)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_4063 : FcLB (evalCNF [[8, 9], [8, 16], [0, 14, 15], [6, 12, 13], [9, 10, 18], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 17 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3918 s_M8_rim_p_4062

theorem s_M8_rim_p_4064 : FcLB (evalCNF [[8, 9], [8, 16], [0, 14, 15], [6, 12, 13], [10, 11, 15], [11, 12, 16], [13, 14, 18], [3, 9, 10, 18]]) 18 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4063

theorem s_M8_rim_p_4065 : FcLB (evalCNF [[8, 9], [8, 16], [0, 14, 15], [6, 12, 13], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18], [7, 13, 14, 18]]) 19 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4064

theorem s_M8_rim_p_4066 : FcLB (evalCNF [[8, 16], [0, 14, 15], [2, 8, 9], [6, 12, 13], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18], [7, 13, 14, 18]]) 20 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4065

theorem s_M8_rim_p_4067 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [2, 8, 9], [6, 12, 13], [10, 11, 15], [11, 12, 16], [3, 9, 10, 18], [7, 13, 14, 18]]) 21 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4066

theorem s_M8_rim_p_4068 : FcLB (evalCNF [[1, 8], [11, 12], [14, 15], [3, 9, 10], [6, 12, 17], [10, 11, 15], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3383

theorem s_M8_rim_p_4069 : FcLB (evalCNF [[6, 17], [11, 16], [14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3380

theorem s_M8_rim_p_4070 : FcLB (evalCNF [[10, 11], [1, 8, 16], [3, 9, 10], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3562

theorem s_M8_rim_p_4071 : FcLB (evalCNF [[14], [10, 11], [1, 8, 16], [3, 9, 10], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4070

theorem s_M8_rim_p_4072 : FcLB (evalCNF [[9], [6, 12], [8, 16], [11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3502

theorem s_M8_rim_p_4073 : FcLB (evalCNF [[3, 9], [6, 12], [8, 9], [8, 16], [11, 15], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4072 s_M8_rim_p_3978

theorem s_M8_rim_p_4074 : FcLB (evalCNF [[3, 9], [6, 12], [8, 9], [11, 15], [1, 8, 16], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4073

theorem s_M8_rim_p_4075 : FcLB (evalCNF [[1, 16], [3, 9], [9, 17], [11, 15], [12, 17], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2813 s_M8_rim_p_2814

theorem s_M8_rim_p_4076 : FcLB (evalCNF [[1, 16], [3, 9], [9, 17], [11, 15], [6, 12, 17], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4075

theorem s_M8_rim_p_4077 : FcLB (evalCNF [[3, 9], [12, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4078 : FcLB (evalCNF [[1, 8], [3, 9], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4079 : FcLB (evalCNF [[3, 9], [12, 17]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1341

theorem s_M8_rim_p_4080 : FcLB (evalCNF [[8], [3, 9], [12, 17]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4079

theorem s_M8_rim_p_4081 : FcLB (evalCNF [[1, 8], [3, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1281

theorem s_M8_rim_p_4082 : FcLB (evalCNF [[17], [1, 8], [3, 9]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4081

theorem s_M8_rim_p_4083 : FcLB (evalCNF [[3, 9]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_92

theorem s_M8_rim_p_4084 : FcLB (evalCNF [[17], [3, 9]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4083

theorem s_M8_rim_p_4085 : FcLB (evalCNF [[8], [17], [3, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4084

theorem s_M8_rim_p_4086 : FcLB (evalCNF [[1, 8], [3, 9], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4077 s_M8_rim_p_4078 s_M8_rim_p_4080 s_M8_rim_p_4082 s_M8_rim_p_4085

theorem s_M8_rim_p_4087 : FcLB (evalCNF [[11], [1, 8], [3, 9], [12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4086

theorem s_M8_rim_p_4088 : FcLB (evalCNF [[1, 8], [3, 9], [11, 12], [12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4086

theorem s_M8_rim_p_4089 : FcLB (evalCNF [[1, 8], [3, 9], [11, 12], [11, 15], [12, 17], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4087 s_M8_rim_p_4088

theorem s_M8_rim_p_4090 : FcLB (evalCNF [[1, 8], [3, 9], [11, 12], [11, 15], [6, 12, 17], [8, 9, 17]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4089

theorem s_M8_rim_p_4091 : FcLB (evalCNF [[3, 9], [8, 16], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4092 : FcLB (evalCNF [[3, 9], [6, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4093 : FcLB (evalCNF [[3, 9], [8, 16]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_509

theorem s_M8_rim_p_4094 : FcLB (evalCNF [[17], [3, 9], [8, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4093

theorem s_M8_rim_p_4095 : FcLB (evalCNF [[3, 9], [6, 17]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3412

theorem s_M8_rim_p_4096 : FcLB (evalCNF [[8], [3, 9], [6, 17]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4095

theorem s_M8_rim_p_4097 : FcLB (evalCNF [[8], [3, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4083

theorem s_M8_rim_p_4098 : FcLB (evalCNF [[8], [17], [3, 9]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4097

theorem s_M8_rim_p_4099 : FcLB (evalCNF [[3, 9], [6, 17], [8, 16], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4091 s_M8_rim_p_4092 s_M8_rim_p_4094 s_M8_rim_p_4096 s_M8_rim_p_4098

theorem s_M8_rim_p_4100 : FcLB (evalCNF [[11], [3, 9], [6, 17], [8, 16], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4099

theorem s_M8_rim_p_4101 : FcLB (evalCNF [[3, 9], [6, 17], [8, 16], [11, 16], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4099

theorem s_M8_rim_p_4102 : FcLB (evalCNF [[3, 9], [6, 17], [8, 16], [11, 15], [11, 16], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4100 s_M8_rim_p_4101

theorem s_M8_rim_p_4103 : FcLB (evalCNF [[3, 9], [6, 17], [11, 15], [11, 16], [1, 8, 16], [8, 9, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4102

theorem s_M8_rim_p_4104 : FcLB (evalCNF [[1, 8], [3, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1117

theorem s_M8_rim_p_4105 : FcLB (evalCNF [[17], [1, 8], [3, 9]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4104

theorem s_M8_rim_p_4106 : FcLB (evalCNF [[1, 8], [3, 9], [6, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4078 s_M8_rim_p_4092 s_M8_rim_p_4105 s_M8_rim_p_4096 s_M8_rim_p_4098

theorem s_M8_rim_p_4107 : FcLB (evalCNF [[1, 8], [3, 9], [6, 12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4106

theorem s_M8_rim_p_4108 : FcLB (evalCNF [[3, 9], [1, 8, 16], [6, 12, 17], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4107

theorem s_M8_rim_p_4109 : FcLB (evalCNF [[8, 17], [12, 16], [12, 17], [1, 8, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4110 : FcLB (evalCNF [[8, 17], [12, 16], [1, 8, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4111 : FcLB (evalCNF [[8, 17], [12, 16], [1, 8, 16], [6, 12, 17]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4109 s_M8_rim_p_4110

theorem s_M8_rim_p_4112 : FcLB (evalCNF [[12, 16], [1, 8, 16], [6, 12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4111

theorem s_M8_rim_p_4113 : FcLB (evalCNF [[3, 9], [12, 16], [1, 8, 16], [6, 12, 17], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4112

theorem s_M8_rim_p_4114 : FcLB (evalCNF [[15], [3, 9], [12, 16], [1, 8, 16], [6, 12, 17], [8, 9, 17]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4113

theorem s_M8_rim_p_4115 : FcLB (evalCNF [[3, 9], [9, 17], [11, 12], [11, 15], [12, 17]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_952 s_M8_rim_p_953

theorem s_M8_rim_p_4116 : FcLB (evalCNF [[3, 9], [11, 12], [11, 15], [12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4115

theorem s_M8_rim_p_4117 : FcLB (evalCNF [[3, 9], [11, 15], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4116

theorem s_M8_rim_p_4118 : FcLB (evalCNF [[3, 9], [11, 15], [6, 12, 17], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4117

theorem s_M8_rim_p_4119 : FcLB (evalCNF [[3, 9], [8, 16], [12, 16], [12, 17], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2672 s_M8_rim_p_129

theorem s_M8_rim_p_4120 : FcLB (evalCNF [[3, 9], [12, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4121 : FcLB (evalCNF [[3, 9], [12, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4084

theorem s_M8_rim_p_4122 : FcLB (evalCNF [[8], [3, 9], [12, 17]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4121

theorem s_M8_rim_p_4123 : FcLB (evalCNF [[3, 9], [8, 16], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4120 s_M8_rim_p_2676 s_M8_rim_p_4122 s_M8_rim_p_2679 s_M8_rim_p_1342

theorem s_M8_rim_p_4124 : FcLB (evalCNF [[3, 9], [8, 16], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4119 s_M8_rim_p_4123

theorem s_M8_rim_p_4125 : FcLB (evalCNF [[3, 9], [8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4124

theorem s_M8_rim_p_4126 : FcLB (evalCNF [[3, 9], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4125

theorem s_M8_rim_p_4127 : FcLB (evalCNF [[3, 9], [8, 9], [8, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4128 : FcLB (evalCNF [[11], [3, 9], [8, 9], [8, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4127

theorem s_M8_rim_p_4129 : FcLB (evalCNF [[3, 9], [8, 9], [8, 16], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4130 : FcLB (evalCNF [[3, 9], [8, 9], [8, 16], [11, 15], [11, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4128 s_M8_rim_p_4129

theorem s_M8_rim_p_4131 : FcLB (evalCNF [[3, 9], [8, 9], [8, 16], [11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4130

theorem s_M8_rim_p_4132 : FcLB (evalCNF [[3, 9], [8, 16], [11, 15], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4131

theorem s_M8_rim_p_4133 : FcLB (evalCNF [[3, 9], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4132

theorem s_M8_rim_p_4134 : FcLB (evalCNF [[8, 16], [11, 15], [6, 12, 17], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2596

theorem s_M8_rim_p_4135 : FcLB (evalCNF [[11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4134

theorem s_M8_rim_p_4136 : FcLB (evalCNF [[8, 17], [12, 16], [12, 17], [1, 8, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4137 : FcLB (evalCNF [[8, 17], [12, 16], [1, 8, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4138 : FcLB (evalCNF [[8, 17], [12, 16], [1, 8, 16], [6, 12, 17]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4136 s_M8_rim_p_4137

theorem s_M8_rim_p_4139 : FcLB (evalCNF [[8, 17], [1, 8, 16], [6, 12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4138

theorem s_M8_rim_p_4140 : FcLB (evalCNF [[8, 17], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4139

theorem s_M8_rim_p_4141 : FcLB (evalCNF [[3], [8, 17], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4140

theorem s_M8_rim_p_4142 : FcLB (evalCNF [[9], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3460

theorem s_M8_rim_p_4143 : FcLB (evalCNF [[3, 9], [8, 16]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3354

theorem s_M8_rim_p_4144 : FcLB (evalCNF [[17], [3, 9], [8, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4143

theorem s_M8_rim_p_4145 : FcLB (evalCNF [[3, 9], [8, 16], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4077 s_M8_rim_p_4091 s_M8_rim_p_4080 s_M8_rim_p_4144 s_M8_rim_p_4085

theorem s_M8_rim_p_4146 : FcLB (evalCNF [[3, 9], [12, 17], [1, 8, 16], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4145

theorem s_M8_rim_p_4147 : FcLB (evalCNF [[3, 9], [1, 8, 16], [6, 12, 17], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4146

theorem s_M8_rim_p_4148 : FcLB (evalCNF [[11], [3, 9], [1, 8, 16], [6, 12, 17], [8, 9, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4147

theorem s_M8_rim_p_4149 : FcLB (evalCNF [[3, 9], [8, 16], [11, 15], [6, 12, 17], [8, 9, 17], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4134

theorem s_M8_rim_p_4150 : FcLB (evalCNF [[3, 9], [8, 16], [12, 16], [12, 17], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2616 s_M8_rim_p_512

theorem s_M8_rim_p_4151 : FcLB (evalCNF [[3, 9], [8, 16], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4152 : FcLB (evalCNF [[3, 9], [8, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4097

theorem s_M8_rim_p_4153 : FcLB (evalCNF [[17], [3, 9], [8, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4152

theorem s_M8_rim_p_4154 : FcLB (evalCNF [[3, 9], [8, 16], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4151 s_M8_rim_p_501 s_M8_rim_p_4153 s_M8_rim_p_508 s_M8_rim_p_510

theorem s_M8_rim_p_4155 : FcLB (evalCNF [[3, 9], [8, 16], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4150 s_M8_rim_p_4154

theorem s_M8_rim_p_4156 : FcLB (evalCNF [[3, 9], [12, 17], [1, 8, 16], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4155

theorem s_M8_rim_p_4157 : FcLB (evalCNF [[3, 9], [11, 15], [12, 17], [1, 8, 16], [8, 9, 17], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4156

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_4158 : FcLB (evalCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]]) 13 :=
  have hn : isNormCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_1 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 1 false = [[3, 9], [8, 16], [11, 15], [6, 12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hn0_1 : isNormCNF [[3, 9], [8, 16], [11, 15], [6, 12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr1_1 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 1 true = [[3, 9], [11, 15], [6, 12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_1 : isNormCNF [[3, 9], [11, 15], [6, 12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_3 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 3 false = [[9], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]] := rfl
  have hn0_3 : isNormCNF [[9], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]] = true := rfl
  have hr1_3 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 3 true = [[11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_3 : isNormCNF [[11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_6 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 6 false = [[3, 9], [11, 15], [12, 17], [1, 8, 16], [8, 9, 17], [11, 12, 16]] := rfl
  have hn0_6 : isNormCNF [[3, 9], [11, 15], [12, 17], [1, 8, 16], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr1_6 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 6 true = [[3, 9], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_6 : isNormCNF [[3, 9], [11, 15], [1, 8, 16], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_8 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 8 false = [[1, 16], [3, 9], [9, 17], [11, 15], [6, 12, 17], [11, 12, 16]] := rfl
  have hn0_8 : isNormCNF [[1, 16], [3, 9], [9, 17], [11, 15], [6, 12, 17], [11, 12, 16]] = true := rfl
  have hr1_8 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 8 true = [[3, 9], [11, 15], [6, 12, 17], [11, 12, 16]] := rfl
  have hn1_8 : isNormCNF [[3, 9], [11, 15], [6, 12, 17], [11, 12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 9 false = [[3], [8, 17], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]] := rfl
  have hn0_9 : isNormCNF [[3], [8, 17], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 9 true = [[11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]] := rfl
  have hn1_9 : isNormCNF [[11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 11 false = [[15], [3, 9], [12, 16], [1, 8, 16], [6, 12, 17], [8, 9, 17]] := rfl
  have hn0_11 : isNormCNF [[15], [3, 9], [12, 16], [1, 8, 16], [6, 12, 17], [8, 9, 17]] = true := rfl
  have hr1_11 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 11 true = [[3, 9], [1, 8, 16], [6, 12, 17], [8, 9, 17]] := rfl
  have hn1_11 : isNormCNF [[3, 9], [1, 8, 16], [6, 12, 17], [8, 9, 17]] = true := rfl
  have hr0_12 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 12 false = [[3, 9], [6, 17], [11, 15], [11, 16], [1, 8, 16], [8, 9, 17]] := rfl
  have hn0_12 : isNormCNF [[3, 9], [6, 17], [11, 15], [11, 16], [1, 8, 16], [8, 9, 17]] = true := rfl
  have hr1_12 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 12 true = [[3, 9], [11, 15], [1, 8, 16], [8, 9, 17]] := rfl
  have hn1_12 : isNormCNF [[3, 9], [11, 15], [1, 8, 16], [8, 9, 17]] = true := rfl
  have hr0_15 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 15 false = [[11], [3, 9], [1, 8, 16], [6, 12, 17], [8, 9, 17]] := rfl
  have hn0_15 : isNormCNF [[11], [3, 9], [1, 8, 16], [6, 12, 17], [8, 9, 17]] = true := rfl
  have hr1_15 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 15 true = [[3, 9], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hr0_16 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 16 false = [[1, 8], [3, 9], [11, 12], [11, 15], [6, 12, 17], [8, 9, 17]] := rfl
  have hn0_16 : isNormCNF [[1, 8], [3, 9], [11, 12], [11, 15], [6, 12, 17], [8, 9, 17]] = true := rfl
  have hr1_16 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 16 true = [[3, 9], [11, 15], [6, 12, 17], [8, 9, 17]] := rfl
  have hn1_16 : isNormCNF [[3, 9], [11, 15], [6, 12, 17], [8, 9, 17]] = true := rfl
  have hr0_17 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 17 false = [[3, 9], [6, 12], [8, 9], [11, 15], [1, 8, 16], [11, 12, 16]] := rfl
  have hn0_17 : isNormCNF [[3, 9], [6, 12], [8, 9], [11, 15], [1, 8, 16], [11, 12, 16]] = true := rfl
  have hr1_17 : restrictCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [8, 9, 17], [11, 12, 16]] 17 true = [[3, 9], [11, 15], [1, 8, 16], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[3, 9], [11, 15], [1, 8, 16], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [1, 3, 6, 8, 9, 11, 12, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_4118) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_4118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4118) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4118) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4118) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4118) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4118) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4118)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km2_d2 hn hn0_1 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126) (fg_km2_d2 hn hn1_1 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km2_d2 hn hn1_1 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4118) (fg_km4 hn hn1_1 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4149) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4118) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4118)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4142) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4142) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4135) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_M8_rim_p_4135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4142) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4142) (fg_km6 hn hn0_3 hr0_3 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3447 rfl (le_of_ble rfl) s_M8_rim_p_4141) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4135) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_M8_rim_p_4135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4142) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4142) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4135) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4142) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4142) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4135) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km2_d2 hn hn0_3 hr0_3 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126) (fg_km2_d2 hn hn1_3 hr1_3 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km2_d2 hn hn1_3 hr1_3 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090) (fg_km1_d2 hn hn1_16 hr0_3 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4142) (fg_km2_d2 hn hn1_3 hr1_3 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090) (fg_km1_d2 hn hn1_16 hr1_3 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074) (fg_km1_d2 hn hn1_17 hr0_3 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4142) (fg_km2_d2 hn hn1_3 hr1_3 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074) (fg_km1_d2 hn hn1_17 hr1_3 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4135)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4157) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_4133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4157) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4157) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4133) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4157) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4157) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4133) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4157) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_M8_rim_p_4157) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4133) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km2_d2 hn hn0_6 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126) (fg_km2_d2 hn hn1_6 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km2_d2 hn hn1_6 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4157) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4133)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_M8_rim_p_4157) (fg_km2_d2 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074) (fg_km4 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4141) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4114) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4103) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090) (fg_km4 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4076) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4114) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4141) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4114) (fg_km6 hn hn1_9 hr1_9 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_4108 rfl (le_of_ble rfl) s_M8_rim_p_4114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4141) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4141) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4103) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4141) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4141) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4114) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4114) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4103) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_4103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126) (fg_km5 hn hn0_15 hr1_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4108 rfl (le_of_ble rfl) s_M8_rim_p_4114) (fg_km2_d1 hn hr1_15 rfl (le_of_ble rfl) s_M8_rim_p_4126)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4114) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4114) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074) (fg_km4 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4103) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4103) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4148) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4126)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4074) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_4090)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_4159 : FcLB (evalCNF [[3, 9], [11, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4158

theorem s_M8_rim_p_4160 : FcLB (evalCNF [[3, 9], [11, 15], [14, 15], [1, 8, 16], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4159

theorem s_M8_rim_p_4161 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [14, 15], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3630

theorem s_M8_rim_p_4162 : FcLB (evalCNF [[6, 12], [8, 9], [8, 16], [9, 10], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4161

theorem s_M8_rim_p_4163 : FcLB (evalCNF [[8, 16], [9, 10], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3467

theorem s_M8_rim_p_4164 : FcLB (evalCNF [[12], [9, 10], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1752

theorem s_M8_rim_p_4165 : FcLB (evalCNF [[6, 12], [9, 10], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4164

theorem s_M8_rim_p_4166 : FcLB (evalCNF [[16], [6, 12], [9, 10], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4165

theorem s_M8_rim_p_4167 : FcLB (evalCNF [[8], [9, 10], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1752

theorem s_M8_rim_p_4168 : FcLB (evalCNF [[8, 16], [9, 10], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4167

theorem s_M8_rim_p_4169 : FcLB (evalCNF [[12], [8, 16], [9, 10], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4168

theorem s_M8_rim_p_4170 : FcLB (evalCNF [[16], [9, 10], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3477

theorem s_M8_rim_p_4171 : FcLB (evalCNF [[12], [16], [9, 10], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4170

theorem s_M8_rim_p_4172 : FcLB (evalCNF [[6, 12], [8, 16], [9, 10], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3554 s_M8_rim_p_4163 s_M8_rim_p_4166 s_M8_rim_p_4169 s_M8_rim_p_4171

theorem s_M8_rim_p_4173 : FcLB (evalCNF [[6, 12], [8, 16], [9, 10], [14, 15], [2, 8, 9], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4162 s_M8_rim_p_4172

theorem s_M8_rim_p_4174 : FcLB (evalCNF [[6, 12], [9, 10], [14, 15], [1, 8, 16], [2, 8, 9], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4173

theorem s_M8_rim_p_4175 : FcLB (evalCNF [[6, 12], [14, 15], [1, 8, 16], [2, 8, 9], [3, 9, 10], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4174

theorem s_M8_rim_p_4176 : FcLB (evalCNF [[1, 16], [9, 10], [9, 17], [12, 17], [10, 11, 15], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3808

theorem s_M8_rim_p_4177 : FcLB (evalCNF [[1, 16], [9, 10], [9, 17], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4176

theorem s_M8_rim_p_4178 : FcLB (evalCNF [[1, 16], [10, 11], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1826 s_M8_rim_p_1825 s_M8_rim_p_3391 s_M8_rim_p_3247 s_M8_rim_p_3249

theorem s_M8_rim_p_4179 : FcLB (evalCNF [[1, 16], [12, 17], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4178

theorem s_M8_rim_p_4180 : FcLB (evalCNF [[1, 16], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4179

theorem s_M8_rim_p_4181 : FcLB (evalCNF [[1, 16], [12, 17], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3394

theorem s_M8_rim_p_4182 : FcLB (evalCNF [[1, 16], [9, 10], [12, 17], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4181

theorem s_M8_rim_p_4183 : FcLB (evalCNF [[15], [1, 16], [12, 17], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1826

theorem s_M8_rim_p_4184 : FcLB (evalCNF [[1, 16], [12, 17], [14, 15], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4183

theorem s_M8_rim_p_4185 : FcLB (evalCNF [[10], [1, 16], [12, 17], [14, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4184

theorem s_M8_rim_p_4186 : FcLB (evalCNF [[9], [1, 16], [12, 17], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1826

theorem s_M8_rim_p_4187 : FcLB (evalCNF [[1, 16], [9, 10], [12, 17], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4186

theorem s_M8_rim_p_4188 : FcLB (evalCNF [[15], [1, 16], [9, 10], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4187

theorem s_M8_rim_p_4189 : FcLB (evalCNF [[1, 16], [12, 17], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4190 : FcLB (evalCNF [[10], [1, 16], [12, 17], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4189

theorem s_M8_rim_p_4191 : FcLB (evalCNF [[10], [15], [1, 16], [12, 17], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4190

theorem s_M8_rim_p_4192 : FcLB (evalCNF [[1, 16], [9, 10], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4180 s_M8_rim_p_4182 s_M8_rim_p_4185 s_M8_rim_p_4188 s_M8_rim_p_4191

theorem s_M8_rim_p_4193 : FcLB (evalCNF [[1, 16], [9, 10], [12, 17], [14, 15], [2, 9, 17], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4177 s_M8_rim_p_4192

theorem s_M8_rim_p_4194 : FcLB (evalCNF [[1, 16], [12, 17], [14, 15], [2, 9, 17], [3, 9, 10], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4193

theorem s_M8_rim_p_4195 : FcLB (evalCNF [[1, 16], [14, 15], [2, 9, 17], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4194

theorem s_M8_rim_p_4196 : FcLB (evalCNF [[8, 16], [8, 17], [12, 17], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3150

theorem s_M8_rim_p_4197 : FcLB (evalCNF [[8, 16], [8, 17], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4196

theorem s_M8_rim_p_4198 : FcLB (evalCNF [[8, 16], [8, 17], [12, 17], [10, 11, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2630

theorem s_M8_rim_p_4199 : FcLB (evalCNF [[3, 10], [8, 16], [8, 17], [12, 17], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4198

theorem s_M8_rim_p_4200 : FcLB (evalCNF [[15], [8, 16], [8, 17], [12, 17], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_469

theorem s_M8_rim_p_4201 : FcLB (evalCNF [[8, 16], [8, 17], [12, 17], [14, 15], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4200

theorem s_M8_rim_p_4202 : FcLB (evalCNF [[10], [8, 16], [8, 17], [12, 17], [14, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4201

theorem s_M8_rim_p_4203 : FcLB (evalCNF [[3, 10], [8, 16], [8, 17], [12, 17], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3142

theorem s_M8_rim_p_4204 : FcLB (evalCNF [[15], [3, 10], [8, 16], [8, 17], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4203

theorem s_M8_rim_p_4205 : FcLB (evalCNF [[10], [15], [8, 16], [8, 17], [12, 17], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4200

theorem s_M8_rim_p_4206 : FcLB (evalCNF [[3, 10], [8, 16], [8, 17], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_4197 s_M8_rim_p_4199 s_M8_rim_p_4202 s_M8_rim_p_4204 s_M8_rim_p_4205

theorem s_M8_rim_p_4207 : FcLB (evalCNF [[3, 10], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2442

theorem s_M8_rim_p_4208 : FcLB (evalCNF [[17], [3, 10], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2424

theorem s_M8_rim_p_4209 : FcLB (evalCNF [[3, 10], [12, 17], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4208

theorem s_M8_rim_p_4210 : FcLB (evalCNF [[16], [3, 10], [12, 17], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4209

theorem s_M8_rim_p_4211 : FcLB (evalCNF [[3, 10], [8, 16], [12, 17], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2436 s_M8_rim_p_4207 s_M8_rim_p_2446 s_M8_rim_p_4210 s_M8_rim_p_2452

theorem s_M8_rim_p_4212 : FcLB (evalCNF [[3, 10], [8, 16], [12, 17], [14, 15], [2, 8, 17], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4206 s_M8_rim_p_4211

theorem s_M8_rim_p_4213 : FcLB (evalCNF [[3, 10], [8, 16], [14, 15], [2, 8, 17], [6, 12, 17], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4212

theorem s_M8_rim_p_4214 : FcLB (evalCNF [[3, 10], [14, 15], [1, 8, 16], [2, 8, 17], [6, 12, 17], [10, 11, 15], [11, 12, 16]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4213

theorem s_M8_rim_p_4215 : FcLB (evalCNF [[1], [9, 10], [14, 15], [10, 11, 15]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1752

theorem s_M8_rim_p_4216 : FcLB (evalCNF [[1, 16], [9, 10], [14, 15], [10, 11, 15]]) 7 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4215

theorem s_M8_rim_p_4217 : FcLB (evalCNF [[12], [1, 16], [9, 10], [14, 15], [10, 11, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4216

theorem s_M8_rim_p_4218 : FcLB (evalCNF [[1, 16], [6, 12], [9, 10], [14, 15], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3554 s_M8_rim_p_3468 s_M8_rim_p_4166 s_M8_rim_p_4217 s_M8_rim_p_4171

theorem s_M8_rim_p_4219 : FcLB (evalCNF [[1, 16], [6, 12], [14, 15], [3, 9, 10], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4218

theorem s_M8_rim_p_4220 : FcLB (evalCNF [[1, 16], [14, 15], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4219

theorem s_M8_rim_p_4221 : FcLB (evalCNF [[14, 15], [1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16]]) 14 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4220

theorem s_M8_rim_p_4222 : FcLB (evalCNF [[10, 11], [1, 8, 16], [3, 9, 10], [6, 12, 17], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3387

theorem s_M8_rim_p_4223 : FcLB (evalCNF [[1, 8, 16], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4222

theorem s_M8_rim_p_4224 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [2, 8, 17], [11, 12, 16]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2592 s_M8_rim_p_2595

theorem s_M8_rim_p_4225 : FcLB (evalCNF [[8, 16], [11, 15], [2, 8, 17], [6, 12, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4224

theorem s_M8_rim_p_4226 : FcLB (evalCNF [[11, 15], [1, 8, 16], [2, 8, 17], [6, 12, 17], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4225

theorem s_M8_rim_p_4227 : FcLB (evalCNF [[1, 8, 16], [2, 8, 17], [6, 12, 17], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4226

theorem s_M8_rim_p_4228 : FcLB (evalCNF [[14, 15], [1, 8, 16], [2, 8, 17], [6, 12, 17], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4227

theorem s_M8_rim_p_4229 : FcLB (evalCNF [[14, 15], [1, 8, 16], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4228

theorem s_M8_rim_p_4230 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [2, 9, 17], [6, 12, 17]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3581

theorem s_M8_rim_p_4231 : FcLB (evalCNF [[9, 10], [11, 12], [2, 9, 17], [6, 12, 17], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4230

theorem s_M8_rim_p_4232 : FcLB (evalCNF [[11, 12], [2, 9, 17], [3, 9, 10], [6, 12, 17], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4231

theorem s_M8_rim_p_4233 : FcLB (evalCNF [[2, 9, 17], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4232

theorem s_M8_rim_p_4234 : FcLB (evalCNF [[14, 15], [2, 9, 17], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4233

theorem s_M8_rim_p_4235 : FcLB (evalCNF [[14, 15], [3, 9, 10], [6, 12, 17], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4234

theorem s_M8_rim_p_4236 : FcLB (evalCNF [[9, 10], [10, 11], [11, 16], [1, 8, 16], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3574

theorem s_M8_rim_p_4237 : FcLB (evalCNF [[9, 10], [11, 16], [1, 8, 16], [8, 9, 17], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4236

theorem s_M8_rim_p_4238 : FcLB (evalCNF [[11, 16], [1, 8, 16], [3, 9, 10], [8, 9, 17], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4237

theorem s_M8_rim_p_4239 : FcLB (evalCNF [[1, 8, 16], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4238

theorem s_M8_rim_p_4240 : FcLB (evalCNF [[14, 15], [1, 8, 16], [3, 9, 10], [8, 9, 17], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4239

theorem s_M8_rim_p_4241 : FcLB (evalCNF [[14, 15], [1, 8, 16], [3, 9, 10], [10, 11, 15], [11, 12, 16], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4240

theorem s_M8_rim_p_4242 : FcLB (evalCNF [[8, 17], [12, 16], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_4243 : FcLB (evalCNF [[12, 16], [12, 17], [8, 9, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4242

theorem s_M8_rim_p_4244 : FcLB (evalCNF [[12, 16], [12, 17], [1, 8, 16], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_512 s_M8_rim_p_4243

theorem s_M8_rim_p_4245 : FcLB (evalCNF [[10], [12, 16], [12, 17], [1, 8, 16], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4244

theorem s_M8_rim_p_4246 : FcLB (evalCNF [[12, 16], [12, 17], [1, 8, 16]]) 5 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2671

theorem s_M8_rim_p_4247 : FcLB (evalCNF [[12, 16], [12, 17], [1, 8, 16], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4109 s_M8_rim_p_4246

theorem s_M8_rim_p_4248 : FcLB (evalCNF [[9, 10], [12, 16], [12, 17], [1, 8, 16], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_4247

theorem s_M8_rim_p_4249 : FcLB (evalCNF [[9, 10], [10, 15], [12, 16], [12, 17], [1, 8, 16], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_4245 s_M8_rim_p_4248

end FcKernel.Certs
