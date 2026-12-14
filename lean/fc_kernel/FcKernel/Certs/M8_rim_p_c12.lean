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

namespace FcKernel.Certs

theorem s_M8_rim_p_3000 : FcLB (evalCNF [[0, 14], [8, 9], [12, 13], [13, 14, 18]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2999

theorem s_M8_rim_p_3001 : FcLB (evalCNF [[10], [0, 14], [8, 9], [12, 13], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3000

theorem s_M8_rim_p_3002 : FcLB (evalCNF [[11], [0, 14], [12, 13], [13, 14, 18]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2987

theorem s_M8_rim_p_3003 : FcLB (evalCNF [[0, 14], [10, 11], [12, 13], [13, 14, 18]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3002

theorem s_M8_rim_p_3004 : FcLB (evalCNF [[9], [0, 14], [10, 11], [12, 13], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3003

theorem s_M8_rim_p_3005 : FcLB (evalCNF [[10], [0, 14], [12, 13], [13, 14, 18]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1493

theorem s_M8_rim_p_3006 : FcLB (evalCNF [[9], [10], [0, 14], [12, 13], [13, 14, 18]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3005

theorem s_M8_rim_p_3007 : FcLB (evalCNF [[0, 14], [8, 9], [10, 11], [12, 13], [9, 10, 18], [13, 14, 18]]) 11 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2992 s_M8_rim_p_2998 s_M8_rim_p_3001 s_M8_rim_p_3004 s_M8_rim_p_3006

theorem s_M8_rim_p_3008 : FcLB (evalCNF [[13], [8, 9], [8, 16], [10, 11], [11, 16], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2945

theorem s_M8_rim_p_3009 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1622

theorem s_M8_rim_p_3010 : FcLB (evalCNF [[8, 9], [10, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_399

theorem s_M8_rim_p_3011 : FcLB (evalCNF [[18], [8, 9], [10, 11]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3010

theorem s_M8_rim_p_3012 : FcLB (evalCNF [[8, 9], [10, 11], [13, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_603 s_M8_rim_p_1618 s_M8_rim_p_821 s_M8_rim_p_3011 s_M8_rim_p_826

theorem s_M8_rim_p_3013 : FcLB (evalCNF [[8, 9], [10, 11], [12, 13], [13, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3012

theorem s_M8_rim_p_3014 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [12, 13], [13, 18], [9, 10, 18], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 16) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3008 s_M8_rim_p_1600 s_M8_rim_p_3009 s_M8_rim_p_3013 s_M8_rim_p_748

theorem s_M8_rim_p_3015 : FcLB (evalCNF [[0], [8, 9], [8, 16], [10, 11], [12, 13], [13, 18], [9, 10, 18], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3014

theorem s_M8_rim_p_3016 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [9, 10, 18], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2945

theorem s_M8_rim_p_3017 : FcLB (evalCNF [[0], [8, 9], [8, 16], [10, 11], [9, 10, 18], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3016

theorem s_M8_rim_p_3018 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [10, 11], [9, 10, 18], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3017

theorem s_M8_rim_p_3019 : FcLB (evalCNF [[9, 10], [10, 11], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3020 : FcLB (evalCNF [[8, 9], [9, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3021 : FcLB (evalCNF [[8], [10], [11, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2116

theorem s_M8_rim_p_3022 : FcLB (evalCNF [[9], [16], [10, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1827

theorem s_M8_rim_p_3023 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]]) 7 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 8 false = [[9], [16], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 8 true = [[9, 10], [10, 11], [11, 16]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 9 false = [[8], [10], [11, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [10], [11, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 9 true = [[8, 16], [10, 11], [11, 16]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [10, 11], [11, 16]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 10 false = [[9], [11], [8, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [8, 16]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 10 true = [[8, 9], [8, 16], [11, 16]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 16], [11, 16]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 false = [[10], [16], [8, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 11 true = [[8, 9], [8, 16], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 16], [9, 10]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 false = [[8], [11], [9, 10]] := rfl
  have hn0_16 : isNormCNF [[8], [11], [9, 10]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 16]] 16 true = [[8, 9], [9, 10], [10, 11]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3022 rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3022 rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3022 rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3022 rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3019)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3021 rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_425)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2905 rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3021 rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_425) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_425)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2905 rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2906 rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2901)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2905 rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3020) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2903)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3024 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3023

theorem s_M8_rim_p_3025 : FcLB (evalCNF [[13], [8, 9], [8, 16], [9, 10], [10, 11], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3024

theorem s_M8_rim_p_3026 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [12, 13], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3024

theorem s_M8_rim_p_3027 : FcLB (evalCNF [[8, 9], [8, 16], [9, 10], [10, 11], [12, 13], [13, 14], [11, 12, 16]]) 11 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3025 s_M8_rim_p_3026

theorem s_M8_rim_p_3028 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [9, 10], [10, 11], [12, 13], [13, 14], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3027

theorem s_M8_rim_p_3029 : FcLB (evalCNF [[13], [9, 18]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1036

theorem s_M8_rim_p_3030 : FcLB (evalCNF [[9, 18], [12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3029

theorem s_M8_rim_p_3031 : FcLB (evalCNF [[14], [9, 18], [12, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3030

theorem s_M8_rim_p_3032 : FcLB (evalCNF [[0, 14], [12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2335

theorem s_M8_rim_p_3033 : FcLB (evalCNF [[18], [0, 14], [12, 13]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3032

theorem s_M8_rim_p_3034 : FcLB (evalCNF [[0, 14], [9, 18], [12, 13], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2993 s_M8_rim_p_2987 s_M8_rim_p_3031 s_M8_rim_p_3033 s_M8_rim_p_2238

theorem s_M8_rim_p_3035 : FcLB (evalCNF [[8], [0, 14], [9, 18], [12, 13], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3034

theorem s_M8_rim_p_3036 : FcLB (evalCNF [[0, 14], [8, 9], [9, 18], [12, 13], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3034

theorem s_M8_rim_p_3037 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [9, 18], [12, 13], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3035 s_M8_rim_p_3036

theorem s_M8_rim_p_3038 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [12, 13], [9, 10, 18], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3037

theorem s_M8_rim_p_3039 : FcLB (evalCNF [[10, 11], [12, 13], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3040 : FcLB (evalCNF [[10, 11], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_858

theorem s_M8_rim_p_3041 : FcLB (evalCNF [[16], [10, 11], [12, 13]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3040

theorem s_M8_rim_p_3042 : FcLB (evalCNF [[8, 16], [10, 11], [12, 13], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_3039 s_M8_rim_p_475 s_M8_rim_p_3041 s_M8_rim_p_483 s_M8_rim_p_487

theorem s_M8_rim_p_3043 : FcLB (evalCNF [[14], [8, 16], [10, 11], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3042

theorem s_M8_rim_p_3044 : FcLB (evalCNF [[8, 16], [10, 11], [12, 13], [13, 14], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3042

theorem s_M8_rim_p_3045 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [12, 13], [13, 14], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3043 s_M8_rim_p_3044

theorem s_M8_rim_p_3046 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [12, 13], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3045

theorem s_M8_rim_p_3047 : FcLB (evalCNF [[0, 14], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2056

theorem s_M8_rim_p_3048 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3014

theorem s_M8_rim_p_3049 : FcLB (evalCNF [[10, 11], [10, 18], [12, 13], [11, 12, 16], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2054

theorem s_M8_rim_p_3050 : FcLB (evalCNF [[0, 14], [10, 11], [10, 18], [12, 13], [11, 12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3049

theorem s_M8_rim_p_3051 : FcLB (evalCNF [[8], [0, 14], [10, 11], [10, 18], [12, 13], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3050

theorem s_M8_rim_p_3052 : FcLB (evalCNF [[11], [0, 14], [8, 9], [8, 16], [9, 18], [12, 13], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3037

theorem s_M8_rim_p_3053 : FcLB (evalCNF [[0, 14], [10, 11], [11, 12], [12, 13], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2055

theorem s_M8_rim_p_3054 : FcLB (evalCNF [[8], [0, 14], [10, 11], [11, 12], [12, 13], [9, 10, 18], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3053

theorem s_M8_rim_p_3055 : FcLB (evalCNF [[0, 14], [12, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3056 : FcLB (evalCNF [[16], [0, 14], [12, 13], [13, 14]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3055

theorem s_M8_rim_p_3057 : FcLB (evalCNF [[0, 14], [12, 13], [12, 16], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3058 : FcLB (evalCNF [[0, 14], [8, 16], [12, 13], [12, 16], [13, 14]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3056 s_M8_rim_p_3057

theorem s_M8_rim_p_3059 : FcLB (evalCNF [[0, 14], [8, 16], [12, 13], [13, 14], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3058

theorem s_M8_rim_p_3060 : FcLB (evalCNF [[0, 14], [8, 16], [12, 13], [11, 12, 16], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3059

theorem s_M8_rim_p_3061 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [12, 13], [11, 12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3060

theorem s_M8_rim_p_3062 : FcLB (evalCNF [[10, 11], [14, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1896

theorem s_M8_rim_p_3063 : FcLB (evalCNF [[9], [10, 11], [14, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3062

theorem s_M8_rim_p_3064 : FcLB (evalCNF [[8, 9], [10, 11], [14, 18], [9, 10, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2980 s_M8_rim_p_1618 s_M8_rim_p_3063 s_M8_rim_p_3011 s_M8_rim_p_826

theorem s_M8_rim_p_3065 : FcLB (evalCNF [[0, 14], [8, 9], [10, 11], [14, 18], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3064

theorem s_M8_rim_p_3066 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [10, 11], [14, 18], [9, 10, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3065

theorem s_M8_rim_p_3067 : FcLB (evalCNF [[12], [0, 14], [8, 9], [8, 16], [10, 11], [14, 18], [9, 10, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3066

theorem s_M8_rim_p_3068 : FcLB (evalCNF [[0, 14], [8, 16], [12, 13], [12, 16], [13, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1 s_M8_rim_p_2

theorem s_M8_rim_p_3069 : FcLB (evalCNF [[0, 14], [8, 16], [12, 13], [12, 16], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3068

theorem s_M8_rim_p_3070 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [12, 13], [12, 16], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3069

theorem s_M8_rim_p_3071 : FcLB (evalCNF [[10], [0, 14], [8, 9], [8, 16], [12, 13], [12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3070

theorem s_M8_rim_p_3072 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [9, 10, 18], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3024

theorem s_M8_rim_p_3073 : FcLB (evalCNF [[8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3072

theorem s_M8_rim_p_3074 : FcLB (evalCNF [[14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3073

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_3075 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]]) 14 :=
  have hn : isNormCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_0 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 0 false = [[14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16]] := rfl
  have hn0_0 : isNormCNF [[14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16]] = true := rfl
  have hr1_0 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 0 true = [[8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] := rfl
  have hr0_8 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 8 false = [[9], [16], [0, 14], [10, 11], [12, 13], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [0, 14], [10, 11], [12, 13], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 8 true = [[0, 14], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[0, 14], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 9 false = [[8], [0, 14], [10, 11], [10, 18], [12, 13], [11, 12, 16], [13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 14], [10, 11], [10, 18], [12, 13], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 9 true = [[0, 14], [8, 16], [10, 11], [12, 13], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[0, 14], [8, 16], [10, 11], [12, 13], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 10 false = [[11], [0, 14], [8, 9], [8, 16], [9, 18], [12, 13], [13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[11], [0, 14], [8, 9], [8, 16], [9, 18], [12, 13], [13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 10 true = [[0, 14], [8, 9], [8, 16], [12, 13], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[0, 14], [8, 9], [8, 16], [12, 13], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 11 false = [[10], [0, 14], [8, 9], [8, 16], [12, 13], [12, 16], [13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [0, 14], [8, 9], [8, 16], [12, 13], [12, 16], [13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 11 true = [[0, 14], [8, 9], [8, 16], [12, 13], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[0, 14], [8, 9], [8, 16], [12, 13], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 12 false = [[13], [0, 14], [8, 9], [8, 16], [10, 11], [11, 16], [9, 10, 18]] := rfl
  have hn0_12 : isNormCNF [[13], [0, 14], [8, 9], [8, 16], [10, 11], [11, 16], [9, 10, 18]] = true := rfl
  have hr1_12 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 12 true = [[0, 14], [8, 9], [8, 16], [10, 11], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[0, 14], [8, 9], [8, 16], [10, 11], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 13 false = [[12], [0, 14], [8, 9], [8, 16], [10, 11], [14, 18], [9, 10, 18]] := rfl
  have hn0_13 : isNormCNF [[12], [0, 14], [8, 9], [8, 16], [10, 11], [14, 18], [9, 10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 13 true = [[0, 14], [8, 9], [8, 16], [10, 11], [9, 10, 18], [11, 12, 16]] := rfl
  have hn1_13 : isNormCNF [[0, 14], [8, 9], [8, 16], [10, 11], [9, 10, 18], [11, 12, 16]] = true := rfl
  have hr0_14 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 14 false = [[0], [8, 9], [8, 16], [10, 11], [12, 13], [13, 18], [9, 10, 18], [11, 12, 16]] := rfl
  have hn0_14 : isNormCNF [[0], [8, 9], [8, 16], [10, 11], [12, 13], [13, 18], [9, 10, 18], [11, 12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 14 true = [[8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16]] = true := rfl
  have hr0_16 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 16 false = [[8], [0, 14], [10, 11], [11, 12], [12, 13], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [0, 14], [10, 11], [11, 12], [12, 13], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 16 true = [[0, 14], [8, 9], [10, 11], [12, 13], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_16 : isNormCNF [[0, 14], [8, 9], [10, 11], [12, 13], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 18 false = [[0, 14], [8, 9], [8, 16], [9, 10], [10, 11], [12, 13], [13, 14], [11, 12, 16]] := rfl
  have hn0_18 : isNormCNF [[0, 14], [8, 9], [8, 16], [9, 10], [10, 11], [12, 13], [13, 14], [11, 12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [9, 10, 18], [11, 12, 16], [13, 14, 18]] 18 true = [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [11, 12, 16]] := rfl
  have hn1_18 : isNormCNF [[0, 14], [8, 9], [8, 16], [10, 11], [12, 13], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [0, 8, 9, 10, 11, 12, 13, 14, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km4 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_M8_rim_p_3048)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3074) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3048)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3051) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3046) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3051) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3046)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3052) (fg_km6 hn hn0_8 hr0_8 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3061 rfl (le_of_ble rfl) s_M8_rim_p_3052) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3052) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3047)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3071 rfl (le_of_ble rfl) s_M8_rim_p_3038) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3038) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3047) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3038)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km6 hn hn0_8 hr0_8 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2986 rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3047)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3067 rfl (le_of_ble rfl) s_M8_rim_p_3018) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3018) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3047) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3018)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km4 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3047)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3054) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3007) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3054) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3007)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km4 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3047)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3051) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3051) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3046) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3051) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3038) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3046) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3038)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3051) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3051) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3018) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3046) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3018)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3051) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3046)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3054) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3007) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3054) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3007)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3051) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3046)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3052) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3038) (fg_km6 hn hn1_10 hr1_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3071 rfl (le_of_ble rfl) s_M8_rim_p_3038) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3038)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3052) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km6 hn hn1_10 hr1_10 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2986 rfl (le_of_ble rfl) s_M8_rim_p_2948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3052) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3018) (fg_km6 hn hn1_10 hr1_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3067 rfl (le_of_ble rfl) s_M8_rim_p_3018) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3018)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3052) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3054) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3007) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3054) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3007)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3052) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km6 hn hn0_11 hr0_11 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2986 rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3038)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3067 rfl (le_of_ble rfl) s_M8_rim_p_3018) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3018) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3038) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3018)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km4 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3038)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3054) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3007) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3054) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3007)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km4 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3038)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km5 hn hn0_13 hr1_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2986 rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3054) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3007)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2948) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km4 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km4 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3018)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3054) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3007) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3018) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3018)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km4 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3018)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3054) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3007)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km3 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3015)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3054) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3028) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3007)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3076 : FcLB (evalCNF [[0, 14], [8, 9], [10, 11], [12, 13], [1, 8, 16], [9, 10, 18], [11, 12, 16], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3075

theorem s_M8_rim_p_3077 : FcLB (evalCNF [[0, 14], [10, 11], [12, 13], [1, 8, 16], [2, 8, 9], [9, 10, 18], [11, 12, 16], [13, 14, 18]]) 16 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3076

theorem s_M8_rim_p_3078 : FcLB (evalCNF [[0, 14], [10, 18], [13, 14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3079 : FcLB (evalCNF [[18], [0, 14]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2334

theorem s_M8_rim_p_3080 : FcLB (evalCNF [[0, 14], [10, 18]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3079

theorem s_M8_rim_p_3081 : FcLB (evalCNF [[13], [0, 14], [10, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3080

theorem s_M8_rim_p_3082 : FcLB (evalCNF [[0, 14], [10, 18], [13, 17], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2199 s_M8_rim_p_3078 s_M8_rim_p_2202 s_M8_rim_p_3081 s_M8_rim_p_1465

theorem s_M8_rim_p_3083 : FcLB (evalCNF [[8], [0, 14], [10, 18], [13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3082

theorem s_M8_rim_p_3084 : FcLB (evalCNF [[0, 14], [8, 17], [10, 18], [13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3082

theorem s_M8_rim_p_3085 : FcLB (evalCNF [[0, 14], [8, 16], [8, 17], [10, 18], [13, 17], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3083 s_M8_rim_p_3084

theorem s_M8_rim_p_3086 : FcLB (evalCNF [[0, 14], [8, 16], [8, 17], [10, 18], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3085

theorem s_M8_rim_p_3087 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [9, 18], [12, 13], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1502 s_M8_rim_p_1503

theorem s_M8_rim_p_3088 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [12, 13], [9, 10, 18], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3087

theorem s_M8_rim_p_3089 : FcLB (evalCNF [[0, 14], [8, 16], [9, 18], [12, 17], [14, 18], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2649 s_M8_rim_p_2650

theorem s_M8_rim_p_3090 : FcLB (evalCNF [[0, 14], [8, 16], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3089

theorem s_M8_rim_p_3091 : FcLB (evalCNF [[8, 16], [9, 10]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1351

theorem s_M8_rim_p_3092 : FcLB (evalCNF [[17], [8, 16], [9, 10]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3091

theorem s_M8_rim_p_3093 : FcLB (evalCNF [[8, 16], [9, 10], [13, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2731 s_M8_rim_p_500 s_M8_rim_p_2733 s_M8_rim_p_3092 s_M8_rim_p_2736

theorem s_M8_rim_p_3094 : FcLB (evalCNF [[14], [8, 16], [9, 10], [13, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3093

theorem s_M8_rim_p_3095 : FcLB (evalCNF [[8, 16], [9, 10], [13, 14], [13, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3093

theorem s_M8_rim_p_3096 : FcLB (evalCNF [[0, 14], [8, 16], [9, 10], [13, 14], [13, 17], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3094 s_M8_rim_p_3095

theorem s_M8_rim_p_3097 : FcLB (evalCNF [[0, 14], [8, 16], [9, 10], [13, 14], [8, 9, 17], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3096

theorem s_M8_rim_p_3098 : FcLB (evalCNF [[8, 16], [12, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1050

theorem s_M8_rim_p_3099 : FcLB (evalCNF [[9], [8, 16], [12, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3098

theorem s_M8_rim_p_3100 : FcLB (evalCNF [[8, 16], [9, 10], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_501 s_M8_rim_p_500 s_M8_rim_p_3099 s_M8_rim_p_3092 s_M8_rim_p_2736

theorem s_M8_rim_p_3101 : FcLB (evalCNF [[8, 16], [12, 17], [8, 9, 17], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3100

theorem s_M8_rim_p_3102 : FcLB (evalCNF [[8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3101

theorem s_M8_rim_p_3103 : FcLB (evalCNF [[8, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1552

theorem s_M8_rim_p_3104 : FcLB (evalCNF [[0], [8, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3103

theorem s_M8_rim_p_3105 : FcLB (evalCNF [[0, 14], [9, 18], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3106 : FcLB (evalCNF [[8], [0, 14], [9, 18], [14, 18]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3105

theorem s_M8_rim_p_3107 : FcLB (evalCNF [[0, 14], [8, 9], [9, 18], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3108 : FcLB (evalCNF [[0, 14], [8, 9], [8, 16], [9, 18], [14, 18]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3106 s_M8_rim_p_3107

theorem s_M8_rim_p_3109 : FcLB (evalCNF [[0, 14], [8, 16], [9, 18], [14, 18], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3108

theorem s_M8_rim_p_3110 : FcLB (evalCNF [[0, 14], [8, 16], [9, 18], [8, 9, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3109

theorem s_M8_rim_p_3111 : FcLB (evalCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3110

theorem s_M8_rim_p_3112 : FcLB (evalCNF [[8, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2710

theorem s_M8_rim_p_3113 : FcLB (evalCNF [[8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3112

theorem s_M8_rim_p_3114 : FcLB (evalCNF [[0, 14], [8, 16], [8, 17], [13, 14], [13, 17]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2159 s_M8_rim_p_2160

theorem s_M8_rim_p_3115 : FcLB (evalCNF [[0, 14], [8, 16], [8, 17], [13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3114

theorem s_M8_rim_p_3116 : FcLB (evalCNF [[0, 14], [8, 16], [13, 17], [8, 9, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3115

theorem s_M8_rim_p_3117 : FcLB (evalCNF [[0, 14], [8, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3116

theorem s_M8_rim_p_3118 : FcLB (evalCNF [[16], [0, 14], [9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1526

theorem s_M8_rim_p_3119 : FcLB (evalCNF [[0, 14], [13, 17], [9, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1514

theorem s_M8_rim_p_3120 : FcLB (evalCNF [[0, 14], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3119

theorem s_M8_rim_p_3121 : FcLB (evalCNF [[8], [0, 14], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3120

theorem s_M8_rim_p_3122 : FcLB (evalCNF [[8], [13, 17]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1080

theorem s_M8_rim_p_3123 : FcLB (evalCNF [[8, 16], [13, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3122

theorem s_M8_rim_p_3124 : FcLB (evalCNF [[9], [8, 16], [13, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3123

theorem s_M8_rim_p_3125 : FcLB (evalCNF [[8, 16], [9, 18], [13, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2618 s_M8_rim_p_2731 s_M8_rim_p_2620 s_M8_rim_p_3124 s_M8_rim_p_510

theorem s_M8_rim_p_3126 : FcLB (evalCNF [[8, 16], [9, 18], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3125

theorem s_M8_rim_p_3127 : FcLB (evalCNF [[8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3126

theorem s_M8_rim_p_3128 : FcLB (evalCNF [[14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3127

theorem s_M8_rim_p_3129 : FcLB (evalCNF [[0, 14], [8, 16], [9, 18], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2584

theorem s_M8_rim_p_3130 : FcLB (evalCNF [[0, 14], [9, 18], [12, 13, 17], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1501

theorem s_M8_rim_p_3131 : FcLB (evalCNF [[0, 14], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3130

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_3132 : FcLB (evalCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 13 :=
  have hn : isNormCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_0 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 0 false = [[14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn0_0 : isNormCNF [[14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr1_0 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 0 true = [[8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hr0_8 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 8 false = [[16], [0, 14], [9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[16], [0, 14], [9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 8 true = [[0, 14], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[0, 14], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 9 false = [[0, 14], [8, 16], [8, 17], [10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[0, 14], [8, 16], [8, 17], [10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 9 true = [[0, 14], [8, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[0, 14], [8, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 10 false = [[0, 14], [8, 16], [9, 18], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[0, 14], [8, 16], [9, 18], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 10 true = [[0, 14], [8, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[0, 14], [8, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 12 false = [[0, 14], [8, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_12 : isNormCNF [[0, 14], [8, 16], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 12 true = [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 13 false = [[0, 14], [8, 16], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18]] := rfl
  have hn0_13 : isNormCNF [[0, 14], [8, 16], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 13 true = [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18]] := rfl
  have hn1_13 : isNormCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr0_14 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 14 false = [[0], [8, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn0_14 : isNormCNF [[0], [8, 16], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 14 true = [[8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_16 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 16 false = [[8], [0, 14], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [0, 14], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 16 true = [[0, 14], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_16 : isNormCNF [[0, 14], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 17 false = [[0, 14], [8, 9], [8, 16], [12, 13], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_17 : isNormCNF [[0, 14], [8, 9], [8, 16], [12, 13], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 17 true = [[0, 14], [8, 16], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[0, 14], [8, 16], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 18 false = [[0, 14], [8, 16], [9, 10], [13, 14], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[0, 14], [8, 16], [9, 10], [13, 14], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[0, 14], [8, 16], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 18 true = [[0, 14], [8, 16], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[0, 14], [8, 16], [8, 9, 17], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [0, 8, 9, 10, 12, 13, 14, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km6 hn hn0_0 hr0_0 hr1_14 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3102 rfl (le_of_ble rfl) s_M8_rim_p_3104) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_M8_rim_p_3113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3128) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3113)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3118) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3129) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3117) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3129) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3117)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3111) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3111)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3118) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3104) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3118) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3104) (fg_km6 hn hn1_8 hr1_8 hr1_14 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3102 rfl (le_of_ble rfl) s_M8_rim_p_3104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3121) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1539) (fg_km5 hn hn0_16 hr1_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3131 rfl (le_of_ble rfl) s_M8_rim_p_3118) (fg_km2_d1 hn hr1_16 rfl (le_of_ble rfl) s_M8_rim_p_1539)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3118) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3118) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3118) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3097) (fg_km4 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3097)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086) (fg_km2_d1 hn hr0_10 rfl (le_of_ble rfl) s_M8_rim_p_3129) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3111) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3111)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3104) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3121) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3097) (fg_km3 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3086)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3111) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3111)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3129) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3129) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3129) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3117) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3117)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3121) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1539) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3121) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1539)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3129) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3129) (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_M8_rim_p_3129) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3117) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3097)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km1_d1 hn hr0_12 rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3111) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3111) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3111) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km1_d1 hn hr0_12 rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3111) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2923) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3111) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3111)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3104) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3121) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3097) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3090)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3121) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1539) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3121) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_1539)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3104) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088) (fg_km4 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3104) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3104) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3097) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3097)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3121) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3121) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3121) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1539) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1539)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3097) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3088)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3133 : FcLB (evalCNF [[0, 14], [8, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3132

theorem s_M8_rim_p_3134 : FcLB (evalCNF [[0, 14], [1, 8, 16], [9, 10, 18], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3133

theorem s_M8_rim_p_3135 : FcLB (evalCNF [[8, 16], [12, 17], [8, 9, 17], [11, 12, 16]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_494 s_M8_rim_p_2491

theorem s_M8_rim_p_3136 : FcLB (evalCNF [[8, 16], [10, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2635

theorem s_M8_rim_p_3137 : FcLB (evalCNF [[12], [8, 16], [10, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3136

theorem s_M8_rim_p_3138 : FcLB (evalCNF [[10, 11], [12, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1999

theorem s_M8_rim_p_3139 : FcLB (evalCNF [[16], [10, 11], [12, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3138

theorem s_M8_rim_p_3140 : FcLB (evalCNF [[12], [16], [10, 11]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1827

theorem s_M8_rim_p_3141 : FcLB (evalCNF [[8, 16], [10, 11], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_475 s_M8_rim_p_474 s_M8_rim_p_3137 s_M8_rim_p_3139 s_M8_rim_p_3140

theorem s_M8_rim_p_3142 : FcLB (evalCNF [[10], [8, 16], [8, 17], [12, 17], [11, 12, 16]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_469

theorem s_M8_rim_p_3143 : FcLB (evalCNF [[9, 10], [10, 11], [11, 12], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3144 : FcLB (evalCNF [[8], [9, 10], [10, 11], [11, 12], [12, 17]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3143

theorem s_M8_rim_p_3145 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3146 : FcLB (evalCNF [[17], [8, 16], [9, 10], [10, 11], [11, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3145

theorem s_M8_rim_p_3147 : FcLB (evalCNF [[8, 16], [9, 10], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1664 s_M8_rim_p_2676 s_M8_rim_p_1666 s_M8_rim_p_2679 s_M8_rim_p_1342

theorem s_M8_rim_p_3148 : FcLB (evalCNF [[10], [8, 16], [12, 16], [12, 17], [8, 9, 17]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_129

theorem s_M8_rim_p_3149 : FcLB (evalCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  have hn : isNormCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 8 false = [[16], [9, 10], [9, 17], [10, 11], [12, 17]] := rfl
  have hn0_8 : isNormCNF [[16], [9, 10], [9, 17], [10, 11], [12, 17]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 8 true = [[9, 10], [10, 11], [12, 17], [11, 12, 16]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [10, 11], [12, 17], [11, 12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 9 false = [[10], [8, 16], [8, 17], [12, 17], [11, 12, 16]] := rfl
  have hn0_9 : isNormCNF [[10], [8, 16], [8, 17], [12, 17], [11, 12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 9 true = [[8, 16], [10, 11], [12, 17], [11, 12, 16]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [10, 11], [12, 17], [11, 12, 16]] = true := rfl
  have hr0_10 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 10 false = [[9], [11], [8, 16], [12, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [8, 16], [12, 17]] = true := rfl
  have hr1_10 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 10 true = [[8, 16], [12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_10 : isNormCNF [[8, 16], [12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 11 false = [[10], [8, 16], [12, 16], [12, 17], [8, 9, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [8, 16], [12, 16], [12, 17], [8, 9, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 11 true = [[8, 16], [9, 10], [12, 17], [8, 9, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [9, 10], [12, 17], [8, 9, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 12 false = [[17], [8, 16], [9, 10], [10, 11], [11, 16]] := rfl
  have hr1_12 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 12 true = [[8, 16], [9, 10], [10, 11], [8, 9, 17]] := rfl
  have hr0_16 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 16 false = [[8], [9, 10], [10, 11], [11, 12], [12, 17]] := rfl
  have hn0_16 : isNormCNF [[8], [9, 10], [10, 11], [11, 12], [12, 17]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 16 true = [[9, 10], [10, 11], [12, 17], [8, 9, 17]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 11], [12, 17], [8, 9, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 17 false = [[12], [8, 9], [8, 16], [9, 10], [10, 11]] := rfl
  have hn0_17 : isNormCNF [[12], [8, 9], [8, 16], [9, 10], [10, 11]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [9, 10], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]] 17 true = [[8, 16], [9, 10], [10, 11], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [9, 10], [10, 11], [11, 12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3135) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_493) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_468) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_468)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3142) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3135) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3141) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3142) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3142) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3141) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3141)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3144) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3144) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3148) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3147) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3135) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3144) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3135) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3135) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3135)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3144) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3144) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3146) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_489) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_489)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_491) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_472)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3150 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [12, 17], [11, 12, 16]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2629 s_M8_rim_p_469

theorem s_M8_rim_p_3151 : FcLB (evalCNF [[8, 16], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1827

theorem s_M8_rim_p_3152 : FcLB (evalCNF [[12], [8, 16], [10, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3151

theorem s_M8_rim_p_3153 : FcLB (evalCNF [[8, 16], [10, 11], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2278 s_M8_rim_p_2491 s_M8_rim_p_3152 s_M8_rim_p_2634 s_M8_rim_p_2636

theorem s_M8_rim_p_3154 : FcLB (evalCNF [[8, 16], [10, 11], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3150 s_M8_rim_p_3153

theorem s_M8_rim_p_3155 : FcLB (evalCNF [[8, 16], [10, 11], [12, 17], [8, 9, 17], [9, 10, 18], [11, 12, 16]]) 11 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3149 s_M8_rim_p_3154

theorem s_M8_rim_p_3156 : FcLB (evalCNF [[14], [8, 16], [10, 11], [12, 17], [8, 9, 17], [9, 10, 18], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3155

theorem s_M8_rim_p_3157 : FcLB (evalCNF [[8, 16], [10, 11], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3155

theorem s_M8_rim_p_3158 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18], [11, 12, 16]]) 14 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3156 s_M8_rim_p_3157

theorem s_M8_rim_p_3159 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [12, 17], [14, 18], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3158

theorem s_M8_rim_p_3160 : FcLB (evalCNF [[0, 14], [10, 11], [12, 17], [14, 18], [1, 8, 16], [9, 10, 18], [11, 12, 16], [2, 8, 9, 17]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3159

theorem s_M8_rim_p_3161 : FcLB (evalCNF [[0, 14], [1, 8], [8, 9], [9, 18], [12, 13], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3035 s_M8_rim_p_3036

theorem s_M8_rim_p_3162 : FcLB (evalCNF [[0, 14], [1, 8], [8, 9], [12, 13], [9, 10, 18], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3161

theorem s_M8_rim_p_3163 : FcLB (evalCNF [[0, 14], [1, 8], [9, 10], [13, 14], [13, 17], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1355 s_M8_rim_p_1356

theorem s_M8_rim_p_3164 : FcLB (evalCNF [[0, 14], [1, 8], [9, 10], [13, 14], [8, 9, 17], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3163

theorem s_M8_rim_p_3165 : FcLB (evalCNF [[1, 8], [9, 10]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_503

theorem s_M8_rim_p_3166 : FcLB (evalCNF [[17], [1, 8], [9, 10]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3165

theorem s_M8_rim_p_3167 : FcLB (evalCNF [[1, 8], [9, 10], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1230 s_M8_rim_p_1047 s_M8_rim_p_3166 s_M8_rim_p_1412 s_M8_rim_p_1413

theorem s_M8_rim_p_3168 : FcLB (evalCNF [[1, 8], [9, 10], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3167

theorem s_M8_rim_p_3169 : FcLB (evalCNF [[1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3168

theorem s_M8_rim_p_3170 : FcLB (evalCNF [[0], [1, 8], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1407

theorem s_M8_rim_p_3171 : FcLB (evalCNF [[0, 14], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1570

theorem s_M8_rim_p_3172 : FcLB (evalCNF [[0, 14], [9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1387

theorem s_M8_rim_p_3173 : FcLB (evalCNF [[1], [0, 14], [9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3172

theorem s_M8_rim_p_3174 : FcLB (evalCNF [[8], [0, 14], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3131

theorem s_M8_rim_p_3175 : FcLB (evalCNF [[1, 8], [9, 18], [13, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1348 s_M8_rim_p_1048 s_M8_rim_p_1350 s_M8_rim_p_1055 s_M8_rim_p_1056

theorem s_M8_rim_p_3176 : FcLB (evalCNF [[1, 8], [13, 17], [8, 9, 17], [9, 10, 18]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3175

theorem s_M8_rim_p_3177 : FcLB (evalCNF [[1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3176

theorem s_M8_rim_p_3178 : FcLB (evalCNF [[14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3177

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_3179 : FcLB (evalCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 13 :=
  have hn : isNormCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_0 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 0 false = [[14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn0_0 : isNormCNF [[14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr1_0 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 0 true = [[1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hr0_1 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 1 false = [[8], [0, 14], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_1 : isNormCNF [[8], [0, 14], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_1 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 1 true = [[0, 14], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_1 : isNormCNF [[0, 14], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 8 false = [[1], [0, 14], [9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[1], [0, 14], [9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 8 true = [[0, 14], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[0, 14], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 9 false = [[0, 14], [1, 8], [8, 17], [10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[0, 14], [1, 8], [8, 17], [10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 9 true = [[0, 14], [1, 8], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[0, 14], [1, 8], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 10 false = [[0, 14], [1, 8], [9, 18], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[0, 14], [1, 8], [9, 18], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 10 true = [[0, 14], [1, 8], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[0, 14], [1, 8], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 12 false = [[0, 14], [1, 8], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_12 : isNormCNF [[0, 14], [1, 8], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 12 true = [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 13 false = [[0, 14], [1, 8], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18]] := rfl
  have hn0_13 : isNormCNF [[0, 14], [1, 8], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 13 true = [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18]] := rfl
  have hn1_13 : isNormCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr0_14 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 14 false = [[0], [1, 8], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn0_14 : isNormCNF [[0], [1, 8], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 14 true = [[1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 17 false = [[0, 14], [1, 8], [8, 9], [12, 13], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_17 : isNormCNF [[0, 14], [1, 8], [8, 9], [12, 13], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 17 true = [[0, 14], [1, 8], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[0, 14], [1, 8], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 18 false = [[0, 14], [1, 8], [9, 10], [13, 14], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[0, 14], [1, 8], [9, 10], [13, 14], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 18 true = [[0, 14], [1, 8], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[0, 14], [1, 8], [8, 9, 17], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [0, 1, 8, 9, 10, 12, 13, 14, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km6 hn hn0_0 hr0_0 hr1_14 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3169 rfl (le_of_ble rfl) s_M8_rim_p_3170) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_M8_rim_p_1405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3178) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1405)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3174) (fg_km6 hn hn0_1 hr0_1 hr1_8 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3120 rfl (le_of_ble rfl) s_M8_rim_p_3173) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3171) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_M8_rim_p_3171)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3174) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3171)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1546) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3174) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3174) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3171) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3174) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3174) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3171) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3174) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3174) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3171) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3171)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3174) (fg_km2_d2 hn hn1_1 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3171)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164) (fg_km1_d2 hn hn1_18 hr0_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3174) (fg_km2_d2 hn hn1_1 hr1_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164) (fg_km1_d2 hn hn1_18 hr1_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3171)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3173) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1546) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1546)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1563) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1531) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1563) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3173) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3173) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1491) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1491)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3170) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3173) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3170) (fg_km6 hn hn1_8 hr1_8 hr1_14 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3169 rfl (le_of_ble rfl) s_M8_rim_p_3170)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3173) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3173) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164) (fg_km4 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1546) (fg_km2_d1 hn hr0_10 rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1563) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1491) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3170) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1518) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1546) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1546) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1546) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1546) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_M8_rim_p_1571) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1546) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1563) (fg_km1_d1 hn hr0_12 rfl (le_of_ble rfl) s_M8_rim_p_1563) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1531) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1491)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1563) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1563) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1531) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1531)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162) (fg_km1_d1 hn hr0_12 rfl (le_of_ble rfl) s_M8_rim_p_1563) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1563) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1531)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3170) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1491) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3170) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1491)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1491) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1491) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164) (fg_km4 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3170) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162) (fg_km4 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3170) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3162) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164) (fg_km4 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3164)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3180 : FcLB (evalCNF [[11, 12], [13, 14], [8, 9, 17], [12, 13, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1239

theorem s_M8_rim_p_3181 : FcLB (evalCNF [[1, 8], [11, 12], [13, 14], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3180

theorem s_M8_rim_p_3182 : FcLB (evalCNF [[1, 8], [11, 12], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3181

theorem s_M8_rim_p_3183 : FcLB (evalCNF [[0, 14], [1, 8], [11, 12], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3182

theorem s_M8_rim_p_3184 : FcLB (evalCNF [[0, 14], [1, 8], [9, 18], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1045

theorem s_M8_rim_p_3185 : FcLB (evalCNF [[11], [0, 14], [1, 8], [9, 18], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3184

theorem s_M8_rim_p_3186 : FcLB (evalCNF [[11], [0, 14], [1, 8], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1563

theorem s_M8_rim_p_3187 : FcLB (evalCNF [[10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1579

theorem s_M8_rim_p_3188 : FcLB (evalCNF [[1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3187

theorem s_M8_rim_p_3189 : FcLB (evalCNF [[14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3188

theorem s_M8_rim_p_3190 : FcLB (evalCNF [[10, 11], [11, 12], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1637

theorem s_M8_rim_p_3191 : FcLB (evalCNF [[0, 14], [10, 11], [11, 12], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3190

theorem s_M8_rim_p_3192 : FcLB (evalCNF [[8], [0, 14], [10, 11], [11, 12], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3191

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_3193 : FcLB (evalCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]]) 15 :=
  have hn : isNormCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_0 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 0 false = [[14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn0_0 : isNormCNF [[14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr1_0 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 0 true = [[1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_0 : isNormCNF [[1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_1 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 1 false = [[8], [0, 14], [10, 11], [11, 12], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_1 : isNormCNF [[8], [0, 14], [10, 11], [11, 12], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_1 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 1 true = [[0, 14], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hr0_8 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 8 false = [[1], [0, 14], [9, 17], [10, 11], [11, 12], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[1], [0, 14], [9, 17], [10, 11], [11, 12], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 8 true = [[0, 14], [10, 11], [11, 12], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[0, 14], [10, 11], [11, 12], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 9 false = [[0, 14], [1, 8], [8, 17], [10, 11], [10, 18], [11, 12], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_9 : isNormCNF [[0, 14], [1, 8], [8, 17], [10, 11], [10, 18], [11, 12], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 9 true = [[0, 14], [1, 8], [10, 11], [11, 12], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_9 : isNormCNF [[0, 14], [1, 8], [10, 11], [11, 12], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 10 false = [[11], [0, 14], [1, 8], [9, 18], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[11], [0, 14], [1, 8], [9, 18], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 10 true = [[0, 14], [1, 8], [11, 12], [8, 9, 17], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[0, 14], [1, 8], [11, 12], [8, 9, 17], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 11 false = [[10], [12], [0, 14], [1, 8], [8, 9, 17], [13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [0, 14], [1, 8], [8, 9, 17], [13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 11 true = [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[0, 14], [1, 8], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 12 false = [[11], [0, 14], [1, 8], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_12 : isNormCNF [[11], [0, 14], [1, 8], [13, 17], [8, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 12 true = [[0, 14], [1, 8], [10, 11], [8, 9, 17], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[0, 14], [1, 8], [10, 11], [8, 9, 17], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 13 false = [[0, 14], [1, 8], [10, 11], [11, 12], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18]] := rfl
  have hn0_13 : isNormCNF [[0, 14], [1, 8], [10, 11], [11, 12], [12, 17], [14, 18], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 13 true = [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18]] := rfl
  have hn1_13 : isNormCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18]] = true := rfl
  have hr0_14 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 14 false = [[0], [1, 8], [10, 11], [11, 12], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn0_14 : isNormCNF [[0], [1, 8], [10, 11], [11, 12], [13, 18], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 14 true = [[1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17]] = true := rfl
  have hr0_17 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 17 false = [[0, 14], [1, 8], [8, 9], [10, 11], [11, 12], [12, 13], [9, 10, 18], [13, 14, 18]] := rfl
  have hn0_17 : isNormCNF [[0, 14], [1, 8], [8, 9], [10, 11], [11, 12], [12, 13], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 17 true = [[0, 14], [1, 8], [10, 11], [11, 12], [9, 10, 18], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[0, 14], [1, 8], [10, 11], [11, 12], [9, 10, 18], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 18 false = [[0, 14], [1, 8], [9, 10], [10, 11], [11, 12], [13, 14], [8, 9, 17], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[0, 14], [1, 8], [9, 10], [10, 11], [11, 12], [13, 14], [8, 9, 17], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [9, 10, 18], [12, 13, 17], [13, 14, 18]] 18 true = [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[0, 14], [1, 8], [10, 11], [11, 12], [8, 9, 17], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [0, 1, 8, 9, 10, 11, 12, 13, 14, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km4 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1606) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_M8_rim_p_1643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3189) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1643)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_M8_rim_p_1640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn1_18 hr0_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3192) (fg_km1_d2 hn hn0_18 hr1_1 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640) (fg_km1_d2 hn hn1_18 hr1_1 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1640)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3185) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km4 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3186) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1606) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1604) (fg_km3 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610) (fg_km3 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1582)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3185) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3185) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km4 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3186) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1606) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1604) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1617) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3185) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km4 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3185) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3185) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3186) (fg_km5 hn hn1_12 hr1_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3183 rfl (le_of_ble rfl) s_M8_rim_p_3185)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3185) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3185) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3185) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1606) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3185) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3185) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1604) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1604)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3185) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3186) (fg_km3 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km3 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1606) (fg_km3 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1604) (fg_km3 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610) (fg_km3 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3179)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3186) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1606) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3186) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1606) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1606)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1604) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3186) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1604) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1604)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3186) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610) (fg_km4 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1606) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1604) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1591)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1606) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1606) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1604) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_1606)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1606) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1604) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610) (fg_km4 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1610)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3194 : FcLB (evalCNF [[0, 14], [1, 8], [10, 11], [11, 12], [9, 10, 18], [12, 13, 17], [13, 14, 18], [2, 8, 9, 17]]) 16 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3193

theorem s_M8_rim_p_3195 : FcLB (evalCNF [[8, 16], [8, 17], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_466

theorem s_M8_rim_p_3196 : FcLB (evalCNF [[0, 14], [8, 16], [8, 17], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3195

theorem s_M8_rim_p_3197 : FcLB (evalCNF [[0, 14], [10, 18], [12, 13], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1457 s_M8_rim_p_3078 s_M8_rim_p_1461 s_M8_rim_p_3081 s_M8_rim_p_1465

theorem s_M8_rim_p_3198 : FcLB (evalCNF [[16], [0, 14], [10, 18], [12, 13], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3197

theorem s_M8_rim_p_3199 : FcLB (evalCNF [[0, 14], [8, 16], [10, 18], [12, 13], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3198

theorem s_M8_rim_p_3200 : FcLB (evalCNF [[0, 14], [8, 16], [10, 18], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3199

theorem s_M8_rim_p_3201 : FcLB (evalCNF [[0, 14], [8, 16], [12, 13], [11, 12, 16], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3069

theorem s_M8_rim_p_3202 : FcLB (evalCNF [[0, 14], [8, 16], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3201

theorem s_M8_rim_p_3203 : FcLB (evalCNF [[0], [8, 16], [10, 11], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3042

theorem s_M8_rim_p_3204 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [12, 13], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3203

theorem s_M8_rim_p_3205 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3204

theorem s_M8_rim_p_3206 : FcLB (evalCNF [[18], [8, 16], [10, 11], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3153

theorem s_M8_rim_p_3207 : FcLB (evalCNF [[8, 16], [10, 11], [10, 18], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3153

theorem s_M8_rim_p_3208 : FcLB (evalCNF [[8, 16], [10, 11], [10, 18], [12, 17], [14, 18], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3206 s_M8_rim_p_3207

theorem s_M8_rim_p_3209 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [10, 18], [12, 17], [14, 18], [11, 12, 16]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3208

theorem s_M8_rim_p_3210 : FcLB (evalCNF [[8, 16], [10, 11], [10, 18], [13, 18], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1939

theorem s_M8_rim_p_3211 : FcLB (evalCNF [[0], [8, 16], [10, 11], [10, 18], [13, 18], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3210

theorem s_M8_rim_p_3212 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 16], [13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2342

theorem s_M8_rim_p_3213 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2275

theorem s_M8_rim_p_3214 : FcLB (evalCNF [[8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3213

theorem s_M8_rim_p_3215 : FcLB (evalCNF [[14], [10, 11], [10, 18], [11, 12]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_536

theorem s_M8_rim_p_3216 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_3217 : FcLB (evalCNF [[0, 14], [10, 11], [10, 18], [11, 12], [14, 18]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3215 s_M8_rim_p_3216

theorem s_M8_rim_p_3218 : FcLB (evalCNF [[0, 14], [10, 11], [10, 18], [11, 12], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3217

theorem s_M8_rim_p_3219 : FcLB (evalCNF [[0, 14], [10, 11], [10, 18], [11, 12, 16], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3218

theorem s_M8_rim_p_3220 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3219

theorem s_M8_rim_p_3221 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3049

theorem s_M8_rim_p_3222 : FcLB (evalCNF [[0, 14], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3221

theorem s_M8_rim_p_3223 : FcLB (evalCNF [[0, 14], [8, 16], [12, 16], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3069

theorem s_M8_rim_p_3224 : FcLB (evalCNF [[10], [0, 14], [8, 16], [12, 16], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3223

theorem s_M8_rim_p_3225 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [12, 13], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_860

theorem s_M8_rim_p_3226 : FcLB (evalCNF [[10, 11], [10, 18], [11, 12], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3225

theorem s_M8_rim_p_3227 : FcLB (evalCNF [[0, 14], [10, 11], [10, 18], [11, 12], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3226

theorem s_M8_rim_p_3228 : FcLB (evalCNF [[8], [0, 14], [10, 11], [10, 18], [11, 12], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3227

theorem s_M8_rim_p_3229 : FcLB (evalCNF [[0, 14], [8, 16], [13, 14], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3059

theorem s_M8_rim_p_3230 : FcLB (evalCNF [[10], [0, 14], [8, 16], [13, 14], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3229

theorem s_M8_rim_p_3231 : FcLB (evalCNF [[0, 14], [10, 11], [10, 18], [12, 13, 17], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2920

theorem s_M8_rim_p_3232 : FcLB (evalCNF [[16], [0, 14], [10, 11], [10, 18], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3231

theorem s_M8_rim_p_3233 : FcLB (evalCNF [[8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3207

theorem s_M8_rim_p_3234 : FcLB (evalCNF [[14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3233

theorem s_M8_rim_p_3235 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [10, 18], [12, 13], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3050

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_3236 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  have hn : isNormCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_0 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 0 false = [[14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_0 : isNormCNF [[14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_0 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 0 true = [[8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_0 : isNormCNF [[8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_8 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 8 false = [[16], [0, 14], [10, 11], [10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[16], [0, 14], [10, 11], [10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 8 true = [[0, 14], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[0, 14], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 10 false = [[11], [18], [0, 14], [8, 16], [12, 13, 17]] := rfl
  have hn0_10 : isNormCNF [[11], [18], [0, 14], [8, 16], [12, 13, 17]] = true := rfl
  have hr1_10 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 10 true = [[0, 14], [8, 16], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[0, 14], [8, 16], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 11 false = [[10], [0, 14], [8, 16], [12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[10], [0, 14], [8, 16], [12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 11 true = [[0, 14], [8, 16], [10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[0, 14], [8, 16], [10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 12 false = [[0, 14], [8, 16], [10, 11], [10, 18], [11, 16], [13, 17], [13, 14, 18]] := rfl
  have hn0_12 : isNormCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 16], [13, 17], [13, 14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 12 true = [[0, 14], [8, 16], [10, 11], [10, 18], [13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[0, 14], [8, 16], [10, 11], [10, 18], [13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 13 false = [[0, 14], [8, 16], [10, 11], [10, 18], [12, 17], [14, 18], [11, 12, 16]] := rfl
  have hn0_13 : isNormCNF [[0, 14], [8, 16], [10, 11], [10, 18], [12, 17], [14, 18], [11, 12, 16]] = true := rfl
  have hr1_13 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 13 true = [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16]] := rfl
  have hn1_13 : isNormCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16]] = true := rfl
  have hr0_14 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 14 false = [[0], [8, 16], [10, 11], [10, 18], [13, 18], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_14 : isNormCNF [[0], [8, 16], [10, 11], [10, 18], [13, 18], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 14 true = [[8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_16 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 16 false = [[8], [0, 14], [10, 11], [10, 18], [11, 12], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [0, 14], [10, 11], [10, 18], [11, 12], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 16 true = [[0, 14], [10, 11], [10, 18], [12, 13, 17], [13, 14, 18]] := rfl
  have hn1_16 : isNormCNF [[0, 14], [10, 11], [10, 18], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 17 false = [[0, 14], [8, 16], [10, 11], [10, 18], [12, 13], [11, 12, 16], [13, 14, 18]] := rfl
  have hn0_17 : isNormCNF [[0, 14], [8, 16], [10, 11], [10, 18], [12, 13], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 17 true = [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 18 false = [[10], [0, 14], [8, 16], [13, 14], [11, 12, 16], [12, 13, 17]] := rfl
  have hr1_18 : restrictCNF [[0, 14], [8, 16], [10, 11], [10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]] 18 true = [[0, 14], [8, 16], [10, 11], [11, 12, 16], [12, 13, 17]] := rfl
  cnf_first_gate (vs := [0, 8, 10, 11, 12, 13, 14, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3234) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3234) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3214) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_3214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3234) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3214) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3234) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3234) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3214) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3234) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3234) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3214) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3234) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3234) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3214) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km4 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_M8_rim_p_3214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3234) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3234) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3214) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3234) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3234) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3214) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn0_0 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205) (fg_km2_d2 hn hn1_0 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn1_0 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3232) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3222) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3232) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3232) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3222) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3212) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3232) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3212) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3209) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3232) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3209) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3232) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3232) (fg_km4 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3228) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3222) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_M8_rim_p_3222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3235) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3220) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3235) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3220)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3224) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3200) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3212) (fg_km4 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3212) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3209) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3209) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km4 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3228) (fg_km4 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3228) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3235) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3220) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3202)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3212) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3224) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3212) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_3200)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3209) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3224) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3209) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3200)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3224) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3200)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3228) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3224) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3228) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3200)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3235) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3220) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3235) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3220)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3209) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3212) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3209) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_3209)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3212) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3212) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3212) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3228) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3212)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3235) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3220) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rim_p_3235) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3212)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3209) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3209) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3209) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3228) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3209)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3235) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3220) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rim_p_3235) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3209)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3228) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3211) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3235) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3220)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3235) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3220) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3235) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_3220)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3230) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_3205)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_3237 : FcLB (evalCNF [[0, 14], [8, 16], [10, 11], [10, 18], [2, 8, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_3196 s_M8_rim_p_3236

theorem s_M8_rim_p_3238 : FcLB (evalCNF [[0, 14], [10, 11], [10, 18], [1, 8, 16], [2, 8, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3237

theorem s_M8_rim_p_3239 : FcLB (evalCNF [[9, 17], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_897

theorem s_M8_rim_p_3240 : FcLB (evalCNF [[0, 14], [9, 17], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3239

theorem s_M8_rim_p_3241 : FcLB (evalCNF [[0, 14], [1, 16], [9, 17], [10, 11], [9, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3240

theorem s_M8_rim_p_3242 : FcLB (evalCNF [[1, 16], [10, 11], [10, 18], [12, 13], [11, 12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2275

theorem s_M8_rim_p_3243 : FcLB (evalCNF [[0, 14], [1, 16], [10, 11], [10, 18], [12, 13], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3242

theorem s_M8_rim_p_3244 : FcLB (evalCNF [[1, 16], [12, 13]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2256

theorem s_M8_rim_p_3245 : FcLB (evalCNF [[11], [1, 16], [12, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3244

theorem s_M8_rim_p_3246 : FcLB (evalCNF [[1, 16], [10, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2279

theorem s_M8_rim_p_3247 : FcLB (evalCNF [[12], [1, 16], [10, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3246

theorem s_M8_rim_p_3248 : FcLB (evalCNF [[12], [1, 16]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1834

theorem s_M8_rim_p_3249 : FcLB (evalCNF [[11], [12], [1, 16]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_3248

end FcKernel.Certs
