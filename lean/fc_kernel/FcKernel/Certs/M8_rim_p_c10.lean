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

namespace FcKernel.Certs

theorem s_M8_rim_p_2500 : FcLB (evalCNF [[3, 10], [8, 16], [12, 13], [11, 12, 16]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2499

theorem s_M8_rim_p_2501 : FcLB (evalCNF [[15], [3, 10], [8, 16], [12, 13], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2500

theorem s_M8_rim_p_2502 : FcLB (evalCNF [[0, 15], [3, 10], [8, 16], [12, 13], [10, 11, 15], [11, 12, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2405 s_M8_rim_p_2498 s_M8_rim_p_2410 s_M8_rim_p_2501 s_M8_rim_p_2416

theorem s_M8_rim_p_2503 : FcLB (evalCNF [[0, 15], [3, 10], [8, 16], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2502

theorem s_M8_rim_p_2504 : FcLB (evalCNF [[3, 10], [8, 16], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2503

theorem s_M8_rim_p_2505 : FcLB (evalCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 14 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2504

theorem s_M8_rim_p_2506 : FcLB (evalCNF [[11, 12], [12, 13], [0, 14, 15], [3, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1788

theorem s_M8_rim_p_2507 : FcLB (evalCNF [[11, 12], [0, 14, 15], [3, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2506

theorem s_M8_rim_p_2508 : FcLB (evalCNF [[0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2507

theorem s_M8_rim_p_2509 : FcLB (evalCNF [[10, 18], [11, 16], [14, 15], [7, 14, 18], [10, 11, 15]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2151 s_M8_rim_p_2155

theorem s_M8_rim_p_2510 : FcLB (evalCNF [[10, 18], [11, 16], [0, 14, 15], [7, 14, 18], [10, 11, 15]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2509

theorem s_M8_rim_p_2511 : FcLB (evalCNF [[11, 16], [0, 14, 15], [3, 10, 18], [7, 14, 18], [10, 11, 15]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2510

theorem s_M8_rim_p_2512 : FcLB (evalCNF [[0, 14, 15], [3, 10, 18], [7, 14, 18], [10, 11, 15], [11, 12, 16]]) 12 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2511

theorem s_M8_rim_p_2513 : FcLB (evalCNF [[8, 16], [0, 14, 15], [3, 10, 18], [7, 14, 18], [10, 11, 15], [11, 12, 16]]) 13 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2512

theorem s_M8_rim_p_2514 : FcLB (evalCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2513

theorem s_M8_rim_p_2515 : FcLB (evalCNF [[11], [14], [12, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1170

theorem s_M8_rim_p_2516 : FcLB (evalCNF [[12], [15], [13, 14]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_356

theorem s_M8_rim_p_2517 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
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
  have hr0_14 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 14 false = [[13], [15], [11, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [15], [11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 14 true = [[11, 12], [11, 15], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [11, 15], [12, 13]] = true := rfl
  have hr0_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 false = [[11], [14], [12, 13]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]] 15 true = [[11, 12], [12, 13], [13, 14]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [12, 13], [13, 14]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1187 rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1184 rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2516 rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_20)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2515 rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1184 rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1187 rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2515 rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1184 rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1184 rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2515 rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1014) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2518 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [13, 14], [0, 14, 15]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2517

theorem s_M8_rim_p_2519 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [0, 14, 15], [7, 13, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2518

theorem s_M8_rim_p_2520 : FcLB (evalCNF [[11, 15], [12, 13], [0, 14, 15], [7, 13, 14], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2519

theorem s_M8_rim_p_2521 : FcLB (evalCNF [[11, 15], [0, 14, 15], [7, 13, 14], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2520

theorem s_M8_rim_p_2522 : FcLB (evalCNF [[0, 14, 15], [7, 13, 14], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2521

theorem s_M8_rim_p_2523 : FcLB (evalCNF [[8, 16], [0, 14, 15], [7, 13, 14], [10, 11, 15], [11, 12, 16], [12, 13, 17]]) 13 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2522

theorem s_M8_rim_p_2524 : FcLB (evalCNF [[8, 16], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2523

theorem s_M8_rim_p_2525 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [13, 18], [3, 10, 18]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1598

theorem s_M8_rim_p_2526 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13], [3, 10, 18], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2525

theorem s_M8_rim_p_2527 : FcLB (evalCNF [[10, 11], [12, 13], [3, 10, 18], [11, 12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2526

theorem s_M8_rim_p_2528 : FcLB (evalCNF [[10, 11], [3, 10, 18], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2527

theorem s_M8_rim_p_2529 : FcLB (evalCNF [[3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2528

theorem s_M8_rim_p_2530 : FcLB (evalCNF [[8, 16], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2529

theorem s_M8_rim_p_2531 : FcLB (evalCNF [[8, 16], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2530

theorem s_M8_rim_p_2532 : FcLB (evalCNF [[10, 15], [14, 15], [3, 10, 18], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_241 s_M8_rim_p_243

theorem s_M8_rim_p_2533 : FcLB (evalCNF [[12], [10, 15], [14, 15], [3, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2532

theorem s_M8_rim_p_2534 : FcLB (evalCNF [[10, 15], [14, 15], [3, 10, 18]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2140

theorem s_M8_rim_p_2535 : FcLB (evalCNF [[10, 15], [14, 15], [3, 10, 18], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2351 s_M8_rim_p_2534

theorem s_M8_rim_p_2536 : FcLB (evalCNF [[10, 15], [12, 13], [14, 15], [3, 10, 18], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2535

theorem s_M8_rim_p_2537 : FcLB (evalCNF [[10, 15], [12, 13], [12, 16], [14, 15], [3, 10, 18], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2533 s_M8_rim_p_2536

theorem s_M8_rim_p_2538 : FcLB (evalCNF [[10, 15], [12, 13], [12, 16], [14, 15], [3, 10, 18], [7, 13, 14, 18]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2537

theorem s_M8_rim_p_2539 : FcLB (evalCNF [[10, 15], [12, 13], [12, 16], [0, 14, 15], [3, 10, 18], [7, 13, 14, 18]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2538

theorem s_M8_rim_p_2540 : FcLB (evalCNF [[10, 15], [12, 16], [0, 14, 15], [3, 10, 18], [12, 13, 17], [7, 13, 14, 18]]) 13 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2539

theorem s_M8_rim_p_2541 : FcLB (evalCNF [[8, 16], [10, 15], [12, 16], [0, 14, 15], [3, 10, 18], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2540

theorem s_M8_rim_p_2542 : FcLB (evalCNF [[14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2138

theorem s_M8_rim_p_2543 : FcLB (evalCNF [[0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2542

theorem s_M8_rim_p_2544 : FcLB (evalCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 15 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2543

theorem s_M8_rim_p_2545 : FcLB (evalCNF [[10, 18], [14, 15], [10, 11, 15], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_241 s_M8_rim_p_1168

theorem s_M8_rim_p_2546 : FcLB (evalCNF [[12, 13], [14, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1018

theorem s_M8_rim_p_2547 : FcLB (evalCNF [[18], [12, 13], [14, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2546

theorem s_M8_rim_p_2548 : FcLB (evalCNF [[10, 18], [12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2385

theorem s_M8_rim_p_2549 : FcLB (evalCNF [[14], [10, 18], [12, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2548

theorem s_M8_rim_p_2550 : FcLB (evalCNF [[14], [18], [12, 13]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1170

theorem s_M8_rim_p_2551 : FcLB (evalCNF [[10, 18], [12, 13], [14, 15], [13, 14, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2232 s_M8_rim_p_2231 s_M8_rim_p_2547 s_M8_rim_p_2549 s_M8_rim_p_2550

theorem s_M8_rim_p_2552 : FcLB (evalCNF [[10, 18], [11, 12], [12, 13], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2553 : FcLB (evalCNF [[15], [10, 18], [11, 12], [12, 13], [13, 18]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2552

theorem s_M8_rim_p_2554 : FcLB (evalCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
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
  have hn0_15 : isNormCNF [[14], [10, 11], [10, 18], [11, 12], [12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 15 true = [[10, 18], [11, 12], [12, 13], [13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[10, 18], [11, 12], [12, 13], [13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 18 false = [[10], [11, 12], [12, 13], [13, 14], [14, 15]] := rfl
  have hr1_18 : restrictCNF [[10, 18], [11, 12], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]] 18 true = [[11, 12], [12, 13], [14, 15], [10, 11, 15]] := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14, 15, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2545) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2545)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1456) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1156)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1179) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2545) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2551) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2545)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1179) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1179) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2551) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2551)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2553) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2553) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1162) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1803) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2545) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2545)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2553) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2545) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2545)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2545) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2545)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2553) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2553) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1139)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1166) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1158) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_1143)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2555 : FcLB (evalCNF [[10, 15], [10, 18], [12, 13], [14, 15], [13, 14, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2141 s_M8_rim_p_1178

theorem s_M8_rim_p_2556 : FcLB (evalCNF [[10, 18], [12, 13], [14, 15], [10, 11, 15], [13, 14, 18]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2555 s_M8_rim_p_1177

theorem s_M8_rim_p_2557 : FcLB (evalCNF [[10, 18], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16], [13, 14, 18]]) 11 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2554 s_M8_rim_p_2556

theorem s_M8_rim_p_2558 : FcLB (evalCNF [[10, 18], [12, 13], [14, 15], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2557

theorem s_M8_rim_p_2559 : FcLB (evalCNF [[12, 13], [14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2558

theorem s_M8_rim_p_2560 : FcLB (evalCNF [[12, 13], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2559

theorem s_M8_rim_p_2561 : FcLB (evalCNF [[8, 16], [12, 13], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2560

theorem s_M8_rim_p_2562 : FcLB (evalCNF [[11, 12], [14, 15], [3, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 13 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2291

theorem s_M8_rim_p_2563 : FcLB (evalCNF [[14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2562

theorem s_M8_rim_p_2564 : FcLB (evalCNF [[8, 16], [14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2563

theorem s_M8_rim_p_2565 : FcLB (evalCNF [[10, 18], [11, 12], [0, 14, 15], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 13 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1788

theorem s_M8_rim_p_2566 : FcLB (evalCNF [[10, 18], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2565

theorem s_M8_rim_p_2567 : FcLB (evalCNF [[8, 16], [10, 18], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 15 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2566

theorem s_M8_rim_p_2568 : FcLB (evalCNF [[10, 18], [13, 17], [14, 15], [10, 11, 15], [7, 13, 14, 18]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2393

theorem s_M8_rim_p_2569 : FcLB (evalCNF [[10, 18], [13, 17], [0, 14, 15], [10, 11, 15], [7, 13, 14, 18]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2568

theorem s_M8_rim_p_2570 : FcLB (evalCNF [[13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [7, 13, 14, 18]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2569

theorem s_M8_rim_p_2571 : FcLB (evalCNF [[0, 14, 15], [3, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 13 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2570

theorem s_M8_rim_p_2572 : FcLB (evalCNF [[16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]]) 14 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2571

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_2573 : FcLB (evalCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 17 :=
  have hn : isNormCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_0 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 0 false = [[8, 16], [14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_0 : isNormCNF [[8, 16], [14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_0 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 0 true = [[8, 16], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_0 : isNormCNF [[8, 16], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_3 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 3 false = [[8, 16], [10, 18], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hr1_3 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 3 true = [[8, 16], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_3 : isNormCNF [[8, 16], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_7 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 7 false = [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] := rfl
  have hn0_7 : isNormCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]] = true := rfl
  have hr1_7 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 7 true = [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_7 : isNormCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 8 false = [[16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_8 : isNormCNF [[16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 8 true = [[0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_8 : isNormCNF [[0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 10 false = [[3, 18], [8, 16], [11, 15], [0, 14, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_10 : isNormCNF [[3, 18], [8, 16], [11, 15], [0, 14, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_10 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 10 true = [[8, 16], [0, 14, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_10 : isNormCNF [[8, 16], [0, 14, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 11 false = [[8, 16], [10, 15], [12, 16], [0, 14, 15], [3, 10, 18], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_11 : isNormCNF [[8, 16], [10, 15], [12, 16], [0, 14, 15], [3, 10, 18], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 11 true = [[8, 16], [0, 14, 15], [3, 10, 18], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [0, 14, 15], [3, 10, 18], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 12 false = [[8, 16], [11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [7, 13, 14, 18]] := rfl
  have hn0_12 : isNormCNF [[8, 16], [11, 16], [13, 17], [0, 14, 15], [3, 10, 18], [10, 11, 15], [7, 13, 14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 12 true = [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [7, 13, 14, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [7, 13, 14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 13 false = [[8, 16], [12, 17], [0, 14, 15], [3, 10, 18], [7, 14, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn0_13 : isNormCNF [[8, 16], [12, 17], [0, 14, 15], [3, 10, 18], [7, 14, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 13 true = [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16]] = true := rfl
  have hr0_14 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 14 false = [[0, 15], [8, 16], [3, 10, 18], [7, 13, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_14 : isNormCNF [[0, 15], [8, 16], [3, 10, 18], [7, 13, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_14 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 14 true = [[8, 16], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 16], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 15 false = [[0, 14], [8, 16], [10, 11], [3, 10, 18], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_15 : isNormCNF [[0, 14], [8, 16], [10, 11], [3, 10, 18], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_15 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 15 true = [[8, 16], [3, 10, 18], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [3, 10, 18], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 16 false = [[8], [11, 12], [0, 14, 15], [3, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [11, 12], [0, 14, 15], [3, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 16 true = [[0, 14, 15], [3, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] := rfl
  have hn1_16 : isNormCNF [[0, 14, 15], [3, 10, 18], [10, 11, 15], [12, 13, 17], [7, 13, 14, 18]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 17 false = [[8, 16], [12, 13], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]] := rfl
  have hn0_17 : isNormCNF [[8, 16], [12, 13], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 17 true = [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [7, 13, 14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 18 false = [[3, 10], [8, 16], [0, 14, 15], [7, 13, 14], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn0_18 : isNormCNF [[3, 10], [8, 16], [0, 14, 15], [7, 13, 14], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 16], [0, 14, 15], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]] 18 true = [[8, 16], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 16], [0, 14, 15], [10, 11, 15], [11, 12, 16], [12, 13, 17]] = true := rfl
  cnf_first_gate (vs := [0, 3, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_2531) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_2531)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2531) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2531) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2531)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2531) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2531)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km4 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km2_d2 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km4 hn hn1_0 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2531) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2531)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km2_d2 hn hn0_0 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514) (fg_km2_d2 hn hn1_0 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km2_d2 hn hn1_0 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2564) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2531) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2531)) forall_mem_nil)))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn1_14 hr0_3 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524) (fg_km1_d2 hn hn1_14 hr1_3 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_3 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn1_15 hr0_3 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_15 hr1_3 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524) (fg_km1_d2 hn hn1_15 hr1_3 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_3 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn1_16 hr0_3 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_16 hr1_3 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524) (fg_km1_d2 hn hn1_16 hr1_3 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_3 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn1_17 hr0_3 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_17 hr1_3 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524) (fg_km1_d2 hn hn1_17 hr1_3 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_3 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_M8_rim_p_2567) (fg_km1_d2 hn hn0_18 hr1_3 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2524) (fg_km4 hn hn1_3 hr1_3 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2456)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2544) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2544) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2505) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2544) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2544) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2505) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2505)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2544) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2544) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_2544) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2505) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2497)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_2544) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km1_d2 hn hn1_15 hr0_7 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2544) (fg_km2_d2 hn hn1_7 hr1_7 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km1_d2 hn hn1_15 hr1_7 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_7 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2544) (fg_km1_d2 hn hn1_16 hr0_7 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2544) (fg_km1_d2 hn hn0_16 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2505) (fg_km1_d2 hn hn1_16 hr1_7 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2505)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km2_d2 hn hn0_7 hr0_7 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514) (fg_km2_d2 hn hn1_7 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km2_d2 hn hn1_7 hr1_7 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2544) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_M8_rim_p_2544) (fg_km1_d2 hn hn0_18 hr1_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2505) (fg_km4 hn hn1_7 hr1_7 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2456)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km4 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2294) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_M8_rim_p_2508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2572) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2508)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2541) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2497) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km4 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2294) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2456) (fg_km3 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2272)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2541) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2497) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2541) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2497) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2497)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2541) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2541) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km4 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2294) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2541) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2294) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2294)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2456) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2541) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2456) (fg_km4 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2456)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2497) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km3 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2294) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2456) (fg_km3 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2400)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2497) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2497) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2294) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2497) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2294) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2294)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514) (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2497) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2497) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2456) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2497)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km4 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2294) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2456) (fg_km3 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2420)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2294) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2456) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2289)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2294) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2294) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2456) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2294)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2561) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2514)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2574 : FcLB (evalCNF [[8, 16], [0, 14, 15], [2, 8, 17], [3, 10, 18], [10, 11, 15], [11, 12, 16], [12, 13, 17], [7, 13, 14, 18]]) 19 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2248 s_M8_rim_p_2573

theorem s_M8_rim_p_2575 : FcLB (evalCNF [[8, 16], [0, 14, 15], [2, 8, 17], [3, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17], [7, 13, 14, 18]]) 20 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2574

theorem s_M8_rim_p_2576 : FcLB (evalCNF [[0, 14, 15], [1, 8, 16], [2, 8, 17], [3, 10, 18], [10, 11, 15], [11, 12, 16], [6, 12, 13, 17], [7, 13, 14, 18]]) 21 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2575

theorem s_M8_rim_p_2577 : FcLB (evalCNF [[8, 16], [9, 18], [13, 17], [13, 18], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1029 s_M8_rim_p_679

theorem s_M8_rim_p_2578 : FcLB (evalCNF [[8, 16], [13, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2579 : FcLB (evalCNF [[17], [8, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_480

theorem s_M8_rim_p_2580 : FcLB (evalCNF [[8, 16], [13, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2579

theorem s_M8_rim_p_2581 : FcLB (evalCNF [[9], [8, 16], [13, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2580

theorem s_M8_rim_p_2582 : FcLB (evalCNF [[8, 16], [9, 18], [13, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2578 s_M8_rim_p_694 s_M8_rim_p_2581 s_M8_rim_p_1039 s_M8_rim_p_1042

theorem s_M8_rim_p_2583 : FcLB (evalCNF [[8, 16], [9, 18], [13, 17], [8, 9, 17], [13, 14, 18]]) 9 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2577 s_M8_rim_p_2582

theorem s_M8_rim_p_2584 : FcLB (evalCNF [[8, 16], [9, 18], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2583

theorem s_M8_rim_p_2585 : FcLB (evalCNF [[8, 16], [9, 18], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2584

theorem s_M8_rim_p_2586 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [13, 14], [14, 15]]) 7 :=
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
  cnf_first_gate (vs := [11, 12, 13, 14, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2516 rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_20)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1184 rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2516 rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_20)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2515 rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_20) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1184 rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1187 rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2515 rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1181) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1184 rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2515 rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1091) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2515 rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1264) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_1265)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2587 : FcLB (evalCNF [[11, 12], [11, 15], [12, 13], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2586

theorem s_M8_rim_p_2588 : FcLB (evalCNF [[11, 15], [12, 13], [14, 15], [11, 12, 16], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2587

theorem s_M8_rim_p_2589 : FcLB (evalCNF [[11, 15], [14, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2588

theorem s_M8_rim_p_2590 : FcLB (evalCNF [[9, 18], [11, 15], [14, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2589

theorem s_M8_rim_p_2591 : FcLB (evalCNF [[9, 18], [11, 15], [14, 15], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1397

theorem s_M8_rim_p_2592 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [12, 17], [11, 12, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_516 s_M8_rim_p_494

theorem s_M8_rim_p_2593 : FcLB (evalCNF [[11, 15], [12, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1267

theorem s_M8_rim_p_2594 : FcLB (evalCNF [[16], [11, 15], [12, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2593

theorem s_M8_rim_p_2595 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2468 s_M8_rim_p_470 s_M8_rim_p_2594 s_M8_rim_p_523 s_M8_rim_p_524

theorem s_M8_rim_p_2596 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2592 s_M8_rim_p_2595

theorem s_M8_rim_p_2597 : FcLB (evalCNF [[8, 16], [11, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2596

theorem s_M8_rim_p_2598 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2597

theorem s_M8_rim_p_2599 : FcLB (evalCNF [[8, 16], [11, 15], [14, 15], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2597

theorem s_M8_rim_p_2600 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2601 : FcLB (evalCNF [[9, 18], [12, 13], [12, 16], [13, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2602 : FcLB (evalCNF [[8, 9], [8, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_2603 : FcLB (evalCNF [[18], [8, 9], [8, 16]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2602

theorem s_M8_rim_p_2604 : FcLB (evalCNF [[12], [18], [8, 9], [8, 16]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2603

theorem s_M8_rim_p_2605 : FcLB (evalCNF [[12, 13], [13, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_2606 : FcLB (evalCNF [[16], [12, 13], [13, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2605

theorem s_M8_rim_p_2607 : FcLB (evalCNF [[9], [16], [12, 13], [13, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2606

theorem s_M8_rim_p_2608 : FcLB (evalCNF [[8, 16], [12, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rim_p_2609 : FcLB (evalCNF [[13], [8, 16], [12, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2608

theorem s_M8_rim_p_2610 : FcLB (evalCNF [[9], [13], [8, 16], [12, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2609

theorem s_M8_rim_p_2611 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]]) 8 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 8 false = [[9], [16], [12, 13], [13, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [12, 13], [13, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 8 true = [[9, 18], [12, 13], [12, 16], [13, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 18], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 9 false = [[8], [18], [12, 13], [12, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [18], [12, 13], [12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 9 true = [[8, 16], [12, 13], [12, 16], [13, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 12 false = [[13], [16], [8, 9], [9, 18]] := rfl
  have hn0_12 : isNormCNF [[13], [16], [8, 9], [9, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 12 true = [[8, 9], [8, 16], [9, 18], [13, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 16], [9, 18], [13, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 13 false = [[12], [18], [8, 9], [8, 16]] := rfl
  have hn0_13 : isNormCNF [[12], [18], [8, 9], [8, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 13 true = [[8, 9], [8, 16], [9, 18], [12, 16]] := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 16 false = [[8], [12], [9, 18], [13, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [9, 18], [13, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 16 true = [[8, 9], [9, 18], [12, 13], [13, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 18], [12, 13], [13, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 18 false = [[9], [13], [8, 16], [12, 16]] := rfl
  have hn0_18 : isNormCNF [[9], [13], [8, 16], [12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 18 true = [[8, 9], [8, 16], [12, 13], [12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 16], [12, 13], [12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 12, 13, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2607 rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2607 rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2604 rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2607 rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2607 rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2601)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_162 rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_157)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2604 rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_171 rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_162 rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_157)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2604 rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_171 rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2610 rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2604 rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2604 rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2600)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_171 rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_37) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_158) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_158)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2612 : FcLB (evalCNF [[8, 16], [9, 18], [12, 16], [13, 18], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2611

theorem s_M8_rim_p_2613 : FcLB (evalCNF [[8, 16], [9, 18], [12, 16], [8, 9, 17], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2612

theorem s_M8_rim_p_2614 : FcLB (evalCNF [[8, 16], [9, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 12 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2613 s_M8_rim_p_2584

theorem s_M8_rim_p_2615 : FcLB (evalCNF [[8, 16], [12, 16], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2616 : FcLB (evalCNF [[9], [8, 16], [12, 16], [12, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2615

theorem s_M8_rim_p_2617 : FcLB (evalCNF [[8, 16], [9, 18], [12, 16], [12, 17], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2616 s_M8_rim_p_512

theorem s_M8_rim_p_2618 : FcLB (evalCNF [[8, 16], [9, 18], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2619 : FcLB (evalCNF [[8, 16], [9, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1123

theorem s_M8_rim_p_2620 : FcLB (evalCNF [[17], [8, 16], [9, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2619

theorem s_M8_rim_p_2621 : FcLB (evalCNF [[8, 16], [9, 18], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2618 s_M8_rim_p_501 s_M8_rim_p_2620 s_M8_rim_p_508 s_M8_rim_p_510

theorem s_M8_rim_p_2622 : FcLB (evalCNF [[8, 16], [9, 18], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2617 s_M8_rim_p_2621

theorem s_M8_rim_p_2623 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [12, 17], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2622

theorem s_M8_rim_p_2624 : FcLB (evalCNF [[16], [11, 15], [14, 15], [14, 18]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_959

theorem s_M8_rim_p_2625 : FcLB (evalCNF [[11, 15], [11, 16], [14, 15], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2626 : FcLB (evalCNF [[8, 16], [11, 15], [11, 16], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2624 s_M8_rim_p_2625

theorem s_M8_rim_p_2627 : FcLB (evalCNF [[8, 16], [11, 15], [14, 15], [14, 18], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2626

theorem s_M8_rim_p_2628 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [14, 15], [14, 18], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2627

theorem s_M8_rim_p_2629 : FcLB (evalCNF [[11], [8, 16], [8, 17], [12, 17]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2101

theorem s_M8_rim_p_2630 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [12, 17], [11, 12, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2629 s_M8_rim_p_469

theorem s_M8_rim_p_2631 : FcLB (evalCNF [[8, 16], [11, 15]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2002

theorem s_M8_rim_p_2632 : FcLB (evalCNF [[12], [8, 16], [11, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2631

theorem s_M8_rim_p_2633 : FcLB (evalCNF [[8, 16], [12, 17]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1830

theorem s_M8_rim_p_2634 : FcLB (evalCNF [[11], [8, 16], [12, 17]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2633

theorem s_M8_rim_p_2635 : FcLB (evalCNF [[11], [8, 16]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2262

theorem s_M8_rim_p_2636 : FcLB (evalCNF [[11], [12], [8, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2635

theorem s_M8_rim_p_2637 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2255 s_M8_rim_p_2491 s_M8_rim_p_2632 s_M8_rim_p_2634 s_M8_rim_p_2636

theorem s_M8_rim_p_2638 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2630 s_M8_rim_p_2637

theorem s_M8_rim_p_2639 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [14, 15], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2638

theorem s_M8_rim_p_2640 : FcLB (evalCNF [[8, 16], [9, 18], [12, 17], [14, 18], [8, 9, 17], [11, 12, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2622

theorem s_M8_rim_p_2641 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1399 s_M8_rim_p_1400

theorem s_M8_rim_p_2642 : FcLB (evalCNF [[8, 16], [9, 18], [14, 15], [14, 18], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2641

theorem s_M8_rim_p_2643 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [14, 15], [14, 18], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2642

theorem s_M8_rim_p_2644 : FcLB (evalCNF [[14], [8, 16], [11, 15], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2637

theorem s_M8_rim_p_2645 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [14, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2637

theorem s_M8_rim_p_2646 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [14, 15], [14, 18], [11, 12, 16]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2644 s_M8_rim_p_2645

theorem s_M8_rim_p_2647 : FcLB (evalCNF [[9, 18], [12, 17], [14, 15], [14, 18], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_950

theorem s_M8_rim_p_2648 : FcLB (evalCNF [[9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2647

theorem s_M8_rim_p_2649 : FcLB (evalCNF [[14], [8, 16], [9, 18], [12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2621

theorem s_M8_rim_p_2650 : FcLB (evalCNF [[8, 16], [9, 18], [12, 17], [14, 18], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2621

theorem s_M8_rim_p_2651 : FcLB (evalCNF [[8, 16], [9, 18], [12, 17], [14, 15], [14, 18], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2649 s_M8_rim_p_2650

theorem s_M8_rim_p_2652 : FcLB (evalCNF [[9, 18], [11, 15], [11, 16], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_992 s_M8_rim_p_993

theorem s_M8_rim_p_2653 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2652

theorem s_M8_rim_p_2654 : FcLB (evalCNF [[17], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2653

theorem s_M8_rim_p_2655 : FcLB (evalCNF [[8, 16], [11, 15], [11, 12, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2656 : FcLB (evalCNF [[11, 15], [12, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_477

theorem s_M8_rim_p_2657 : FcLB (evalCNF [[16], [11, 15], [12, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2656

theorem s_M8_rim_p_2658 : FcLB (evalCNF [[8, 16], [11, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_481

theorem s_M8_rim_p_2659 : FcLB (evalCNF [[12], [8, 16], [11, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2658

theorem s_M8_rim_p_2660 : FcLB (evalCNF [[12], [16], [11, 15]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1267

theorem s_M8_rim_p_2661 : FcLB (evalCNF [[8, 16], [11, 15], [12, 17], [11, 12, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1996 s_M8_rim_p_2655 s_M8_rim_p_2657 s_M8_rim_p_2659 s_M8_rim_p_2660

theorem s_M8_rim_p_2662 : FcLB (evalCNF [[9], [8, 16], [11, 15], [12, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2661

theorem s_M8_rim_p_2663 : FcLB (evalCNF [[9], [14], [8, 16], [11, 15], [12, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2662

theorem s_M8_rim_p_2664 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [12, 17], [14, 15], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2592

theorem s_M8_rim_p_2665 : FcLB (evalCNF [[18], [8, 16], [8, 17], [11, 15], [12, 17], [14, 15], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2664

theorem s_M8_rim_p_2666 : FcLB (evalCNF [[8, 9], [9, 18], [11, 15], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_956 s_M8_rim_p_957

theorem s_M8_rim_p_2667 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [14, 15], [14, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2666

theorem s_M8_rim_p_2668 : FcLB (evalCNF [[12], [8, 9], [8, 16], [9, 18], [11, 15], [14, 15], [14, 18]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2667

theorem s_M8_rim_p_2669 : FcLB (evalCNF [[9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_994

theorem s_M8_rim_p_2670 : FcLB (evalCNF [[8], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2669

theorem s_M8_rim_p_2671 : FcLB (evalCNF [[8, 16], [12, 16], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2672 : FcLB (evalCNF [[9], [8, 16], [12, 16], [12, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2671

theorem s_M8_rim_p_2673 : FcLB (evalCNF [[8, 16], [9, 18], [12, 16], [12, 17], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2672 s_M8_rim_p_129

theorem s_M8_rim_p_2674 : FcLB (evalCNF [[8, 16], [9, 18], [12, 16], [12, 17], [14, 18], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2673

theorem s_M8_rim_p_2675 : FcLB (evalCNF [[15], [8, 16], [9, 18], [12, 16], [12, 17], [14, 18], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2674

theorem s_M8_rim_p_2676 : FcLB (evalCNF [[8, 16], [12, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2677 : FcLB (evalCNF [[17], [8, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2262

theorem s_M8_rim_p_2678 : FcLB (evalCNF [[8, 16], [12, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2677

theorem s_M8_rim_p_2679 : FcLB (evalCNF [[9], [8, 16], [12, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2678

theorem s_M8_rim_p_2680 : FcLB (evalCNF [[8, 16], [9, 18], [12, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_1333 s_M8_rim_p_2676 s_M8_rim_p_1337 s_M8_rim_p_2679 s_M8_rim_p_1342

theorem s_M8_rim_p_2681 : FcLB (evalCNF [[11], [8, 16], [9, 18], [12, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2680

theorem s_M8_rim_p_2682 : FcLB (evalCNF [[11], [14], [8, 16], [9, 18], [12, 17], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2681

theorem s_M8_rim_p_2683 : FcLB (evalCNF [[8, 16], [12, 17], [8, 9, 17], [11, 12, 16]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_512 s_M8_rim_p_2676

theorem s_M8_rim_p_2684 : FcLB (evalCNF [[18], [8, 16], [12, 17], [8, 9, 17], [11, 12, 16]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2683

theorem s_M8_rim_p_2685 : FcLB (evalCNF [[15], [18], [8, 16], [12, 17], [8, 9, 17], [11, 12, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2684

set_option maxHeartbeats 4000000 in
theorem s_M8_rim_p_2686 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]]) 12 :=
  have hn : isNormCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 8 false = [[16], [9, 17], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18]] := rfl
  have hn0_8 : isNormCNF [[16], [9, 17], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 8 true = [[9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [11, 12, 16]] := rfl
  have hn1_8 : isNormCNF [[9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [11, 12, 16]] = true := rfl
  have hr0_9 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 9 false = [[18], [8, 16], [8, 17], [11, 15], [12, 17], [14, 15], [11, 12, 16]] := rfl
  have hn0_9 : isNormCNF [[18], [8, 16], [8, 17], [11, 15], [12, 17], [14, 15], [11, 12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 9 true = [[8, 16], [11, 15], [12, 17], [14, 15], [14, 18], [11, 12, 16]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [11, 15], [12, 17], [14, 15], [14, 18], [11, 12, 16]] = true := rfl
  have hr0_11 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 11 false = [[15], [8, 16], [9, 18], [12, 16], [12, 17], [14, 18], [8, 9, 17]] := rfl
  have hn0_11 : isNormCNF [[15], [8, 16], [9, 18], [12, 16], [12, 17], [14, 18], [8, 9, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 11 true = [[8, 16], [9, 18], [12, 17], [14, 15], [14, 18], [8, 9, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 16], [9, 18], [12, 17], [14, 15], [14, 18], [8, 9, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 12 false = [[17], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] := rfl
  have hn0_12 : isNormCNF [[17], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 12 true = [[8, 16], [9, 18], [11, 15], [14, 15], [14, 18], [8, 9, 17]] := rfl
  have hn1_12 : isNormCNF [[8, 16], [9, 18], [11, 15], [14, 15], [14, 18], [8, 9, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 14 false = [[15], [18], [8, 16], [12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hn0_14 : isNormCNF [[15], [18], [8, 16], [12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 14 true = [[8, 16], [9, 18], [11, 15], [12, 17], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_14 : isNormCNF [[8, 16], [9, 18], [11, 15], [12, 17], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 15 false = [[11], [14], [8, 16], [9, 18], [12, 17], [8, 9, 17]] := rfl
  have hn0_15 : isNormCNF [[11], [14], [8, 16], [9, 18], [12, 17], [8, 9, 17]] = true := rfl
  have hr1_15 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 15 true = [[8, 16], [9, 18], [12, 17], [14, 18], [8, 9, 17], [11, 12, 16]] := rfl
  have hn1_15 : isNormCNF [[8, 16], [9, 18], [12, 17], [14, 18], [8, 9, 17], [11, 12, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 16 false = [[8], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [9, 18], [11, 12], [11, 15], [12, 17], [14, 15], [14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 16 true = [[9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17]] := rfl
  have hn1_16 : isNormCNF [[9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 17 false = [[12], [8, 9], [8, 16], [9, 18], [11, 15], [14, 15], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[12], [8, 9], [8, 16], [9, 18], [11, 15], [14, 15], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 17 true = [[8, 16], [9, 18], [11, 15], [14, 15], [14, 18], [11, 12, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 16], [9, 18], [11, 15], [14, 15], [14, 18], [11, 12, 16]] = true := rfl
  have hr0_18 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 18 false = [[9], [14], [8, 16], [11, 15], [12, 17], [11, 12, 16]] := rfl
  have hr1_18 : restrictCNF [[8, 16], [9, 18], [11, 15], [12, 17], [14, 15], [14, 18], [8, 9, 17], [11, 12, 16]] 18 true = [[8, 16], [11, 15], [12, 17], [14, 15], [8, 9, 17], [11, 12, 16]] := rfl
  cnf_first_gate (vs := [8, 9, 11, 12, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2665) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2646) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2665) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_2646)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2675) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2651) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2675) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2651)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2654) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2643) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2654) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2643)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2685) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2623) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2685) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2623)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2682) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2640) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2682) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2670) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2648) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2670) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2648)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2668) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2628) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2668) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2628)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2665) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2665) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2646) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rim_p_2646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2665) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2665) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2646) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2646)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2685) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2623) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2685) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2665) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2665) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2646) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2665) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2665) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2646) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2665) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2665) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2646) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2646)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2654) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2643) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2654) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_2643)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2685) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2623) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2685) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2623)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2682) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2640) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2682) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2675) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2675) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2651) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2651)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2668) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2628) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2668) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2628)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2685) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2623) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2685) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rim_p_2623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2654) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2654) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2643) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2654) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2654) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2643) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2643)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2654) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2654) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2643) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2643)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2685) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2685) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2623) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rim_p_2623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2685) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2685) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2623) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2623)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2685) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2685) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2623) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2623)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2682) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2682) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2640) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_2640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2682) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2682) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2640) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2668) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2628) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2668) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rim_p_2628)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2663) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_2639)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2687 : FcLB (evalCNF [[11, 15], [14, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2251

theorem s_M8_rim_p_2688 : FcLB (evalCNF [[8, 16], [11, 15], [14, 15], [11, 12, 16], [12, 13, 17], [13, 14, 18]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2687

theorem s_M8_rim_p_2689 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]]) 8 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 8 false = [[9], [16], [12, 13], [13, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [12, 13], [13, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 8 true = [[9, 18], [12, 13], [12, 16], [13, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 18], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 9 false = [[8], [18], [12, 13], [12, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [18], [12, 13], [12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 9 true = [[8, 16], [12, 13], [12, 16], [13, 18]] := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 12 false = [[13], [16], [8, 9], [9, 18]] := rfl
  have hn0_12 : isNormCNF [[13], [16], [8, 9], [9, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 12 true = [[8, 9], [8, 16], [9, 18], [13, 18]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [8, 16], [9, 18], [13, 18]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 13 false = [[12], [18], [8, 9], [8, 16]] := rfl
  have hn0_13 : isNormCNF [[12], [18], [8, 9], [8, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 13 true = [[8, 9], [8, 16], [9, 18], [12, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 16], [9, 18], [12, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 16 false = [[8], [12], [9, 18], [13, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [9, 18], [13, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 16 true = [[8, 9], [9, 18], [12, 13], [13, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 18], [12, 13], [13, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 18 false = [[9], [13], [8, 16], [12, 16]] := rfl
  have hn0_18 : isNormCNF [[9], [13], [8, 16], [12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 18 true = [[8, 9], [8, 16], [12, 13], [12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 16], [12, 13], [12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 12, 13, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_162 rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_157)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_168 rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_159)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_119 rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_107 rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_165 rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_104)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_162 rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_157)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_162 rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_157)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_162 rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_157)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_162 rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_157) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_157)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_168 rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_159)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_168 rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_159)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_168 rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_159) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_159)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_119 rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_119 rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_102)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_107 rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_101)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2690 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2689

theorem s_M8_rim_p_2691 : FcLB (evalCNF [[15], [8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2690

theorem s_M8_rim_p_2692 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [12, 13], [14, 15], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1377 s_M8_rim_p_1378

theorem s_M8_rim_p_2693 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [12, 13], [14, 15], [11, 12, 16], [13, 14, 18]]) 12 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2691 s_M8_rim_p_2692

theorem s_M8_rim_p_2694 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]]) 8 :=
  have hn : isNormCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 8 false = [[9], [16], [12, 13], [13, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [16], [12, 13], [13, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 8 true = [[9, 18], [12, 13], [12, 16], [13, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 18], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 9 false = [[8], [18], [12, 13], [12, 16]] := rfl
  have hn0_9 : isNormCNF [[8], [18], [12, 13], [12, 16]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 9 true = [[8, 16], [12, 13], [12, 16], [13, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 16], [12, 13], [12, 16], [13, 18]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 12 false = [[13], [16], [8, 9], [9, 18]] := rfl
  have hn0_12 : isNormCNF [[13], [16], [8, 9], [9, 18]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 12 true = [[8, 9], [8, 16], [9, 18], [13, 18]] := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 13 false = [[12], [18], [8, 9], [8, 16]] := rfl
  have hn0_13 : isNormCNF [[12], [18], [8, 9], [8, 16]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 13 true = [[8, 9], [8, 16], [9, 18], [12, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 16], [9, 18], [12, 16]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 16 false = [[8], [12], [9, 18], [13, 18]] := rfl
  have hn0_16 : isNormCNF [[8], [12], [9, 18], [13, 18]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 16 true = [[8, 9], [9, 18], [12, 13], [13, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 18], [12, 13], [13, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 18 false = [[9], [13], [8, 16], [12, 16]] := rfl
  have hn0_18 : isNormCNF [[9], [13], [8, 16], [12, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 16], [9, 18], [12, 13], [12, 16], [13, 18]] 18 true = [[8, 9], [8, 16], [12, 13], [12, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 16], [12, 13], [12, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 12, 13, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_110 rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rim_p_99)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_113 rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_100)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_165 rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_104)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_165 rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_104)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_116 rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_104) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_113 rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rim_p_100)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_110 rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_99)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_110 rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_99)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_110 rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_99) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_99)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_113 rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rim_p_100)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_113 rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_100)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_113 rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_100) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_100)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_107 rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rim_p_101)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_116 rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_102) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_116 rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_101) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rim_p_103)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rim_p_2695 : FcLB (evalCNF [[8, 16], [9, 18], [12, 16], [13, 18], [8, 9, 17], [12, 13, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2694

theorem s_M8_rim_p_2696 : FcLB (evalCNF [[8, 16], [9, 18], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2695

theorem s_M8_rim_p_2697 : FcLB (evalCNF [[15], [8, 16], [9, 18], [13, 18], [8, 9, 17], [11, 12, 16], [12, 13, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2696

theorem s_M8_rim_p_2698 : FcLB (evalCNF [[8, 16], [9, 18], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1436

theorem s_M8_rim_p_2699 : FcLB (evalCNF [[8, 16], [11, 15], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2700 : FcLB (evalCNF [[9], [8, 16], [11, 15], [11, 16]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2699

theorem s_M8_rim_p_2701 : FcLB (evalCNF [[8, 9], [8, 16], [11, 15], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2702 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2700 s_M8_rim_p_2701

theorem s_M8_rim_p_2703 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [11, 16], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2702

theorem s_M8_rim_p_2704 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2703

theorem s_M8_rim_p_2705 : FcLB (evalCNF [[8, 16], [9, 18], [13, 17], [13, 18], [8, 9, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_1547 s_M8_rim_p_145

theorem s_M8_rim_p_2706 : FcLB (evalCNF [[8, 16], [9, 18], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2707 : FcLB (evalCNF [[8, 16], [9, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_509

theorem s_M8_rim_p_2708 : FcLB (evalCNF [[17], [8, 16], [9, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2707

theorem s_M8_rim_p_2709 : FcLB (evalCNF [[8, 16], [9, 18], [13, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2706 s_M8_rim_p_680 s_M8_rim_p_2708 s_M8_rim_p_1122 s_M8_rim_p_1124

theorem s_M8_rim_p_2710 : FcLB (evalCNF [[8, 16], [9, 18], [13, 17], [8, 9, 17], [13, 14, 18]]) 9 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2705 s_M8_rim_p_2709

theorem s_M8_rim_p_2711 : FcLB (evalCNF [[8, 16], [9, 18], [11, 16], [13, 17], [8, 9, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2710

theorem s_M8_rim_p_2712 : FcLB (evalCNF [[9, 18], [11, 15], [13, 17], [14, 15], [8, 9, 17], [13, 14, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1436

theorem s_M8_rim_p_2713 : FcLB (evalCNF [[18], [11, 15], [11, 16], [14, 15]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2357

theorem s_M8_rim_p_2714 : FcLB (evalCNF [[11, 15], [11, 16], [14, 15], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2715 : FcLB (evalCNF [[9, 18], [11, 15], [11, 16], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2713 s_M8_rim_p_2714

theorem s_M8_rim_p_2716 : FcLB (evalCNF [[9, 18], [11, 15], [11, 16], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2715

theorem s_M8_rim_p_2717 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2716

theorem s_M8_rim_p_2718 : FcLB (evalCNF [[11], [8, 16], [9, 18], [13, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2709

theorem s_M8_rim_p_2719 : FcLB (evalCNF [[8, 16], [9, 18], [11, 16], [13, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2709

theorem s_M8_rim_p_2720 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [11, 16], [13, 17], [8, 9, 17]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2718 s_M8_rim_p_2719

theorem s_M8_rim_p_2721 : FcLB (evalCNF [[8, 16], [11, 15], [11, 16], [13, 17], [14, 15], [13, 14, 18]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2361

theorem s_M8_rim_p_2722 : FcLB (evalCNF [[11], [9, 18], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1435

theorem s_M8_rim_p_2723 : FcLB (evalCNF [[9, 18], [11, 15], [13, 17], [14, 15], [13, 14, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1435

theorem s_M8_rim_p_2724 : FcLB (evalCNF [[9, 18], [11, 15], [11, 16], [13, 17], [14, 15], [13, 14, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2722 s_M8_rim_p_2723

theorem s_M8_rim_p_2725 : FcLB (evalCNF [[11, 15], [11, 16], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2726 : FcLB (evalCNF [[8], [11, 15], [11, 16], [14, 15]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2725

theorem s_M8_rim_p_2727 : FcLB (evalCNF [[8, 16], [11, 15], [11, 16], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2728 : FcLB (evalCNF [[8, 9], [8, 16], [11, 15], [11, 16], [14, 15]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2726 s_M8_rim_p_2727

theorem s_M8_rim_p_2729 : FcLB (evalCNF [[8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2728

theorem s_M8_rim_p_2730 : FcLB (evalCNF [[13], [8, 9], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2729

theorem s_M8_rim_p_2731 : FcLB (evalCNF [[8, 16], [13, 17], [8, 9, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2732 : FcLB (evalCNF [[8, 16], [13, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1041

theorem s_M8_rim_p_2733 : FcLB (evalCNF [[9], [8, 16], [13, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2732

theorem s_M8_rim_p_2734 : FcLB (evalCNF [[8, 16], [9, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_1053

theorem s_M8_rim_p_2735 : FcLB (evalCNF [[17], [8, 16], [9, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2734

theorem s_M8_rim_p_2736 : FcLB (evalCNF [[9], [17], [8, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2579

theorem s_M8_rim_p_2737 : FcLB (evalCNF [[8, 16], [9, 18], [13, 17], [8, 9, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rim_p_2731 s_M8_rim_p_2618 s_M8_rim_p_2733 s_M8_rim_p_2735 s_M8_rim_p_2736

theorem s_M8_rim_p_2738 : FcLB (evalCNF [[14], [8, 16], [9, 18], [13, 17], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2737

theorem s_M8_rim_p_2739 : FcLB (evalCNF [[11], [14], [8, 16], [9, 18], [13, 17], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2738

theorem s_M8_rim_p_2740 : FcLB (evalCNF [[8, 16], [9, 18], [11, 16], [13, 17], [13, 18], [8, 9, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2577

theorem s_M8_rim_p_2741 : FcLB (evalCNF [[15], [8, 16], [9, 18], [11, 16], [13, 17], [13, 18], [8, 9, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2740

theorem s_M8_rim_p_2742 : FcLB (evalCNF [[8, 16], [11, 15], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2743 : FcLB (evalCNF [[14], [8, 16], [11, 15], [11, 16]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2742

theorem s_M8_rim_p_2744 : FcLB (evalCNF [[8, 16], [11, 15], [11, 16], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rim_p_2745 : FcLB (evalCNF [[8, 16], [11, 15], [11, 16], [14, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2743 s_M8_rim_p_2744

theorem s_M8_rim_p_2746 : FcLB (evalCNF [[8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2745

theorem s_M8_rim_p_2747 : FcLB (evalCNF [[17], [8, 16], [9, 18], [11, 15], [11, 16], [14, 15], [14, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2746

theorem s_M8_rim_p_2748 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [11, 16], [14, 15]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rim_p_2726 s_M8_rim_p_2727

theorem s_M8_rim_p_2749 : FcLB (evalCNF [[8, 16], [8, 17], [11, 15], [11, 16], [13, 17], [14, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rim_p_2748

end FcKernel.Certs
