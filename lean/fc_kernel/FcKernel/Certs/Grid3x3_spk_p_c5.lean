import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_spk_p_c0
import FcKernel.Certs.Grid3x3_spk_p_c1
import FcKernel.Certs.Grid3x3_spk_p_c2
import FcKernel.Certs.Grid3x3_spk_p_c3
import FcKernel.Certs.Grid3x3_spk_p_c4

namespace FcKernel.Certs

theorem s_Grid3x3_spk_p_1250 : FcLB (evalCNF [[11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1249

theorem s_Grid3x3_spk_p_1251 : FcLB (evalCNF [[15, 17], [16, 19], [4, 15, 16], [8, 17, 19]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_796 s_Grid3x3_spk_p_797

theorem s_Grid3x3_spk_p_1252 : FcLB (evalCNF [[16, 19], [4, 15, 16], [8, 17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1251

theorem s_Grid3x3_spk_p_1253 : FcLB (evalCNF [[11, 12], [16, 19], [4, 15, 16], [8, 17, 19], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1252

theorem s_Grid3x3_spk_p_1254 : FcLB (evalCNF [[14], [11, 12], [16, 19], [4, 15, 16], [8, 17, 19], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1253

theorem s_Grid3x3_spk_p_1255 : FcLB (evalCNF [[4, 15], [11, 12], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1256 : FcLB (evalCNF [[4, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1063

theorem s_Grid3x3_spk_p_1257 : FcLB (evalCNF [[12], [4, 15]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1256

theorem s_Grid3x3_spk_p_1258 : FcLB (evalCNF [[4, 15], [11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1257

theorem s_Grid3x3_spk_p_1259 : FcLB (evalCNF [[17], [4, 15], [11, 12]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1258

theorem s_Grid3x3_spk_p_1260 : FcLB (evalCNF [[4, 15], [11, 12], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 19) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_662 s_Grid3x3_spk_p_1255 s_Grid3x3_spk_p_665 s_Grid3x3_spk_p_1259 s_Grid3x3_spk_p_669

theorem s_Grid3x3_spk_p_1261 : FcLB (evalCNF [[11, 12], [17, 19], [4, 15, 16], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1260

theorem s_Grid3x3_spk_p_1262 : FcLB (evalCNF [[11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1261

theorem s_Grid3x3_spk_p_1263 : FcLB (evalCNF [[18], [11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1262

theorem s_Grid3x3_spk_p_1264 : FcLB (evalCNF [[18], [17, 19]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_186

theorem s_Grid3x3_spk_p_1265 : FcLB (evalCNF [[14, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1264

theorem s_Grid3x3_spk_p_1266 : FcLB (evalCNF [[16], [14, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1265

theorem s_Grid3x3_spk_p_1267 : FcLB (evalCNF [[14, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1210 s_Grid3x3_spk_p_73 s_Grid3x3_spk_p_1212 s_Grid3x3_spk_p_1266 s_Grid3x3_spk_p_1215

theorem s_Grid3x3_spk_p_1268 : FcLB (evalCNF [[14, 18], [15, 16], [8, 17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1267

theorem s_Grid3x3_spk_p_1269 : FcLB (evalCNF [[14, 18], [4, 15, 16], [8, 17, 19], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1268

theorem s_Grid3x3_spk_p_1270 : FcLB (evalCNF [[12], [14, 18], [4, 15, 16], [8, 17, 19], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1269

theorem s_Grid3x3_spk_p_1271 : FcLB (evalCNF [[11, 12], [14, 18], [17, 19], [4, 15, 16], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1249

theorem s_Grid3x3_spk_p_1272 : FcLB (evalCNF [[14, 18], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_230

theorem s_Grid3x3_spk_p_1273 : FcLB (evalCNF [[11, 12], [14, 18], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1272

theorem s_Grid3x3_spk_p_1274 : FcLB (evalCNF [[11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_752

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_1275 : FcLB (evalCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_4 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 4 false = [[11, 12], [14, 18], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_4 : isNormCNF [[11, 12], [14, 18], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_4 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 4 true = [[11, 12], [14, 18], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_4 : isNormCNF [[11, 12], [14, 18], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 8 false = [[11, 12], [14, 18], [17, 19], [4, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_8 : isNormCNF [[11, 12], [14, 18], [17, 19], [4, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_8 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 8 true = [[11, 12], [14, 18], [4, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [14, 18], [4, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 11 false = [[12], [14, 18], [4, 15, 16], [8, 17, 19], [16, 18, 19]] := rfl
  have hn0_11 : isNormCNF [[12], [14, 18], [4, 15, 16], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 11 true = [[14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hr0_12 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 12 false = [[11], [14, 18], [15, 17], [4, 15, 16], [8, 17, 19], [16, 18, 19]] := rfl
  have hn0_12 : isNormCNF [[11], [14, 18], [15, 17], [4, 15, 16], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 12 true = [[14, 18], [4, 15, 16], [8, 17, 19], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[14, 18], [4, 15, 16], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 14 false = [[18], [11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[18], [11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 14 true = [[11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 15 false = [[4, 16], [11, 12], [12, 17], [14, 18], [8, 17, 19], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[4, 16], [11, 12], [12, 17], [14, 18], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 15 true = [[11, 12], [14, 18], [8, 17, 19], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [14, 18], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 16 false = [[4, 15], [11, 12], [14, 18], [18, 19], [8, 17, 19], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[4, 15], [11, 12], [14, 18], [18, 19], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 16 true = [[11, 12], [14, 18], [8, 17, 19], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[11, 12], [14, 18], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 17 false = [[8, 19], [11, 12], [12, 15], [14, 18], [4, 15, 16], [16, 18, 19]] := rfl
  have hn0_17 : isNormCNF [[8, 19], [11, 12], [12, 15], [14, 18], [4, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_17 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 17 true = [[11, 12], [14, 18], [4, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[11, 12], [14, 18], [4, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 18 false = [[14], [11, 12], [16, 19], [4, 15, 16], [8, 17, 19], [12, 15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [11, 12], [16, 19], [4, 15, 16], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 18 true = [[11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr0_19 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 19 false = [[8, 17], [11, 12], [14, 18], [16, 18], [4, 15, 16], [12, 15, 17]] := rfl
  have hn0_19 : isNormCNF [[8, 17], [11, 12], [14, 18], [16, 18], [4, 15, 16], [12, 15, 17]] = true := rfl
  have hr1_19 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 19 true = [[11, 12], [14, 18], [4, 15, 16], [12, 15, 17]] := rfl
  have hn1_19 : isNormCNF [[11, 12], [14, 18], [4, 15, 16], [12, 15, 17]] = true := rfl
  cnf_first_gate (vs := [4, 8, 11, 12, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1243) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1243)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1273) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1273) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1248) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1248)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1263) (fg_km2_d2 hn hn0_4 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1250) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1263) (fg_km2_d2 hn hn1_4 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1273) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1273) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1248) (fg_km4 hn hn1_4 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1273) (fg_km2_d2 hn hn1_4 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207) (fg_km4 hn hn1_4 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1273) (fg_km2_d2 hn hn1_4 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1248)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_4 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1273) (fg_km1_d2 hn hn1_18 hr0_4 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1273) (fg_km1_d2 hn hn0_18 hr1_4 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1248) (fg_km1_d2 hn hn1_18 hr1_4 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1248)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209) (fg_km1_d2 hn hn1_19 hr0_4 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1273) (fg_km2_d2 hn hn1_4 hr1_4 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209) (fg_km1_d2 hn hn1_19 hr1_4 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1248)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1243) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1243) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1243) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1243) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1243) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1243) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1271) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1243) (fg_km4 hn hn1_8 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km6 hn hn0_11 hr0_11 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1232 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1236) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245) (fg_km1_d1 hn hr1_11 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1270) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1245)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1263) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1250) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1263) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1236) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1236) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1236) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1236) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1236) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1236) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1254) (fg_km5 hn hn1_18 hr1_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1232 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1236)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1236) (fg_km2_d2 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209) (fg_km4 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1263) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1263) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1250) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1250)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1263) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1250)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1263) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1263) (fg_km6 hn hn0_14 hr0_14 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1274 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1254) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1250) (fg_km1_d1 hn hr1_14 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1250)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1263) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1250)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km4 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1254) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1254) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km2_d2 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209) (fg_km4 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km4 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1254) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1207)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1254) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209) (fg_km3 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1254) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209) (fg_km4 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1209)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_1276 : FcLB (evalCNF [[10], [11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 14 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1275

theorem s_Grid3x3_spk_p_1277 : FcLB (evalCNF [[8, 17], [11, 12], [14, 18], [16, 18], [4, 15, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1020

theorem s_Grid3x3_spk_p_1278 : FcLB (evalCNF [[18], [4, 15], [11, 12], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1260

theorem s_Grid3x3_spk_p_1279 : FcLB (evalCNF [[4, 15], [11, 12], [17, 19], [18, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1260

theorem s_Grid3x3_spk_p_1280 : FcLB (evalCNF [[4, 15], [11, 12], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1278 s_Grid3x3_spk_p_1279

theorem s_Grid3x3_spk_p_1281 : FcLB (evalCNF [[4, 15], [11, 12], [14, 18], [18, 19], [8, 17, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1280

theorem s_Grid3x3_spk_p_1282 : FcLB (evalCNF [[18], [4, 16]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1094

theorem s_Grid3x3_spk_p_1283 : FcLB (evalCNF [[4, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1282

theorem s_Grid3x3_spk_p_1284 : FcLB (evalCNF [[19], [4, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1283

theorem s_Grid3x3_spk_p_1285 : FcLB (evalCNF [[4, 16], [8, 19], [14, 18], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1221 s_Grid3x3_spk_p_900 s_Grid3x3_spk_p_1284 s_Grid3x3_spk_p_1214 s_Grid3x3_spk_p_1215

theorem s_Grid3x3_spk_p_1286 : FcLB (evalCNF [[4, 16], [14, 18], [8, 17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1285

theorem s_Grid3x3_spk_p_1287 : FcLB (evalCNF [[14, 18], [4, 15, 16], [8, 17, 19], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1286

theorem s_Grid3x3_spk_p_1288 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19], [4, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1289 : FcLB (evalCNF [[15, 17], [16, 19], [4, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1290 : FcLB (evalCNF [[15, 17], [16, 19], [4, 15, 16], [8, 17, 19]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1288 s_Grid3x3_spk_p_1289

theorem s_Grid3x3_spk_p_1291 : FcLB (evalCNF [[15, 17], [4, 15, 16], [8, 17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1290

theorem s_Grid3x3_spk_p_1292 : FcLB (evalCNF [[14, 18], [15, 17], [4, 15, 16], [8, 17, 19], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1291

theorem s_Grid3x3_spk_p_1293 : FcLB (evalCNF [[11], [14, 18], [15, 17], [4, 15, 16], [8, 17, 19], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1292

theorem s_Grid3x3_spk_p_1294 : FcLB (evalCNF [[11, 12], [14, 18], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_543

theorem s_Grid3x3_spk_p_1295 : FcLB (evalCNF [[14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1272

theorem s_Grid3x3_spk_p_1296 : FcLB (evalCNF [[14, 18], [15, 16], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1297 : FcLB (evalCNF [[12], [14, 18], [15, 16], [16, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1296

theorem s_Grid3x3_spk_p_1298 : FcLB (evalCNF [[12, 15], [14, 18], [15, 16], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1299 : FcLB (evalCNF [[11, 12], [12, 15], [14, 18], [15, 16], [16, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1297 s_Grid3x3_spk_p_1298

theorem s_Grid3x3_spk_p_1300 : FcLB (evalCNF [[11, 12], [14, 18], [15, 16], [16, 18], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1299

theorem s_Grid3x3_spk_p_1301 : FcLB (evalCNF [[11, 12], [14, 18], [15, 16], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1300

theorem s_Grid3x3_spk_p_1302 : FcLB (evalCNF [[11, 12], [14, 18], [4, 15, 16], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1301

theorem s_Grid3x3_spk_p_1303 : FcLB (evalCNF [[11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_735

theorem s_Grid3x3_spk_p_1304 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19], [4, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1305 : FcLB (evalCNF [[15, 17], [16, 19], [4, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1306 : FcLB (evalCNF [[15, 17], [16, 19], [4, 15, 16], [8, 17, 19]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1304 s_Grid3x3_spk_p_1305

theorem s_Grid3x3_spk_p_1307 : FcLB (evalCNF [[16, 19], [4, 15, 16], [8, 17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1306

theorem s_Grid3x3_spk_p_1308 : FcLB (evalCNF [[11, 12], [16, 19], [4, 15, 16], [8, 17, 19], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1307

theorem s_Grid3x3_spk_p_1309 : FcLB (evalCNF [[14], [11, 12], [16, 19], [4, 15, 16], [8, 17, 19], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1308

theorem s_Grid3x3_spk_p_1310 : FcLB (evalCNF [[18], [11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1274

theorem s_Grid3x3_spk_p_1311 : FcLB (evalCNF [[14, 18], [15, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_755

theorem s_Grid3x3_spk_p_1312 : FcLB (evalCNF [[19], [14, 18], [15, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1311

theorem s_Grid3x3_spk_p_1313 : FcLB (evalCNF [[14, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_73 s_Grid3x3_spk_p_1210 s_Grid3x3_spk_p_77 s_Grid3x3_spk_p_1312 s_Grid3x3_spk_p_83

theorem s_Grid3x3_spk_p_1314 : FcLB (evalCNF [[14, 18], [17, 19], [4, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1313

theorem s_Grid3x3_spk_p_1315 : FcLB (evalCNF [[14, 18], [4, 15, 16], [8, 17, 19], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1314

theorem s_Grid3x3_spk_p_1316 : FcLB (evalCNF [[12], [14, 18], [4, 15, 16], [8, 17, 19], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1315

theorem s_Grid3x3_spk_p_1317 : FcLB (evalCNF [[11, 12], [14, 18], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_735

theorem s_Grid3x3_spk_p_1318 : FcLB (evalCNF [[11, 12], [14, 18], [17, 19], [4, 15, 16], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1244

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_1319 : FcLB (evalCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_4 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 4 false = [[11, 12], [14, 18], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_4 : isNormCNF [[11, 12], [14, 18], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_4 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 4 true = [[11, 12], [14, 18], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_4 : isNormCNF [[11, 12], [14, 18], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 8 false = [[11, 12], [14, 18], [17, 19], [4, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_8 : isNormCNF [[11, 12], [14, 18], [17, 19], [4, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_8 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 8 true = [[11, 12], [14, 18], [4, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [14, 18], [4, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 11 false = [[12], [14, 18], [4, 15, 16], [8, 17, 19], [16, 18, 19]] := rfl
  have hn0_11 : isNormCNF [[12], [14, 18], [4, 15, 16], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 11 true = [[14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hr0_12 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 12 false = [[11], [14, 18], [15, 17], [4, 15, 16], [8, 17, 19], [16, 18, 19]] := rfl
  have hn0_12 : isNormCNF [[11], [14, 18], [15, 17], [4, 15, 16], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 12 true = [[14, 18], [4, 15, 16], [8, 17, 19], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[14, 18], [4, 15, 16], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 14 false = [[18], [11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[18], [11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 14 true = [[11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 15 false = [[4, 16], [11, 12], [12, 17], [14, 18], [8, 17, 19], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[4, 16], [11, 12], [12, 17], [14, 18], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 15 true = [[11, 12], [14, 18], [8, 17, 19], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [14, 18], [8, 17, 19], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 16 false = [[4, 15], [11, 12], [14, 18], [18, 19], [8, 17, 19], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[4, 15], [11, 12], [14, 18], [18, 19], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 16 true = [[11, 12], [14, 18], [8, 17, 19], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[11, 12], [14, 18], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 17 false = [[8, 19], [11, 12], [12, 15], [14, 18], [4, 15, 16], [16, 18, 19]] := rfl
  have hn0_17 : isNormCNF [[8, 19], [11, 12], [12, 15], [14, 18], [4, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_17 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 17 true = [[11, 12], [14, 18], [4, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[11, 12], [14, 18], [4, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 18 false = [[14], [11, 12], [16, 19], [4, 15, 16], [8, 17, 19], [12, 15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [11, 12], [16, 19], [4, 15, 16], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 18 true = [[11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [4, 15, 16], [8, 17, 19], [12, 15, 17]] = true := rfl
  have hr0_19 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 19 false = [[8, 17], [11, 12], [14, 18], [16, 18], [4, 15, 16], [12, 15, 17]] := rfl
  have hn0_19 : isNormCNF [[8, 17], [11, 12], [14, 18], [16, 18], [4, 15, 16], [12, 15, 17]] = true := rfl
  have hr1_19 : restrictCNF [[11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]] 19 true = [[11, 12], [14, 18], [4, 15, 16], [12, 15, 17]] := rfl
  have hn1_19 : isNormCNF [[11, 12], [14, 18], [4, 15, 16], [12, 15, 17]] = true := rfl
  cnf_first_gate (vs := [4, 8, 11, 12, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1294) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1294)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1294) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1294)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d2 hn hn1_14 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1294) (fg_km1_d2 hn hn1_14 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1294)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1294) (fg_km4 hn hn1_4 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1294) (fg_km4 hn hn1_4 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1294) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1294)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_4 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d2 hn hn1_18 hr0_4 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d2 hn hn0_18 hr1_4 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1294) (fg_km1_d2 hn hn1_18 hr1_4 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1294)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_4 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d2 hn hn1_19 hr0_4 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1317) (fg_km1_d2 hn hn0_19 hr1_4 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1294) (fg_km1_d2 hn hn1_19 hr1_4 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1294)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1318) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1318) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1302) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1302)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1310) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1303) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1310) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1318) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1302)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1318) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1318) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1318) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1302) (fg_km4 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1318) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1318) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1302) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1302)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1318) (fg_km2_d2 hn hn1_8 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277) (fg_km4 hn hn1_8 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km6 hn hn0_11 hr0_11 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1287 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1293) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295) (fg_km1_d1 hn hr1_11 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1316) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1295)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1310) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1303) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1310) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1293) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km4 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1293) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1293) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1293) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1293) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1293) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1309) (fg_km5 hn hn1_18 hr1_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1287 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1293)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1293) (fg_km2_d2 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277) (fg_km4 hn hn1_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1310) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1310) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1310) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1310) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1303) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1310) (fg_km6 hn hn0_14 hr0_14 hr1_18 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1262 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1309) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1303) (fg_km1_d1 hn hr1_14 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1310) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1303)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1309) (fg_km3 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229) (fg_km2_d2 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277) (fg_km3 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1229)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1309) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1281) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277) (fg_km4 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1309) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1309) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1220) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277) (fg_km4 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1309) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277) (fg_km4 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1277)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_1320 : FcLB (evalCNF [[10, 14], [11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 14 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1319

theorem s_Grid3x3_spk_p_1321 : FcLB (evalCNF [[9, 10], [10, 14], [11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 16 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1276 s_Grid3x3_spk_p_1320

theorem s_Grid3x3_spk_p_1322 : FcLB (evalCNF [[9, 10], [10, 14], [11, 12], [14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [7, 16, 18, 19]]) 17 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1321

theorem s_Grid3x3_spk_p_1323 : FcLB (evalCNF [[9, 10], [10, 14], [11, 12], [4, 15, 16], [6, 14, 18], [8, 17, 19], [12, 15, 17], [7, 16, 18, 19]]) 18 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1322

theorem s_Grid3x3_spk_p_1324 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1325 : FcLB (evalCNF [[13], [15, 17], [16, 19], [17, 19]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1324

theorem s_Grid3x3_spk_p_1326 : FcLB (evalCNF [[13, 14], [15, 17], [16, 19], [17, 19], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1325 s_Grid3x3_spk_p_555

theorem s_Grid3x3_spk_p_1327 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19], [10, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1326

theorem s_Grid3x3_spk_p_1328 : FcLB (evalCNF [[9, 10], [15, 17], [16, 19], [17, 19], [10, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1327

theorem s_Grid3x3_spk_p_1329 : FcLB (evalCNF [[10, 13], [15, 17], [16, 19], [17, 19], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1325 s_Grid3x3_spk_p_555

theorem s_Grid3x3_spk_p_1330 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19], [10, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1329

theorem s_Grid3x3_spk_p_1331 : FcLB (evalCNF [[6, 14], [15, 17], [16, 19], [17, 19], [10, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1330

theorem s_Grid3x3_spk_p_1332 : FcLB (evalCNF [[10], [15, 17], [16, 19], [17, 19], [13, 15, 16]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_555

theorem s_Grid3x3_spk_p_1333 : FcLB (evalCNF [[9, 10], [15, 17], [16, 19], [17, 19], [13, 15, 16]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1332

theorem s_Grid3x3_spk_p_1334 : FcLB (evalCNF [[14], [9, 10], [15, 17], [16, 19], [17, 19], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1333

theorem s_Grid3x3_spk_p_1335 : FcLB (evalCNF [[14], [15, 17], [16, 19], [17, 19], [13, 15, 16]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_555

theorem s_Grid3x3_spk_p_1336 : FcLB (evalCNF [[6, 14], [15, 17], [16, 19], [17, 19], [13, 15, 16]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1335

theorem s_Grid3x3_spk_p_1337 : FcLB (evalCNF [[10], [6, 14], [15, 17], [16, 19], [17, 19], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1336

theorem s_Grid3x3_spk_p_1338 : FcLB (evalCNF [[10], [14], [15, 17], [16, 19], [17, 19], [13, 15, 16]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1332

theorem s_Grid3x3_spk_p_1339 : FcLB (evalCNF [[6, 14], [9, 10], [15, 17], [16, 19], [17, 19], [10, 13, 14], [13, 15, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1328 s_Grid3x3_spk_p_1331 s_Grid3x3_spk_p_1334 s_Grid3x3_spk_p_1337 s_Grid3x3_spk_p_1338

theorem s_Grid3x3_spk_p_1340 : FcLB (evalCNF [[6, 14], [9, 10], [16, 19], [17, 19], [10, 13, 14], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1060

theorem s_Grid3x3_spk_p_1341 : FcLB (evalCNF [[6, 14], [9, 10], [16, 19], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16]]) 13 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1339 s_Grid3x3_spk_p_1340

theorem s_Grid3x3_spk_p_1342 : FcLB (evalCNF [[6, 14], [9, 10], [11, 12], [16, 19], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16]]) 14 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1341

theorem s_Grid3x3_spk_p_1343 : FcLB (evalCNF [[9, 10], [13, 15]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_38

theorem s_Grid3x3_spk_p_1344 : FcLB (evalCNF [[14], [9, 10], [13, 15]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1343

theorem s_Grid3x3_spk_p_1345 : FcLB (evalCNF [[6, 14], [9, 10], [13, 15], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_844 s_Grid3x3_spk_p_922 s_Grid3x3_spk_p_1344 s_Grid3x3_spk_p_928 s_Grid3x3_spk_p_929

theorem s_Grid3x3_spk_p_1346 : FcLB (evalCNF [[12], [6, 14], [9, 10], [13, 15], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1345

theorem s_Grid3x3_spk_p_1347 : FcLB (evalCNF [[6, 14], [9, 10], [12, 15], [13, 15], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1345

theorem s_Grid3x3_spk_p_1348 : FcLB (evalCNF [[6, 14], [9, 10], [11, 12], [12, 15], [13, 15], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1346 s_Grid3x3_spk_p_1347

theorem s_Grid3x3_spk_p_1349 : FcLB (evalCNF [[6, 14], [9, 10], [11, 12], [13, 15], [10, 13, 14], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1348

theorem s_Grid3x3_spk_p_1350 : FcLB (evalCNF [[17], [6, 14], [9, 10], [13, 15], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1345

theorem s_Grid3x3_spk_p_1351 : FcLB (evalCNF [[6, 14], [9, 10], [13, 15], [15, 17], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1345

theorem s_Grid3x3_spk_p_1352 : FcLB (evalCNF [[6, 14], [9, 10], [13, 15], [15, 17], [17, 19], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1350 s_Grid3x3_spk_p_1351

theorem s_Grid3x3_spk_p_1353 : FcLB (evalCNF [[6, 14], [9, 10], [13, 15], [17, 19], [10, 13, 14], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1352

theorem s_Grid3x3_spk_p_1354 : FcLB (evalCNF [[6, 14], [13, 15], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1355 : FcLB (evalCNF [[6, 14], [9, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_345

theorem s_Grid3x3_spk_p_1356 : FcLB (evalCNF [[13], [6, 14], [9, 10]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1355

theorem s_Grid3x3_spk_p_1357 : FcLB (evalCNF [[14], [13, 15]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_143

theorem s_Grid3x3_spk_p_1358 : FcLB (evalCNF [[6, 14], [13, 15]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1357

theorem s_Grid3x3_spk_p_1359 : FcLB (evalCNF [[10], [6, 14], [13, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1358

theorem s_Grid3x3_spk_p_1360 : FcLB (evalCNF [[10], [13], [6, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_967

theorem s_Grid3x3_spk_p_1361 : FcLB (evalCNF [[6, 14], [9, 10], [13, 15], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_828 s_Grid3x3_spk_p_1354 s_Grid3x3_spk_p_1356 s_Grid3x3_spk_p_1359 s_Grid3x3_spk_p_1360

theorem s_Grid3x3_spk_p_1362 : FcLB (evalCNF [[12], [6, 14], [9, 10], [13, 15], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1361

theorem s_Grid3x3_spk_p_1363 : FcLB (evalCNF [[6, 14], [9, 10], [11, 12], [13, 15], [10, 13, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1362

theorem s_Grid3x3_spk_p_1364 : FcLB (evalCNF [[17], [6, 14], [9, 10], [11, 12], [13, 15], [10, 13, 14]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1363

theorem s_Grid3x3_spk_p_1365 : FcLB (evalCNF [[19], [6, 14], [9, 10], [13, 15], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1361

theorem s_Grid3x3_spk_p_1366 : FcLB (evalCNF [[6, 14], [9, 10], [13, 15], [17, 19], [10, 13, 14]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1365

theorem s_Grid3x3_spk_p_1367 : FcLB (evalCNF [[12], [6, 14], [9, 10], [13, 15], [17, 19], [10, 13, 14]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1366

theorem s_Grid3x3_spk_p_1368 : FcLB (evalCNF [[6, 14], [13, 15], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1369 : FcLB (evalCNF [[6, 14], [13, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_836

theorem s_Grid3x3_spk_p_1370 : FcLB (evalCNF [[10], [6, 14], [13, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1369

theorem s_Grid3x3_spk_p_1371 : FcLB (evalCNF [[6, 14], [9, 10], [13, 15], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1368 s_Grid3x3_spk_p_24 s_Grid3x3_spk_p_1370 s_Grid3x3_spk_p_281 s_Grid3x3_spk_p_283

theorem s_Grid3x3_spk_p_1372 : FcLB (evalCNF [[12], [6, 14], [9, 10], [13, 15], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1371

theorem s_Grid3x3_spk_p_1373 : FcLB (evalCNF [[12], [17], [6, 14], [9, 10], [13, 15], [10, 13, 14]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1372

theorem s_Grid3x3_spk_p_1374 : FcLB (evalCNF [[6, 14], [9, 10], [11, 12], [13, 15], [17, 19], [10, 13, 14], [12, 15, 17]]) 13 :=
  cnf_f1_pair_cc (v1 := 19) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1349 s_Grid3x3_spk_p_1353 s_Grid3x3_spk_p_1364 s_Grid3x3_spk_p_1367 s_Grid3x3_spk_p_1373

theorem s_Grid3x3_spk_p_1375 : FcLB (evalCNF [[6, 14], [9, 10], [11, 12], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16]]) 14 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1374

theorem s_Grid3x3_spk_p_1376 : FcLB (evalCNF [[6, 14], [9, 10], [11, 12], [17, 19], [7, 16, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16]]) 16 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1342 s_Grid3x3_spk_p_1375

theorem s_Grid3x3_spk_p_1377 : FcLB (evalCNF [[6, 14], [9, 10], [11, 12], [17, 19], [7, 16, 19], [10, 13, 14], [12, 15, 17], [4, 13, 15, 16]]) 17 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1376

theorem s_Grid3x3_spk_p_1378 : FcLB (evalCNF [[6, 14], [9, 10], [11, 12], [7, 16, 19], [8, 17, 19], [10, 13, 14], [12, 15, 17], [4, 13, 15, 16]]) 18 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1377

theorem s_Grid3x3_spk_p_1379 : FcLB (evalCNF [[9, 10], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_309

theorem s_Grid3x3_spk_p_1380 : FcLB (evalCNF [[13, 15], [14, 18], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1381 : FcLB (evalCNF [[13, 15], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_282

theorem s_Grid3x3_spk_p_1382 : FcLB (evalCNF [[10], [13, 15], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1381

theorem s_Grid3x3_spk_p_1383 : FcLB (evalCNF [[9, 10], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_832

theorem s_Grid3x3_spk_p_1384 : FcLB (evalCNF [[13], [9, 10], [14, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1383

theorem s_Grid3x3_spk_p_1385 : FcLB (evalCNF [[10], [13], [14, 18]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_274

theorem s_Grid3x3_spk_p_1386 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1380 s_Grid3x3_spk_p_343 s_Grid3x3_spk_p_1382 s_Grid3x3_spk_p_1384 s_Grid3x3_spk_p_1385

theorem s_Grid3x3_spk_p_1387 : FcLB (evalCNF [[17], [9, 10], [13, 15], [14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1386

theorem s_Grid3x3_spk_p_1388 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [15, 17], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1386

theorem s_Grid3x3_spk_p_1389 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [15, 17], [17, 19], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1387 s_Grid3x3_spk_p_1388

theorem s_Grid3x3_spk_p_1390 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1389

theorem s_Grid3x3_spk_p_1391 : FcLB (evalCNF [[12], [9, 10], [13, 15], [14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1386

theorem s_Grid3x3_spk_p_1392 : FcLB (evalCNF [[9, 10], [12, 15], [13, 15], [14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1386

theorem s_Grid3x3_spk_p_1393 : FcLB (evalCNF [[9, 10], [11, 12], [12, 15], [13, 15], [14, 18], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1391 s_Grid3x3_spk_p_1392

theorem s_Grid3x3_spk_p_1394 : FcLB (evalCNF [[9, 10], [11, 12], [13, 15], [14, 18], [10, 13, 14], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1393

theorem s_Grid3x3_spk_p_1395 : FcLB (evalCNF [[17], [9, 10], [13, 15], [14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_851

theorem s_Grid3x3_spk_p_1396 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [17, 19], [10, 13, 14]]) 9 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1395

theorem s_Grid3x3_spk_p_1397 : FcLB (evalCNF [[12], [9, 10], [13, 15], [14, 18], [17, 19], [10, 13, 14]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1396

theorem s_Grid3x3_spk_p_1398 : FcLB (evalCNF [[11], [9, 10], [13, 15], [14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_851

theorem s_Grid3x3_spk_p_1399 : FcLB (evalCNF [[9, 10], [11, 12], [13, 15], [14, 18], [10, 13, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1398

theorem s_Grid3x3_spk_p_1400 : FcLB (evalCNF [[17], [9, 10], [11, 12], [13, 15], [14, 18], [10, 13, 14]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1399

theorem s_Grid3x3_spk_p_1401 : FcLB (evalCNF [[17], [9, 10], [13, 15], [14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_40

theorem s_Grid3x3_spk_p_1402 : FcLB (evalCNF [[12], [17], [9, 10], [13, 15], [14, 18], [10, 13, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1401

theorem s_Grid3x3_spk_p_1403 : FcLB (evalCNF [[9, 10], [11, 12], [13, 15], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17]]) 13 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 19) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1390 s_Grid3x3_spk_p_1394 s_Grid3x3_spk_p_1397 s_Grid3x3_spk_p_1400 s_Grid3x3_spk_p_1402

theorem s_Grid3x3_spk_p_1404 : FcLB (evalCNF [[9, 10], [11, 12], [13, 15], [14, 18], [17, 19], [7, 18, 19], [10, 13, 14], [12, 15, 17]]) 15 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1379 s_Grid3x3_spk_p_1403

theorem s_Grid3x3_spk_p_1405 : FcLB (evalCNF [[9, 10], [11, 12], [13, 15], [14, 18], [7, 18, 19], [8, 17, 19], [10, 13, 14], [12, 15, 17]]) 16 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1404

theorem s_Grid3x3_spk_p_1406 : FcLB (evalCNF [[9, 10], [11, 12], [13, 15], [6, 14, 18], [7, 18, 19], [8, 17, 19], [10, 13, 14], [12, 15, 17]]) 17 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1405

theorem s_Grid3x3_spk_p_1407 : FcLB (evalCNF [[9, 10], [11, 12], [4, 13, 15], [6, 14, 18], [7, 18, 19], [8, 17, 19], [10, 13, 14], [12, 15, 17]]) 18 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1406

theorem s_Grid3x3_spk_p_1408 : FcLB (evalCNF [[8, 19], [9, 10], [13, 15], [14, 18], [18, 19], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_285 s_Grid3x3_spk_p_286

theorem s_Grid3x3_spk_p_1409 : FcLB (evalCNF [[8, 19], [9, 10], [13, 15], [18, 19], [6, 14, 18], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1408

theorem s_Grid3x3_spk_p_1410 : FcLB (evalCNF [[6, 18], [8, 19]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_682

theorem s_Grid3x3_spk_p_1411 : FcLB (evalCNF [[16], [6, 18], [8, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1410

theorem s_Grid3x3_spk_p_1412 : FcLB (evalCNF [[6, 18], [8, 19], [15, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_871 s_Grid3x3_spk_p_857 s_Grid3x3_spk_p_1411 s_Grid3x3_spk_p_861 s_Grid3x3_spk_p_864

theorem s_Grid3x3_spk_p_1413 : FcLB (evalCNF [[6, 18], [8, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1412

theorem s_Grid3x3_spk_p_1414 : FcLB (evalCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1413

theorem s_Grid3x3_spk_p_1415 : FcLB (evalCNF [[8, 19], [9, 10], [10, 13], [13, 16], [16, 19]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1163 s_Grid3x3_spk_p_1164

theorem s_Grid3x3_spk_p_1416 : FcLB (evalCNF [[8, 19], [9, 10], [10, 13], [13, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1415

theorem s_Grid3x3_spk_p_1417 : FcLB (evalCNF [[8, 19], [9, 10], [13, 16], [10, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1416

theorem s_Grid3x3_spk_p_1418 : FcLB (evalCNF [[8, 19], [9, 10], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1417

theorem s_Grid3x3_spk_p_1419 : FcLB (evalCNF [[8, 19], [14, 18], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1420 : FcLB (evalCNF [[10], [8, 19], [14, 18], [18, 19]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1419

theorem s_Grid3x3_spk_p_1421 : FcLB (evalCNF [[8, 19], [10, 14], [14, 18], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1422 : FcLB (evalCNF [[8, 19], [9, 10], [10, 14], [14, 18], [18, 19]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1420 s_Grid3x3_spk_p_1421

theorem s_Grid3x3_spk_p_1423 : FcLB (evalCNF [[8, 19], [9, 10], [14, 18], [18, 19], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1422

theorem s_Grid3x3_spk_p_1424 : FcLB (evalCNF [[8, 19], [9, 10], [14, 18], [10, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1423

theorem s_Grid3x3_spk_p_1425 : FcLB (evalCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1424

theorem s_Grid3x3_spk_p_1426 : FcLB (evalCNF [[19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_951

theorem s_Grid3x3_spk_p_1427 : FcLB (evalCNF [[8, 19], [14, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1180

theorem s_Grid3x3_spk_p_1428 : FcLB (evalCNF [[16], [8, 19], [14, 18]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1427

theorem s_Grid3x3_spk_p_1429 : FcLB (evalCNF [[8, 19], [13, 16], [14, 18], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_870 s_Grid3x3_spk_p_856 s_Grid3x3_spk_p_873 s_Grid3x3_spk_p_1428 s_Grid3x3_spk_p_878

theorem s_Grid3x3_spk_p_1430 : FcLB (evalCNF [[8, 19], [13, 16], [6, 14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1429

theorem s_Grid3x3_spk_p_1431 : FcLB (evalCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1430

theorem s_Grid3x3_spk_p_1432 : FcLB (evalCNF [[10], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1431

theorem s_Grid3x3_spk_p_1433 : FcLB (evalCNF [[8, 19], [9, 10], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_581

theorem s_Grid3x3_spk_p_1434 : FcLB (evalCNF [[8, 19], [9, 10], [13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_905

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_1435 : FcLB (evalCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_6 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 6 false = [[8, 19], [9, 10], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_6 : isNormCNF [[8, 19], [9, 10], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_6 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 6 true = [[8, 19], [9, 10], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_6 : isNormCNF [[8, 19], [9, 10], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 8 false = [[19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_8 : isNormCNF [[19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_8 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 8 true = [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 9 false = [[10], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[10], [8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 9 true = [[8, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hr0_10 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 10 false = [[9], [8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[9], [8, 19], [13, 14], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 10 true = [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[8, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 13 false = [[8, 19], [9, 10], [10, 14], [15, 16], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[8, 19], [9, 10], [10, 14], [15, 16], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 13 true = [[8, 19], [9, 10], [6, 14, 18], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[8, 19], [9, 10], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 14 false = [[6, 18], [8, 19], [9, 10], [10, 13], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_14 : isNormCNF [[6, 18], [8, 19], [9, 10], [10, 13], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_14 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 14 true = [[8, 19], [9, 10], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[8, 19], [9, 10], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 15 false = [[8, 19], [9, 10], [13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[8, 19], [9, 10], [13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 15 true = [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 16 false = [[8, 19], [9, 10], [13, 15], [18, 19], [6, 14, 18], [10, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[8, 19], [9, 10], [13, 15], [18, 19], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 16 true = [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr0_18 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 18 false = [[6, 14], [8, 19], [9, 10], [16, 19], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[6, 14], [8, 19], [9, 10], [16, 19], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 18 true = [[8, 19], [9, 10], [10, 13, 14], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 19], [9, 10], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 19 false = [[8], [9, 10], [16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[8], [9, 10], [16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 19 true = [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 10, 13, 14, 15, 16, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1418) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1418)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1418) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1418)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1418) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1418)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1418) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d2 hn hn1_15 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d2 hn hn0_15 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1418) (fg_km1_d2 hn hn1_15 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1418)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1418) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1418)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d2 hn hn0_18 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1418) (fg_km4 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1433) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1418) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1418)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1426) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1426) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1426) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1426) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1426) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1426) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1426) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1426) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1426) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1426) (fg_km6 hn hn0_8 hr0_8 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_932 rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_979) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_Grid3x3_spk_p_979)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km6 hn hn0_9 hr0_9 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1414 rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980) (fg_km1_d1 hn hr1_9 rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1432) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980) (fg_km1_d2 hn hn1_19 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_980)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1434) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1425) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1434) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1425)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409) (fg_km4 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km1_d2 hn hn1_19 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_986) (fg_km2_d2 hn hn1_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km5 hn hn1_19 hr1_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1414 rfl (le_of_ble rfl) s_Grid3x3_spk_p_986)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1434) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1425) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1434) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km4 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km3 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_869)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1434) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1425)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km3 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km3 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_883)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409) (fg_km1_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1434) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1434) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1425)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1434) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1434) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1425) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1425)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1409)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_978) (fg_km3 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_966)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_1436 : FcLB (evalCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [7, 16, 18, 19]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1435

theorem s_Grid3x3_spk_p_1437 : FcLB (evalCNF [[8, 19], [9, 10], [6, 14, 18], [10, 13, 14], [4, 13, 15, 16], [7, 16, 18, 19]]) 15 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1436

theorem s_Grid3x3_spk_p_1438 : FcLB (evalCNF [[9, 10], [6, 14, 18], [8, 17, 19], [10, 13, 14], [4, 13, 15, 16], [7, 16, 18, 19]]) 16 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1437

theorem s_Grid3x3_spk_p_1439 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  have hn : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 false = [[14], [15], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[14], [15], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 true = [[14, 18], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_13 : isNormCNF [[14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 false = [[13], [18], [15, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [15, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 true = [[13, 15], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_14 : isNormCNF [[13, 15], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 false = [[13], [17], [14, 18], [18, 19]] := rfl
  have hn0_15 : isNormCNF [[13], [17], [14, 18], [18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 true = [[13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_15 : isNormCNF [[13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 false = [[15], [19], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[15], [19], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 true = [[13, 14], [13, 15], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[13, 14], [13, 15], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 false = [[14], [19], [13, 15], [15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [13, 15], [15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 true = [[13, 14], [13, 15], [15, 17], [17, 19]] := rfl
  have hr0_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 false = [[17], [18], [13, 14], [13, 15]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [13, 14], [13, 15]] = true := rfl
  have hr1_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 true = [[13, 14], [13, 15], [14, 18], [15, 17]] := rfl
  have hn1_19 : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17]] = true := rfl
  cnf_first_gate (vs := [13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_571 rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_163 rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_169 rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_166 rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_571 rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_163 rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_169 rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_166 rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_160 rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_163 rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_166 rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_163 rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_152)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_166 rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_169 rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_166 rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_153)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_1440 : FcLB (evalCNF [[13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1439

theorem s_Grid3x3_spk_p_1441 : FcLB (evalCNF [[13, 14], [15, 17], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1440

theorem s_Grid3x3_spk_p_1442 : FcLB (evalCNF [[15], [13, 14], [14, 18], [16, 18]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_629

theorem s_Grid3x3_spk_p_1443 : FcLB (evalCNF [[13, 14], [14, 18], [15, 17], [16, 18], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1442 s_Grid3x3_spk_p_544

theorem s_Grid3x3_spk_p_1444 : FcLB (evalCNF [[15, 17], [16, 18], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1445 : FcLB (evalCNF [[15, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_103

theorem s_Grid3x3_spk_p_1446 : FcLB (evalCNF [[16], [15, 17]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1445

theorem s_Grid3x3_spk_p_1447 : FcLB (evalCNF [[15, 17], [16, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1446

theorem s_Grid3x3_spk_p_1448 : FcLB (evalCNF [[13], [15, 17], [16, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1447

theorem s_Grid3x3_spk_p_1449 : FcLB (evalCNF [[13, 14]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_57

theorem s_Grid3x3_spk_p_1450 : FcLB (evalCNF [[16], [13, 14]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1449

theorem s_Grid3x3_spk_p_1451 : FcLB (evalCNF [[13, 14], [16, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1450

theorem s_Grid3x3_spk_p_1452 : FcLB (evalCNF [[15], [13, 14], [16, 18]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1451

theorem s_Grid3x3_spk_p_1453 : FcLB (evalCNF [[16, 18]]) 1 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_62

theorem s_Grid3x3_spk_p_1454 : FcLB (evalCNF [[15], [16, 18]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1453

theorem s_Grid3x3_spk_p_1455 : FcLB (evalCNF [[13], [15], [16, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1454

theorem s_Grid3x3_spk_p_1456 : FcLB (evalCNF [[13, 14], [15, 17], [16, 18], [13, 15, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1444 s_Grid3x3_spk_p_916 s_Grid3x3_spk_p_1448 s_Grid3x3_spk_p_1452 s_Grid3x3_spk_p_1455

theorem s_Grid3x3_spk_p_1457 : FcLB (evalCNF [[13, 14], [15, 17], [16, 18], [6, 14, 18], [13, 15, 16]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1443 s_Grid3x3_spk_p_1456

theorem s_Grid3x3_spk_p_1458 : FcLB (evalCNF [[13, 14], [15, 17], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1457

theorem s_Grid3x3_spk_p_1459 : FcLB (evalCNF [[13, 14], [15, 17], [6, 14, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1441 s_Grid3x3_spk_p_1458

theorem s_Grid3x3_spk_p_1460 : FcLB (evalCNF [[13, 14], [15, 17], [6, 14, 18], [8, 17, 19], [16, 18, 19], [4, 13, 15, 16]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1459

theorem s_Grid3x3_spk_p_1461 : FcLB (evalCNF [[13, 14], [15, 17], [6, 14, 18], [8, 17, 19], [4, 13, 15, 16], [7, 16, 18, 19]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1460

theorem s_Grid3x3_spk_p_1462 : FcLB (evalCNF [[15, 17], [6, 14, 18], [8, 17, 19], [10, 13, 14], [4, 13, 15, 16], [7, 16, 18, 19]]) 15 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1461

theorem s_Grid3x3_spk_p_1463 : FcLB (evalCNF [[9, 10], [15, 17], [6, 14, 18], [8, 17, 19], [10, 13, 14], [4, 13, 15, 16], [7, 16, 18, 19]]) 16 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1462

theorem s_Grid3x3_spk_p_1464 : FcLB (evalCNF [[11], [9, 10], [15, 17], [6, 14, 18], [8, 17, 19], [10, 13, 14], [4, 13, 15, 16], [7, 16, 18, 19]]) 17 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1463

theorem s_Grid3x3_spk_p_1465 : FcLB (evalCNF [[9, 10], [15, 17], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_616

theorem s_Grid3x3_spk_p_1466 : FcLB (evalCNF [[6, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1264

theorem s_Grid3x3_spk_p_1467 : FcLB (evalCNF [[16], [6, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1466

theorem s_Grid3x3_spk_p_1468 : FcLB (evalCNF [[6, 18], [13, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_676 s_Grid3x3_spk_p_675 s_Grid3x3_spk_p_707 s_Grid3x3_spk_p_1467 s_Grid3x3_spk_p_699

theorem s_Grid3x3_spk_p_1469 : FcLB (evalCNF [[10], [6, 18], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1468

theorem s_Grid3x3_spk_p_1470 : FcLB (evalCNF [[6, 18], [10, 13], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1468

theorem s_Grid3x3_spk_p_1471 : FcLB (evalCNF [[6, 18], [9, 10], [10, 13], [13, 16], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1469 s_Grid3x3_spk_p_1470

theorem s_Grid3x3_spk_p_1472 : FcLB (evalCNF [[6, 18], [9, 10], [10, 13], [17, 19], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1471

theorem s_Grid3x3_spk_p_1473 : FcLB (evalCNF [[9, 10], [10, 14], [15, 16], [17, 19], [6, 14, 18], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_452

theorem s_Grid3x3_spk_p_1474 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_852 s_Grid3x3_spk_p_853

theorem s_Grid3x3_spk_p_1475 : FcLB (evalCNF [[9, 10], [13, 15], [17, 19], [18, 19], [6, 14, 18], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1474

theorem s_Grid3x3_spk_p_1476 : FcLB (evalCNF [[6, 14], [9, 10], [16, 19], [17, 19], [10, 13, 14], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1153

theorem s_Grid3x3_spk_p_1477 : FcLB (evalCNF [[9, 10], [13, 15], [6, 14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1345

theorem s_Grid3x3_spk_p_1478 : FcLB (evalCNF [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1477

theorem s_Grid3x3_spk_p_1479 : FcLB (evalCNF [[17], [9, 10], [16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_919

theorem s_Grid3x3_spk_p_1480 : FcLB (evalCNF [[9, 10], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1167

theorem s_Grid3x3_spk_p_1481 : FcLB (evalCNF [[17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1108

theorem s_Grid3x3_spk_p_1482 : FcLB (evalCNF [[13, 14], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_892

theorem s_Grid3x3_spk_p_1483 : FcLB (evalCNF [[9], [13, 14], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1482

theorem s_Grid3x3_spk_p_1484 : FcLB (evalCNF [[13, 16], [17, 19], [6, 14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1089

theorem s_Grid3x3_spk_p_1485 : FcLB (evalCNF [[17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1484

theorem s_Grid3x3_spk_p_1486 : FcLB (evalCNF [[10], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1485

theorem s_Grid3x3_spk_p_1487 : FcLB (evalCNF [[10], [13, 16]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_63

theorem s_Grid3x3_spk_p_1488 : FcLB (evalCNF [[9, 10], [13, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1487

theorem s_Grid3x3_spk_p_1489 : FcLB (evalCNF [[14], [9, 10], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1488

theorem s_Grid3x3_spk_p_1490 : FcLB (evalCNF [[9, 10], [13, 16], [14, 18], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_843 s_Grid3x3_spk_p_921 s_Grid3x3_spk_p_846 s_Grid3x3_spk_p_1489 s_Grid3x3_spk_p_850

theorem s_Grid3x3_spk_p_1491 : FcLB (evalCNF [[9, 10], [14, 18], [10, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1490

theorem s_Grid3x3_spk_p_1492 : FcLB (evalCNF [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1491

theorem s_Grid3x3_spk_p_1493 : FcLB (evalCNF [[19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1492

theorem s_Grid3x3_spk_p_1494 : FcLB (evalCNF [[9, 10], [14, 18], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_581

theorem s_Grid3x3_spk_p_1495 : FcLB (evalCNF [[14, 18], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_229

theorem s_Grid3x3_spk_p_1496 : FcLB (evalCNF [[17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1495

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_1497 : FcLB (evalCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_6 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 6 false = [[9, 10], [14, 18], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_6 : isNormCNF [[9, 10], [14, 18], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_6 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 6 true = [[9, 10], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 9 false = [[10], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[10], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 9 true = [[17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 10 false = [[9], [13, 14], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[9], [13, 14], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 10 true = [[17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 13 false = [[9, 10], [10, 14], [15, 16], [17, 19], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[9, 10], [10, 14], [15, 16], [17, 19], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 13 true = [[9, 10], [17, 19], [6, 14, 18], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [17, 19], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 14 false = [[6, 18], [9, 10], [10, 13], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_14 : isNormCNF [[6, 18], [9, 10], [10, 13], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 14 true = [[9, 10], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 15 false = [[9, 10], [13, 16], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[9, 10], [13, 16], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 15 true = [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 16 false = [[9, 10], [13, 15], [17, 19], [18, 19], [6, 14, 18], [10, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[9, 10], [13, 15], [17, 19], [18, 19], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 16 true = [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 17 false = [[19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 17 true = [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hr0_18 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 18 false = [[6, 14], [9, 10], [16, 19], [17, 19], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[6, 14], [9, 10], [16, 19], [17, 19], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 18 true = [[9, 10], [17, 19], [10, 13, 14], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [17, 19], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 19 false = [[17], [9, 10], [16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [9, 10], [16, 18], [6, 14, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 19 true = [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[9, 10], [6, 14, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [6, 9, 10, 13, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1486) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1481) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1486) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1494) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1494) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1480) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1480)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1494) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1480)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1494) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km2_d2 hn hn0_6 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172) (fg_km2_d2 hn hn1_6 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km2_d2 hn hn1_6 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1494) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1480)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km2_d2 hn hn0_6 hr0_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915) (fg_km2_d2 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km2_d2 hn hn1_6 hr1_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1494) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1494) (fg_km1_d2 hn hn0_18 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1480) (fg_km4 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1494) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1494) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1480) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1480)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1486) (fg_km6 hn hn0_9 hr0_9 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1496 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1483) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1481) (fg_km1_d1 hn hr1_9 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1481)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1486) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1481)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1486) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1481)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1486) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1481)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1486) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1486) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1481) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1486) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1486) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1481) (fg_km1_d2 hn hn1_19 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1481)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1483) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1483) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1483) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475) (fg_km4 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1483) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1483) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1476) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1479) (fg_km1_d2 hn hn1_19 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1483) (fg_km2_d2 hn hn1_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1479) (fg_km6 hn hn1_10 hr1_10 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1478 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1479)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1476) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1479) (fg_km3 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1473)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1476) (fg_km3 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1479) (fg_km3 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1472)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km1_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1476) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1479) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1475)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1493) (fg_km6 hn hn0_17 hr0_17 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1478 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1479) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_915) (fg_km1_d1 hn hr1_17 rfl (le_of_ble rfl) s_Grid3x3_spk_p_915)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1479) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1476) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1479) (fg_km3 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1476)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_1498 : FcLB (evalCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 15 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1465 s_Grid3x3_spk_p_1497

theorem s_Grid3x3_spk_p_1499 : FcLB (evalCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [12, 15, 17], [16, 18, 19], [4, 13, 15, 16]]) 16 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1498

end FcKernel.Certs
