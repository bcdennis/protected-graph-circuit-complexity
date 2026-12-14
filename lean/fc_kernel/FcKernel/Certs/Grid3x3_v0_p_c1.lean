import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_v0_p_c0

namespace FcKernel.Certs

theorem s_Grid3x3_v0_p_250 : FcLB (evalCNF [[8, 9], [11, 12], [1, 8, 10], [5, 12, 16], [7, 15, 17], [10, 13, 15], [14, 16, 17], [9, 11, 13, 14]]) 18 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v0_p_106 s_Grid3x3_v0_p_249

theorem s_Grid3x3_v0_p_251 : FcLB (evalCNF [[8, 9], [11, 12], [1, 8, 10], [5, 12, 16], [7, 15, 17], [10, 13, 15], [14, 16, 17], [3, 9, 11, 13, 14]]) 19 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v0_p_250

theorem s_Grid3x3_v0_p_252 : FcLB (evalCNF [[8, 9], [11, 12], [1, 8, 10], [5, 12, 16], [7, 15, 17], [14, 16, 17], [4, 10, 13, 15], [3, 9, 11, 13, 14]]) 20 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v0_p_251

theorem s_Grid3x3_v0_p_253 : FcLB (evalCNF [[8, 9], [11, 12], [1, 8, 10], [5, 12, 16], [7, 15, 17], [4, 10, 13, 15], [6, 14, 16, 17], [3, 9, 11, 13, 14]]) 21 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v0_p_252

theorem s_Grid3x3_v0_p_254 : FcLB (evalCNF [[8, 9], [1, 8, 10], [2, 11, 12], [5, 12, 16], [7, 15, 17], [4, 10, 13, 15], [6, 14, 16, 17], [3, 9, 11, 13, 14]]) 22 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v0_p_253

theorem s_Grid3x3_v0_p_255 : FcLB (evalCNF [[0, 8, 9], [1, 8, 10], [2, 11, 12], [5, 12, 16], [7, 15, 17], [4, 10, 13, 15], [6, 14, 16, 17], [3, 9, 11, 13, 14]]) 23 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v0_p_254

end FcKernel.Certs
