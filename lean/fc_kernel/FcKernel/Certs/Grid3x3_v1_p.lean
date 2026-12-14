import FcKernel.Certs.Grid3x3_v1_p_c1

namespace FcKernel.Certs

theorem cert_Grid3x3_v1_p : FcLB (evalCNF [[0, 8], [1, 9], [5, 11, 15], [7, 14, 16], [2, 8, 10, 11], [3, 10, 12, 13], [4, 9, 12, 14], [6, 13, 15, 16]]) 21 :=
  s_Grid3x3_v1_p_279

end FcKernel.Certs
