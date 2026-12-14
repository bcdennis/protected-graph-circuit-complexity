import FcKernel.Certs.Grid3x3_v0_p_c1

namespace FcKernel.Certs

theorem cert_Grid3x3_v0_p : FcLB (evalCNF [[0, 8, 9], [1, 8, 10], [2, 11, 12], [5, 12, 16], [7, 15, 17], [4, 10, 13, 15], [6, 14, 16, 17], [3, 9, 11, 13, 14]]) 23 :=
  s_Grid3x3_v0_p_255

end FcKernel.Certs
