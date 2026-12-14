import FcKernel.Certs.COVER_Grid3x3_c2

namespace FcKernel.Certs

theorem cert_COVER_Grid3x3 : FcLB (evalCNF [[0, 1], [2, 4], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [4, 7, 9], [8, 10, 11], [3, 5, 7, 8]]) 17 :=
  s_COVER_Grid3x3_654

end FcKernel.Certs
