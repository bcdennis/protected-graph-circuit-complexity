import FcKernel.Certs.COVER_K33_c1

namespace FcKernel.Certs

theorem cert_COVER_K33 : FcLB (evalCNF [[0, 1, 2], [0, 3, 6], [1, 4, 7], [2, 5, 8], [3, 4, 5], [6, 7, 8]]) 13 :=
  s_COVER_K33_323

end FcKernel.Certs
