import FcKernel.Certs.W4_rim_p_c2

namespace FcKernel.Certs

theorem cert_W4_rim_p : FcLB (evalCNF [[1, 5, 9], [4, 8, 11], [2, 6, 9, 10], [3, 7, 10, 11], [0, 5, 6, 7, 8]]) 16 :=
  s_W4_rim_p_650

end FcKernel.Certs
