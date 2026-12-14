import FcKernel.Certs.Q3_anti_p_c1

namespace FcKernel.Certs

theorem cert_Q3_anti_p : FcLB (evalCNF [[0, 8, 9], [1, 10, 11], [6, 13, 16], [7, 14, 17], [2, 8, 12, 13], [3, 10, 12, 14], [4, 9, 15, 16], [5, 11, 15, 17]]) 23 :=
  s_Q3_anti_p_298

end FcKernel.Certs
