import FcKernel.Certs.W5_spk_p_c5

namespace FcKernel.Certs

theorem cert_W5_spk_p : FcLB (evalCNF [[1, 6, 14], [2, 6, 7, 8], [3, 8, 9, 10], [4, 10, 11, 12], [5, 12, 13, 14], [0, 7, 9, 11, 13]]) 20 :=
  s_W5_spk_p_1261

end FcKernel.Certs
