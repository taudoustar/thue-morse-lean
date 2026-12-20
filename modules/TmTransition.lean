import TmMachine

namespace TM.Finite

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem transition : ∀ s : Fin 69, ∀ b : Fin 2, ∀ c : Fin 24, ∀ w : Fin 32,
    traceStep s.val b.val c.val w.val := by
  decide +kernel

end TM.Finite
