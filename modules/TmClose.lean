import TmBoundary

/-!
  For 22, 38 and 70 we can bypass high-word enumeration entirely.
  The low differences always alternate twice inside a short interval.
-/

namespace TM

def CloseTable (R b v M : Nat) : Prop :=
  ∀ z : Fin R, ∃ i : Fin 8, ∃ j k : Fin (M-1),
    good3 R b z.val v 9 i.val (i.val+j.val+1) (i.val+k.val+2)

instance (R b v M : Nat) : Decidable (CloseTable R b v M) := by
  unfold CloseTable
  infer_instance

set_option maxHeartbeats 4000000 in
theorem close22 : CloseTable 64 3 15 2 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem close38 : CloseTable 64 7 51 4 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem close70 : CloseTable 128 7 19 4 := by decide +kernel

end TM
