import TmUp

/-!
  Find three reliable low residues whose differences alternate.
  The search itself is not trusted: each triple is checked by the kernel.
-/

namespace TM

def res (R z v i : Nat) := (z+i*v)%R
def dlow (R b z v i : Nat) := diff b (res R z v i)

def good3 (R b z v h i j k : Nat) : Prop :=
  i<j ∧ j<k ∧ k≤h ∧ res R z v i+b<R ∧ res R z v j+b<R ∧ res R z v k+b<R ∧
  dlow R b z v i ≠ dlow R b z v j ∧ dlow R b z v j ≠ dlow R b z v k

instance (R b z v h i j k : Nat) : Decidable (good3 R b z v h i j k) := by
  unfold good3
  infer_instance

def seek (b v z : Nat) (pred : Bool → Bool) : Nat → Nat → Nat
  | 0, n => n
  | m+1, n =>
    if res 256 z v n+b<256 && pred (dlow 256 b z v n)
    then n else seek b v z pred m (n+1)

def ii (b v z : Nat) := seek b v z (fun _ => true) 14 0
def jj (b v z : Nat) := seek b v z
  (fun t => t != dlow 256 b z v (ii b v z)) 14 (ii b v z+1)
def kk (b v z : Nat) := seek b v z
  (fun t => t != dlow 256 b z v (jj b v z)) 14 (jj b v z+1)

def TripleTable (b v h : Nat) : Prop :=
  ∀ z : Fin 256, good3 256 b z.val v h (ii b v z.val) (jj b v z.val) (kk b v z.val)

instance (b v h : Nat) : Decidable (TripleTable b v h) := by
  unfold TripleTable
  infer_instance

set_option maxHeartbeats 4000000 in
theorem table11 : TripleTable 11 221 13 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem table13a : TripleTable 13 13 7 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem table13b : TripleTable 13 141 7 := by decide +kernel

end TM
