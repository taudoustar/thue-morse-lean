import TmDigit

/-! Parallel exact verification of all starts in two consecutive blocks.
    The kernel can use its natural-number bit operations on the whole word. -/

namespace TM

def ones (m : Nat) : Nat := (1 <<< m)-1

theorem ones_bit (m i : Nat) : (ones m).testBit i = decide (i<m) := by
  rw [ones,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

def bits : Nat → Nat
  | 0 => 0
  | n+1 =>
    let w := bits n
    w ||| ((w ^^^ ones (2^n)) <<< (2^n))

theorem top_bit {x B : Nat} (p : Pow2 B) (l : B≤x) (h : x<2*B) :
    t x = !(t (x-B)) := by
  have e := t_block p (show x-B<B by omega) 1
  rw [Nat.mul_one,Nat.sub_add_cancel l,show t 1 = true by decide +kernel,Bool.xor_true] at e
  exact e

theorem packed (k x : Nat) :
    (bits k).testBit x = (t x && decide (x<2^k)) := by
  induction k generalizing x with
  | zero =>
    by_cases e : x=0
    · subst x; decide +kernel
    · have h : ¬x<2^0 := by omega
      simp [bits,h]
  | succ k ih =>
    rw [bits]
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_xor,ones_bit,ih,ih,Nat.pow_succ]
    by_cases l : x<2^k
    · simp [l,show ¬x≥2^k by omega,show x<2^k*2 by omega]
    by_cases h : x<2^k*2
    · have e := top_bit (x:=x) (B:=2^k) ⟨k,rfl⟩ (by omega) (by omega)
      simp [l,h,show x≥2^k by omega,show x-2^k<2^k by omega,e]
    · simp [l,h,show ¬ x-2^k<2^k by omega]

def gaps (m d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => gaps m d n ||| (m ^^^ (m >>> ((n+1)*d)))

theorem gaps_zero {m d x n : Nat} (same : ∀ i, i≤n →
    m.testBit (x+i*d) = m.testBit x) : (gaps m d n).testBit x = false := by
  induction n with
  | zero => simp [gaps]
  | succ n ih =>
    have e := ih (fun i h => same i (by omega))
    rw [gaps,Nat.testBit_or,e,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm _ x,
        same _ (Nat.le_refl _),Bool.xor_self]
    rfl

def rises (k d n : Nat) : Bool :=
  let mask := ones (2*(2^k))
  gaps (bits (k+2)) d n &&& mask == mask

theorem finite_block {k d x n : Nat} (span : n*d<2^k) (small : x<2*2^k)
    (r : rises k d n = true) : ¬Run d x (n+1) := by
  intro run
  have he : (gaps (bits (k+2)) d n &&& ones (2*2^k)) = ones (2*2^k) :=
    by simpa [rises] using r
  have b := congrArg (fun w : Nat => w.testBit x) he
  dsimp only at b
  rw [Nat.testBit_and,ones_bit,decide_eq_true small,Bool.and_true] at b
  have same : ∀ i, i≤n →
      (bits (k+2)).testBit (x+i*d) = (bits (k+2)).testBit x := by
    intro i hi
    have u := Nat.mul_le_mul_right d hi
    have l : x+i*d<2^(k+2) := by rw [Nat.pow_succ,Nat.pow_succ]; omega
    rw [packed,packed,decide_eq_true l,decide_eq_true (show x<2^(k+2) by omega),
        run _ (by omega)]
  rw [gaps_zero same] at b
  exact Bool.false_ne_true b

theorem diff_split {U r : Nat} (p : Pow2 U) (hr : r<U)
    (y i : Nat) (hi : i<U) :
    diff i (r+U*y) = if r+i<U then diff i r
      else (t r ^^ t (r+i-U) ^^ diff 1 y) := by
  unfold diff
  rw [t_block p hr]
  split
  · next h =>
    rw [show r+U*y+i=r+i+U*y by omega,t_block p h,xor_cancel]
  · next h =>
    rw [show r+U*y+i=r+i-U+U*(y+1) by rw [Nat.mul_succ]; omega,
        t_block p (by omega : r+i-U<U)]
    cases t r <;> cases t (r+i-U) <;> cases t y <;> cases t (y+1) <;> rfl

theorem two_blocks {U : Nat} (p : Pow2 U) (x : Nat) :
    ∃ z, z<2*U ∧ ∀ i, i<U → diff i z=diff i x := by
  have h : ∃ w, w<2 ∧ diff 1 w=diff 1 (x/U) := by
    cases diff 1 (x/U)
    · exact ⟨1,by decide,by decide +kernel⟩
    · exact ⟨0,by decide,by decide +kernel⟩
  obtain ⟨w,hw,he⟩ := h
  have hr := Nat.mod_lt x p.pos
  refine ⟨x%U+U*w,by rw [Nat.mul_comm 2 U]; exact two_digits_lt hr hw,?_⟩
  intro i hi
  have e := diff_split p hr (x/U) i hi
  rw [Nat.mod_add_div] at e
  rw [diff_split p hr w i hi,e,he]

theorem all_bound {k d n : Nat} (span : n*d<2^k) (r : rises k d n = true) :
    ∀ x, ¬Run d x (n+1) := by
  intro x run
  obtain ⟨z,hz,he⟩ := two_blocks (U:=2^k) ⟨k,rfl⟩ x
  apply finite_block span hz r
  intro i hi
  have ub := Nat.mul_le_mul_right d (Nat.le_of_lt_succ hi)
  have e := he (i*d) (by omega)
  unfold diff at e
  rw [run i hi,Bool.xor_self] at e
  revert e
  cases t z <;> cases t (z+i*d) <;> decide

end TM
