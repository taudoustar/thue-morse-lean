import TmSmall
import TmAllLarge

/-!
 Joshi & Rust, arXiv:2501.05830v2, §3.2.1, Question 3.7.

 t is the actual binary digit parity (TmBasic.t_zero, t_even and t_odd).
 d is the difference, n the number of terms, and x any nonnegative start.
 The formulation below defines the maximum through attainment and an
 upper bound over all starts and lengths. No finite sampling assumption.
-/

namespace TM

def OddFiber (n d : Nat) : Prop := d%2=1 ∧ Exact d n

def Greatest (n d : Nat) : Prop :=
  OddFiber n d ∧ ∀ r, OddFiber n r → r≤d

theorem fiber_definition (n d : Nat) :
    OddFiber n d ↔ d%2=1 ∧
      (∃ x : Nat, ∀ i, i<n → t (x+i*d) = t x) ∧
      (∀ x L : Nat, (∀ i, i<L → t (x+i*d) = t x) → L≤n) := by
  unfold OddFiber
  rw [exact_iff]
  rfl

theorem absent_iff (n : Nat) (pos : 0<n) :
    (¬ ∃ d, OddFiber n d) ↔ n=1 ∨ n=3 := by
  constructor
  · intro absent
    have small : n<6 := by
      apply Nat.lt_of_not_ge
      intro ge
      obtain ⟨d,_,od,ex⟩ := every_large ge 0
      exact absent ⟨d,od,ex⟩
    have no : ∀ d, d%2=1 → ¬ShortList d n := fun d od h =>
      absent ⟨d,od,(small_iff od small).mpr h⟩
    have h1 := no 1 (by decide)
    have h2 := no 11 (by decide)
    have h3 := no 19 (by decide)
    unfold ShortList at h1 h2 h3
    omega
  · rintro h ⟨d,od,ex⟩
    have short := (small_iff od (by omega : n<6)).mp ex
    unfold ShortList at short
    omega

theorem infinite_iff (n : Nat) :
    (∀ B : Nat, ∃ d : Nat, B<d ∧ OddFiber n d) ↔ 6≤n := by
  constructor
  · intro h
    obtain ⟨d,big,od,ex⟩ := h 35
    apply Nat.le_of_not_lt
    intro lt
    have list := (small_iff od lt).mp ex
    unfold ShortList at list
    omega
  · exact every_large

theorem greatest_iff (n d : Nat) :
    Greatest n d ↔ (n=2 ∧ d=1) ∨ (n=4 ∧ d=35) ∨ (n=5 ∧ d=29) := by
  constructor
  · rintro ⟨⟨od,ex⟩,mx⟩
    have small : n<6 := by
      apply Nat.lt_of_not_ge
      intro ge
      obtain ⟨r,lt,mem⟩ := (infinite_iff n).mpr ge d
      exact Nat.not_le_of_lt lt (mx r mem)
    have list := (small_iff od small).mp ex
    have top : ∀ r, r%2=1 → ShortList r n → r≤d :=
      fun r odd l => mx r ⟨odd,(small_iff odd small).mpr l⟩
    have h4 := top 35 (by decide)
    have h5 := top 29 (by decide)
    unfold ShortList at list h4 h5
    omega
  · intro h
    have small : n<6 := by omega
    have od : d%2=1 := by omega
    refine ⟨⟨od,(small_iff od small).mpr ?_⟩,?_⟩
    · unfold ShortList; omega
    · rintro r ⟨odd,ex⟩
      have l := (small_iff odd small).mp ex
      unfold ShortList at l
      omega

theorem full_range (n : Nat) (pos : 0<n) :
    (∃ d, 0<d ∧ Exact d n) ↔ n≠1 ∧ n≠3 := by
  constructor
  · rintro ⟨d,hd,ex⟩
    obtain ⟨r,od,er⟩ := reduce_odd hd ex
    have no : ¬(n=1 ∨ n=3) := fun h => (absent_iff n pos).mpr h ⟨r,od,er⟩
    omega
  · intro h
    have yes : ∃ d, OddFiber n d := by
      apply Classical.byContradiction
      intro a
      have := (absent_iff n pos).mp a
      omega
    obtain ⟨d,od,ex⟩ := yes
    exact ⟨d,by omega,ex⟩

/-- The three parts of Question 3.7, including the exact greatest values. -/
theorem JoshiRust (n : Nat) (pos : 0<n) :
    ((¬ ∃ d, OddFiber n d) ↔ n=1 ∨ n=3) ∧
    ((∀ bound, ∃ d, bound<d ∧ OddFiber n d) ↔ 6≤n) ∧
    (∀ d, Greatest n d ↔ (n=2 ∧ d=1) ∨ (n=4 ∧ d=35) ∨ (n=5 ∧ d=29)) :=
  ⟨absent_iff n pos,infinite_iff n,greatest_iff n⟩

#print axioms fiber_definition
#print axioms JoshiRust
#print axioms small_iff
#print axioms full_range

end TM
