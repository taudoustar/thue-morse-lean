import TmSix
import TmBits

namespace TM

def shortValue (d : Nat) : Nat :=
  if d=1 then 2 else if d=11 ∨ d=13 ∨ d=35 then 4
  else if d=19 ∨ d=29 then 5 else 6

/-- Starts for d=1,3,...,63 in ten-bit fields, least significant first. -/
def shortStart (m : Nat) : Nat :=
  (0x630c8090380a0014151800000380605e0900001c230482529807050000001b0300001c2b00001
    >>> (10*m))%1024

theorem short_check : ∀ m : Fin 32,
    let d := 2*m.val+1
    let x := shortStart m.val
    let n := shortValue d
    (∀ i : Fin n, t (x+i.val*d) = t x) ∧
    (n < 6 → n*d<2^9 ∧ rises 9 d n = true) := by decide +kernel

theorem short_cases {d : Nat} (odd : d%2=1) (sm : d<64) :
    (∃ x, Run d x (shortValue d)) ∧
    (shortValue d < 6 → Exact d (shortValue d)) := by
  have h := short_check ⟨d/2,by omega⟩
  dsimp only at h
  rw [show 2*(d/2)+1=d by omega] at h
  have run : ∃ x, Run d x (shortValue d) := ⟨shortStart (d/2), fun i hi => h.1 ⟨i,hi⟩⟩
  exact ⟨run, fun le => ⟨run,all_bound (h.2 le).1 (h.2 le).2⟩⟩

def ShortList (d n : Nat) : Prop :=
  (n=2 ∧ d=1) ∨ (n=4 ∧ (d=11 ∨ d=13 ∨ d=35)) ∨ (n=5 ∧ (d=19 ∨ d=29))

/-- The complete list of odd differences attaining a maximum below 6. -/
theorem small_iff {d n : Nat} (odd : d%2=1) (lt : n<6) :
    Exact d n ↔ ShortList d n := by
  constructor
  · intro exactN
    have upper := (exact_iff.mp exactN).2
    have sm : d<64 := by
      apply Nat.lt_of_not_ge
      intro large
      obtain ⟨x,hx⟩ := Finite.at_least_six large odd
      have := upper x _ hx
      omega
    obtain ⟨⟨x,hx⟩,short⟩ := short_cases odd sm
    have b := upper x _ hx
    have v := exact_unique exactN (short (by omega))
    unfold ShortList
    unfold shortValue at v
    split at v
    · omega
    · split at v
      · omega
      · split at v <;> omega
  · intro list
    unfold ShortList at list
    have sm : d<64 := by omega
    have v : shortValue d=n := by
      unfold shortValue
      split
      · omega
      · split
        · omega
        · split <;> omega
    have e := (short_cases odd sm).2 (by omega)
    rwa [v] at e

theorem run_double {d n : Nat} :
    (∃ x, Run (2*d) x n) ↔ ∃ x, Run d x n := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x/2,?_⟩
    intro i hi
    have e := hx i hi
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · have eq : t x=t (x/2) := by
        exact (congrArg t (show x=2*(x/2) by omega)).trans (t_even _)
      rw [show x+i*(2*d)=2*(x/2+i*d) by rw [Nat.mul_left_comm i 2];omega,
        t_even,eq] at e
      exact e
    · have eq : t x= !(t (x/2)) := by
        exact (congrArg t (show x=2*(x/2)+1 by omega)).trans (t_odd _)
      rw [show x+i*(2*d)=2*(x/2+i*d)+1 by rw [Nat.mul_left_comm i 2];omega,
        t_odd,eq] at e
      simpa using e
  · rintro ⟨x,hx⟩
    refine ⟨2*x,?_⟩
    intro i hi
    rw [Nat.mul_left_comm i 2,←Nat.mul_add,t_even,t_even,hx i hi]

theorem double_iff {d n : Nat} : Exact (2*d) n ↔ Exact d n := by
  constructor
  · intro h
    refine ⟨run_double.mp h.1,?_⟩
    intro x hx
    obtain ⟨y,hy⟩ := run_double.mpr (Exists.intro x hx)
    exact h.2 y hy
  · intro h
    refine ⟨run_double.mpr h.1,?_⟩
    intro x hx
    obtain ⟨y,hy⟩ := run_double.mp (Exists.intro x hx)
    exact h.2 y hy

theorem reduce_odd {d n : Nat} (pos : 0<d) (e : Exact d n) :
    ∃ r, r%2=1 ∧ Exact r n := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rcases Nat.mod_two_eq_zero_or_one d with h|h
    · have hh : Exact (2*(d/2)) n := by rwa [show 2*(d/2)=d by omega]
      exact ih (d/2) (by omega) (by omega) (double_iff.mp hh)
    · exact ⟨d,h,e⟩

end TM
