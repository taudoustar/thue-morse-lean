import TmDigit

/-! Simultaneous prescription of all q colours, with a fixed low suffix. -/

namespace TM

def Fill (q a R X₀ K d m : Nat) : Prop :=
  ∀ target : Nat → Bool, ∃ X w, X₀ ≤ X ∧ X%R = X₀%R ∧ Chunk q a K d X w ∧
      ∀ i, i<m → w i = target i

theorem xor_restore {v x y z : Bool} (h : v = (x ^^ y ^^ z)) :
    (v ^^ y ^^ z) = x := by
  subst v
  cases x <;> cases y <;> cases z <;> rfl

theorem fill_next {q a R X₀ K d m L S : Nat}
    (cp : Nat.Coprime q a) (p : Pow2 S) (big : q<S) (odd : L%2=1)
    (m_lt : m<q) (long : 8*S<L) (pD : Pow2 (1+q*L))
    (pK : Pow2 K) (dv : R ∣ K) (f : Fill q a R X₀ K d m) :
    Fill q a R X₀ (K*(1+q*L)*(1+q*L))
      (d+K*(a*L)+K*(1+q*L)*(a*L)) (m+1) := by
  intro target
  have hq : 0<q := by omega
  obtain ⟨P,lp,pair⟩ := toggle_pair cp p big odd m m_lt
  obtain ⟨X,w,hX,eX,chunk,yes⟩ := f
    (fun i => target i ^^ cut q a L P i ^^ cut q a L (P+S) i)
  let base := fun i => w i ^^ cut q a L P i ^^ cut q a L (P+S) i
  have ok : ∀ i, i<m → base i = target i := fun i hi => xor_restore (yes i hi)
  have dv' : R ∣ K*(1+q*L) := Nat.dvd_trans dv (Nat.dvd_mul_right _ _)
  by_cases done : base m = target m
  · have c1 := chunk_step hq pK chunk (show P<L by omega)
    have c2 := chunk_step hq (pK.mul pD) c1 (show P+S<L by omega)
    refine ⟨_,_,?_,?_,c2,?_⟩
    · omega
    · rw [step_mod dv',step_mod dv,eX]
    · intro i hi
      change base i = _
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
      · rw [h,done]
      · exact ok i h
  · have c1 := chunk_step hq pK chunk (show P+1<L by omega)
    have c2 := chunk_step hq (pK.mul pD) c1 (show P+S+1<L by omega)
    refine ⟨_,_,?_,?_,c2,?_⟩
    · omega
    · rw [step_mod dv',step_mod dv,eX]
    · intro i hi
      rw [pair_colours pair (show i<q by omega)]
      change (base i ^^ (i==m)) = _
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
      · subst i
        simp only [beq_self_eq_true, Bool.xor_true]
        revert done
        cases base m <;> cases target m <;> decide
      · have ne : i ≠ m := by omega
        have b : (i==m) = false := by simp [ne]
        rw [b,Bool.xor_false,ok i h]

theorem fill_all {q a c e R X₀ B d₀ : Nat}
    (odd : q%2=1) (cp : Nat.Coprime q a) (pB : Pow2 B) (dvB : R ∣ B)
    (equ : c+q*d₀=a*B+e) (ini : Fill q a R X₀ B d₀ 0) :
    ∃ K d, B ≤ K ∧ Pow2 K ∧ R ∣ K ∧ c+q*d=a*K+e ∧ Fill q a R X₀ K d q := by
  let S := 2^q
  have p : Pow2 S := ⟨q,rfl⟩
  have big : q<S := Nat.lt_two_pow_self
  obtain ⟨L,long,oddL,pD⟩ := radix odd (8*S)
  suffices ∀ m, m≤q → ∃ K d, B ≤ K ∧ Pow2 K ∧ R ∣ K ∧ c+q*d=a*K+e ∧
        Fill q a R X₀ K d m from this q (Nat.le_refl q)
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨B,d₀,Nat.le_refl _,pB,dvB,equ,ini⟩
  | succ m ih =>
    intro hm
    obtain ⟨K,d,hK,pK,dv,eq,f⟩ := ih (by omega)
    have f' := fill_next cp p big oddL hm long pD pK dv f
    refine ⟨_,_,?_,(pK.mul pD).mul pD,?_,step_equation L (step_equation L eq),f'⟩
    · exact Nat.le_trans (Nat.le_trans hK (step_ge _ _ _)) (step_ge _ _ _)
    · exact Nat.dvd_trans (Nat.dvd_trans dv (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)

end TM
