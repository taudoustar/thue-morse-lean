import TmBasic

/-!  Elementary modular arithmetic for the digit construction. -/

namespace TM

theorem oddCoprime {m : Nat} (hm : m%2 = 1) : Nat.Coprime m 2 := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,hm,Nat.gcd_one_left]

theorem Pow2.coprime {B m : Nat} (h : Pow2 B) (hm : m%2 = 1) :
    Nat.Coprime B m := by
  obtain ⟨k,rfl⟩ := h
  exact (oddCoprime hm).symm.pow_left k

theorem Pow2.dvd {A B : Nat} (h : Pow2 A) (hB : Pow2 B) (l : A ≤ B) : A ∣ B := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨m,rfl⟩ := hB
  exact Nat.pow_dvd_pow _ (Nat.le_of_not_lt fun e =>
    Nat.not_lt.mpr l (Nat.pow_lt_pow_right (by decide) e))

theorem Pow2.even {A : Nat} (h : Pow2 A) (l : 1 < A) : A%2 = 0 :=
  Nat.mod_eq_zero_of_dvd (p2.dvd h l)

theorem mod_mul_r {x y m : Nat} (h : x%m = y%m) (z : Nat) :
    x*z%m = y*z%m := by
  rw [← Nat.mod_mul_mod, h, Nat.mod_mul_mod]

theorem mod_mul_l {x y m : Nat} (h : x%m = y%m) (z : Nat) :
    z*x%m = z*y%m := by
  rw [← Nat.mul_mod_mod, h, Nat.mul_mod_mod]

theorem mod_add_r {x y m : Nat} (h : x%m = y%m) (z : Nat) :
    (x+z)%m = (y+z)%m := by
  rw [← Nat.mod_add_mod, h, Nat.mod_add_mod]

theorem mod_add_l {x y m : Nat} (h : x%m = y%m) (z : Nat) :
    (z+x)%m = (z+y)%m := by
  rw [← Nat.add_mod_mod, h, Nat.add_mod_mod]

theorem mod_cancel_r {x y m z : Nat} (h : (x+z)%m=(y+z)%m) :
    x%m=y%m := by
  obtain ⟨u,v,h⟩ := Nat.mod_eq_mod_iff.mp h
  exact Nat.mod_eq_mod_iff.mpr ⟨u,v,by omega⟩

theorem mod_cancel_l {x y m z : Nat} (h : (z+x)%m=(z+y)%m) :
    x%m=y%m := by
  rw [Nat.add_comm z x, Nat.add_comm z y] at h
  exact mod_cancel_r h

theorem cancel_coprime_aux {x y m a : Nat} (cp : Nat.Coprime m a)
    (h : x*a%m=y*a%m) (le : x ≤ y) : x%m=y%m := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_mul] at h
  have hz : 0%m=z*a%m := mod_cancel_l (z:=x*a) (by rw [Nat.add_zero]; exact h)
  rw [Nat.zero_mod] at hz
  have : m ∣ z := cp.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hz.symm)
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd this, Nat.add_zero,Nat.mod_mod]

theorem cancel_coprime {x y m a : Nat} (cp : Nat.Coprime m a)
    (h : x*a%m=y*a%m) : x%m=y%m := by
  rcases Nat.le_total x y with le|le
  · exact cancel_coprime_aux cp h le
  · exact (cancel_coprime_aux cp h.symm le).symm

theorem cancel_coprime_l {x y m a : Nat} (cp : Nat.Coprime m a)
    (h : a*x%m=a*y%m) : x%m=y%m := by
  rw [Nat.mul_comm a x, Nat.mul_comm a y] at h
  exact cancel_coprime cp h

theorem collision (n : Nat) (f : Nat → Nat) (h : ∀ i, f i < n) :
    ∃ i j, i < j ∧ f i = f j := by
  induction n generalizing f with
  | zero => exact False.elim (Nat.not_lt_zero _ (h 0))
  | succ n ih =>
    by_cases e : ∃ i, f i = n
    · obtain ⟨i,ei⟩ := e
      by_cases e' : ∃ j, i < j ∧ f j = n
      · obtain ⟨j,lt,ej⟩ := e'
        exact ⟨i,j,lt,ei.trans ej.symm⟩
      have h' : ∀ j, f (i+1+j) < n := by
        intro j
        have := h (i+1+j)
        have hne : f (i+1+j) ≠ n := fun e => e' ⟨_,by omega,e⟩
        omega
      obtain ⟨u,v,lt,eq⟩ := ih (fun j => f (i+1+j)) h'
      exact ⟨_,_,Nat.add_lt_add_left lt _,eq⟩
    · apply ih
      intro i
      have := h i
      have : f i ≠ n := fun eq => e ⟨i,eq⟩
      omega

theorem period {q : Nat} (odd : q%2=1) : ∃ k : Nat, 0 < k ∧ 2^k%q=1%q := by
  have hq : q>0 := by omega
  obtain ⟨i,j,lt,eq⟩ := collision q (fun i => 2^i%q) (fun i => Nat.mod_lt _ hq)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  refine ⟨k,by omega,?_⟩
  apply cancel_coprime_l ((oddCoprime odd).pow_right i)
  rw [Nat.mul_one, ← Nat.pow_add]
  exact eq.symm

theorem long_period {q : Nat} (odd : q%2=1) (N : Nat) :
    ∃ K, Pow2 K ∧ N<K ∧ K%q=1%q := by
  obtain ⟨k,hk,he⟩ := period odd
  have hp : ∀ r : Nat, 2^(k*r)%q=1%q := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,Nat.pow_add, mod_mul_r ih,Nat.one_mul, he]
  refine ⟨2^(k*N), ⟨_,rfl⟩,?_,hp N⟩
  have hx : N ≤ k*N := by simpa using (Nat.mul_le_mul_right N hk)
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) hx)

theorem mod_to_mul {x y q : Nat} (le : x ≤ y) (h : x%q=y%q) :
    ∃ d, x+q*d=y := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
  have hz : 0%q=z%q := mod_cancel_l (z:=x) (by rw [Nat.add_zero]; exact h)
  rw [Nat.zero_mod] at hz
  obtain ⟨d,hd⟩ := Nat.dvd_of_mod_eq_zero hz.symm
  exact ⟨d,by rw [hd]⟩

theorem radix {q : Nat} (odd : q%2=1) (N : Nat) :
    ∃ L, N<L ∧ L%2=1 ∧ Pow2 (1+q*L) := by
  obtain ⟨K,p,lt,h⟩ := long_period odd (1+q*N)
  obtain ⟨L,rfl⟩ := mod_to_mul (by omega : 1 ≤ K) h.symm
  have m := p.even (by omega)
  rw [Nat.add_mod,Nat.mul_mod,odd] at m
  simp at m
  exact ⟨L,(Nat.mul_lt_mul_left (by omega : 0<q)).mp (by omega),by omega,p⟩

end TM
