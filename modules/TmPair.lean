import TmMod

/-!
  Two consecutive free blocks can toggle any one chosen coordinate.
  We take the radix D = 1 + q*L to avoid inverses inside these blocks.
-/

namespace TM

theorem diff_same {S u : Nat} (p : Pow2 S) (ne : u%S+1 ≠ S) :
    diff 1 u = diff 1 (u+S) := by
  have hu := Nat.mod_lt u p.pos
  have eq : (u+S)%S=u%S := Nat.add_mod_right u S
  rw [diff_mod p _ u (by omega),diff_mod p _ (u+S) (by omega),eq]

theorem diff_special {S u : Nat} (p : Pow2 S) (he : u%(4*S)+1 = S) :
    diff 1 u ≠ diff 1 (u+S) := by
  have ps := p.pos
  have pm := p4.mul p
  have lo : u%(4*S)=S-1 := by omega
  have hi : (u+S)%(4*S)=(S-1)+S := by
    rw [← Nat.mod_add_mod,lo,Nat.mod_eq_of_lt (by omega)]
  rw [diff_mod pm _ u (by omega),diff_mod pm _ (u+S) (by omega),lo,hi]
  unfold diff
  rw [show S-1+1=S by omega,show S-1+S+1=2*S by omega,t_even]
  have hx := t_block p (show S-1 < S by omega) 1
  rw [Nat.mul_one] at hx
  have h1 : t 1 = true := by rw [show 1=2*0+1 by decide,t_odd,t_zero]; rfl
  rw [hx,h1]
  cases t (S-1) <;> cases t S <;> decide

theorem toggle_pair {q a S L : Nat} (qa : Nat.Coprime q a) (p : Pow2 S)
    (big : q<S) (odd : L%2=1) (m : Nat) (hm : m<q) :
    ∃ P, P+S+1<8*S ∧
      ∀ i, i<q → (diff 1 (P+(i*a%q)*L) ^^ diff 1 (P+S+(i*a%q)*L)) = (i==m) := by
  have ps := p.pos
  have pq : 0 < q := by omega
  let h := (m*a%q)*L
  let P := 4*S+(S-1)-h%(4*S)
  have lt := Nat.mod_lt h (show 0<4*S by omega)
  have he : (P+h)%(4*S)+1 = S := by
    rw [← Nat.add_mod_mod,show P+h%(4*S)=S-1+4*S by unfold P; omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨P,by unfold P; omega,?_⟩
  intro i hi
  rw [show P+S+(i*a%q)*L=P+(i*a%q)*L+S by omega]
  by_cases eq : i=m
  · subst i
    have x := diff_special p he
    change (diff 1 (P+h) ^^ diff 1 (P+h+S)) = (m==m)
    simp
    revert x
    cases diff 1 (P+h) <;> cases diff 1 (P+h+S) <;> decide
  · have ne : (P+(i*a%q)*L)%S+1 ≠ S := by
      intro hbad
      have hem : (P+h)%S+1 = S := by
        rw [← Nat.mod_mod_of_dvd (P+h) (Nat.dvd_mul_left S 4),
            Nat.mod_eq_of_lt (show (P+h)%(4*S)<S by omega)]
        exact he
      have e : ((i*a%q)*L)%S = ((m*a%q)*L)%S :=
        mod_cancel_l (z:=P) (show (P+(i*a%q)*L)%S=(P+h)%S by omega)
      have t1 := cancel_coprime (p.coprime odd) e
      rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ pq) big),
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ pq) big)] at t1
      have t2 := cancel_coprime qa t1
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hm] at t2
      exact eq t2
    rw [diff_same p ne, Bool.xor_self]
    simp [eq]

end TM
