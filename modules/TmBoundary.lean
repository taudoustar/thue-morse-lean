import TmTriple
import TmFamilies

namespace TM

theorem match_low {R b y d v : Nat} (p : Pow2 R) (h : d%R=v%R) (i : Nat)
    (good : res R (y%R) v i+b<R) :
    dlow R b (y%R) v i = diff b (y+i*d) := by
  have he : res R (y%R) v i=(y+i*d)%R := by
    unfold res
    rw [Nat.mod_add_mod,mod_add_l (mod_mul_l h i)]
  unfold dlow
  rw [he] at good ⊢
  exact (diff_mod p b _ good).symm

theorem obstruct_three {Q d b v h : Nat} (p : 0<Q) (dd : d%256=v%256)
    (ratio : h*d<Q) (tab : TripleTable b v h) :
    Obstruction b b 0 h Q d := by
  intro y eq
  simp only [Nat.add_zero] at eq
  let z := y%256
  let i := ii b v z
  let j := jj b v z
  let k := kk b v z
  have good : good3 256 b z v h i j k := tab ⟨z,Nat.mod_lt _ (by decide)⟩
  obtain ⟨ij,jk,kh,gi,gj,gk,ne1,ne2⟩ := good
  have pt : Pow2 256 := ⟨8,rfl⟩
  have ei := (match_low pt dd i gi).trans (eq i (by omega))
  have ej := (match_low pt dd j gj).trans (eq j (by omega))
  have ek := (match_low pt dd k gk).trans (eq k (by omega))
  have le1 := Nat.mul_le_mul_right d (Nat.le_of_lt ij)
  have le2 := Nat.mul_le_mul_right d (Nat.le_of_lt jk)
  have le3 := Nat.mul_le_mul_right d kh
  have lt1 : (y+i*d)/Q < (y+j*d)/Q := by
    apply Nat.lt_of_le_of_ne (Nat.div_le_div_right (by omega))
    intro hh
    exact ne1 (ei.trans ((congrArg (diff b) hh).trans ej.symm))
  have lt2 : (y+j*d)/Q < (y+k*d)/Q := by
    apply Nat.lt_of_le_of_ne (Nat.div_le_div_right (by omega))
    intro hh
    exact ne2 (ej.trans ((congrArg (diff b) hh).trans ek.symm))
  have bound : (y+k*d)/Q ≤ (y+i*d)/Q+1 := div_upper p (by omega)
  omega

theorem boundary_family {q b v h r w z : Nat} (odd : q%2=1) (positive : 0<b)
    (bo : b%2=1) (cp : Nat.Coprime q b) (large : h*b<q)
    (suf : (b+q*v)%256=0) (tab : TripleTable b v h) (rh : r≤h)
    (word : ∀ i : Fin h,
        res 256 z v i.val+b<256 ∧
        dlow 256 b z v i.val = diff b (w+(if i.val<r then 0 else 1))) (rpos : 0<r) :
    InfiniteOdd (q+h) := by
  have f : Form q b b 0 256 v := by
    refine ⟨odd,positive,cp,⟨8,rfl⟩,Or.inr rfl,bo,⟨1,⟨0,rfl⟩,?_⟩,suf⟩
    rw [Nat.mul_one,Nat.add_zero]
  have rb := Nat.mul_le_mul_right b rh
  have rp := Nat.mul_pos rpos positive
  have localData : Local q b b 0 256 v h := by
    refine ⟨z,w,q-r*b,by omega,?_⟩
    intro i hi
    have e0 : (q-r*b+i*b)/q=if i<r then 0 else 1 := by
      split
      · next lt =>
          have le := Nat.mul_lt_mul_of_pos_right lt positive
          exact Nat.div_eq_of_lt (by omega)
      · next ge =>
          have le := Nat.mul_le_mul_right b (Nat.le_of_not_lt ge)
          have u := Nat.mul_le_mul_right b (Nat.le_of_lt hi)
          exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [e0]
    exact word ⟨i,hi⟩
  apply complete f localData
  intro Q d hQ p _ hd eq
  apply obstruct_three p.pos hd _ tab
  have u : h*d<1*Q := ratio_lt (by omega) eq (by omega) (by omega)
  omega

theorem even_mod11 (k : Nat) :
    let v := 2^(2*k)%11
    v=1 ∨ v=4 ∨ v=5 ∨ v=9 ∨ v=3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Nat.mul_succ,Nat.pow_add,←Nat.mod_mul_mod]
    rcases ih with a|a|a|a|a <;> rw [a] <;> decide

theorem odd_mod13 (k : Nat) :
    let v := 2^(2*k+1)%13
    v=2 ∨ v=8 ∨ v=6 ∨ v=11 ∨ v=5 ∨ v=7 := by
  induction k with
  | zero => decide
  | succ k ih =>
    dsimp only at ih ⊢
    rw [show 2*k.succ+1=2*k+1+2 by omega,Nat.pow_add,←Nat.mod_mul_mod]
    rcases ih with a|a|a|a|a|a <;> rw [a] <;> decide

theorem even_coprime {l : Nat} (h : l%2=0) (le : 256≤2^l) : Nat.Coprime (2^l-7) 11 := by
  have pat := even_mod11 (l/2)
  rw [show 2*(l/2)=l by omega] at pat
  dsimp only at pat
  have r : ∀ i : Fin 11, i.val≠0 → Nat.gcd i.val 11=1 := by decide +kernel
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
  exact r ⟨(2^l-7)%11,by omega⟩ (by dsimp;omega)

theorem odd_coprime {l : Nat} (h : l%2=1) (le : 128≤2^l) : Nat.Coprime (2^l-1) 13 := by
  have pat := odd_mod13 (l/2)
  rw [show 2*(l/2)+1=l by omega] at pat
  dsimp only at pat
  have r : ∀ i : Fin 13, i.val≠0 → Nat.gcd i.val 13=1 := by decide +kernel
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
  exact r ⟨(2^l-1)%13,by omega⟩ (by dsimp;omega)

theorem boundary {l : Nat} (hl : 7≤l) : InfiniteOdd (2^l+6) := by
  by_cases e : l=7
  · subst l
    exact boundary_family (q:=127) (r:=5) (w:=0) (z:=41) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      table13b (by decide) (by decide +kernel) (by decide)
  have le : 8≤l := by omega
  have p : 256≤2^l := Nat.pow_le_pow_right (by decide : 0<2) le
  have m : 2^l%256=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 le)
  rcases Nat.mod_two_eq_zero_or_one l with h|h
  · rw [show 2^l+6=2^l-7+13 by omega]
    exact boundary_family (r:=10) (w:=1) (z:=150) (by omega) (by decide)
      (by decide) (even_coprime h p) (by omega) (by omega) table11
      (by decide) (by decide +kernel) (by decide)
  · rw [show 2^l+6=2^l-1+7 by omega]
    exact boundary_family (r:=5) (w:=0) (z:=41) (by omega) (by decide)
      (by decide) (odd_coprime h (by omega)) (by omega) (by omega) table13a
      (by decide) (by decide +kernel) (by decide)

end TM
