import TmFamilies

namespace TM

theorem off_boundary {n : Nat} (hn : 10≤n) (ev : n%4=2) :
    InfiniteOdd n ∨ ∃ l : Nat, 2≤l ∧ n=2^l+6 := by
  let y := n-5
  let l := y.log2
  let P := 2^l
  have yn : n=y+5 := by unfold y;omega
  have hy : y≠0 := by omega
  have yl : y%4=1 := by omega
  have pl : P≤y := Nat.log2_self_le hy
  have ph : y<2*P := by
    rw [Nat.mul_comm,show P=2^l from rfl,←Nat.pow_succ]
    exact (Nat.log2_lt hy).mp (Nat.lt_succ_self _)
  have le : 2≤l := by
    apply Nat.le_of_not_lt
    intro h
    have small : P≤2 := Nat.pow_le_pow_right (by decide : 0<2) (show l≤1 by omega)
    omega
  have p : Pow2 P := ⟨l,rfl⟩
  have pg : 4≤P := Nat.pow_le_pow_right (by decide : 0<2) le
  have p4m : P%4=0 := Nat.mod_eq_zero_of_dvd (p4.dvd p pg)
  have odd : y%2=1 := by omega
  by_cases eq : y=P+1
  · exact Or.inr ⟨l,le,by change n=P+6; omega⟩
  left
  by_cases h : 4*P < 3*y
  · have f := family5 odd (by omega) (by omega) (by omega) rfl (adm_less odd p pl)
    rwa [←yn] at f
  let q := y-2
  have yq : y=q+2 := by unfold q;omega
  have qn : n=q+7 := by omega
  have qp : q%2=1 := by omega
  have a1 : 16≤P := by omega
  have a2 : P%16=0 := Nat.mod_eq_zero_of_dvd
    (Pow2.dvd (A:=16) ⟨4,rfl⟩ p a1)
  by_cases b : 4*q<5*P
  · have half : Pow2 (P/2) := by
      refine ⟨l-1,?_⟩
      have pp : P=2^(l-1)*2 := by
        rw [←Nat.pow_succ,show (l-1).succ=l by omega]
      rw [pp,Nat.mul_div_cancel _ (by decide)]
    have f := family7 qp (by omega) (by omega) (by omega) (by omega) rfl
      (adm_less qp half (by omega))
    rwa [←qn] at f
  · have f := family7 qp (by omega) (by omega) (by omega) (by omega) rfl
      (adm_more qp (p2.mul p) (by omega))
    rwa [←qn] at f

theorem common_lengths {n : Nat} (hn : 8≤n) :
    InfiniteOdd n ∨ ∃ l : Nat, 2≤l ∧ n=2^l+6 := by
  by_cases h : n%2=1
  · exact Or.inl (all_odd (by omega) h)
  by_cases b : n%4=0
  · exact Or.inl (all_four hn b)
  exact off_boundary (by omega) (by omega)

end TM
