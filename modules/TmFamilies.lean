import TmUp

namespace TM

theorem ratio_lt {q a c e Q d : Nat} (hq : 0<q)
    (eq : c+q*d=a*Q+e) {u v : Nat} (small : u*e<Q) (r : u*a<v*q) :
    u*d<v*Q := by
  have h := Nat.mul_le_mul_right Q (show u*a+1≤v*q from r)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc u,Nat.mul_assoc v] at h
  have h' : u*(q*d) ≤ u*(a*Q)+u*e := by
    rw [← Nat.mul_add,←eq]
    exact Nat.mul_le_mul_left u (by omega)
  apply (Nat.mul_lt_mul_left hq).mp
  rw [Nat.mul_left_comm q u,Nat.mul_left_comm q v]
  omega

theorem ratio_gt {q a c e Q d : Nat} (hq : 0<q)
    (eq : c+q*d=a*Q+e) {u v : Nat} (small : u*c<Q) (r : v*q<u*a) :
    v*Q<u*d := by
  have h := Nat.mul_le_mul_right Q (show v*q+1≤u*a from r)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc u,Nat.mul_assoc v] at h
  have h' : u*(a*Q) ≤ u*c+u*(q*d) := by
    rw [← Nat.mul_add,eq]
    exact Nat.mul_le_mul_left u (by omega)
  apply (Nat.mul_lt_mul_left hq).mp
  rw [Nat.mul_left_comm q u,Nat.mul_left_comm q v]
  omega

theorem family4 {q : Nat} (odd : q%2=1) (hq : 5≤q) : InfiniteOdd (q+4) := by
  have adm : Admissible q 1 1 0 := ⟨1,⟨0,rfl⟩,rfl⟩
  obtain ⟨v,hv,od,f⟩ := one_form odd (by decide) (by decide) adm
  refine complete f (local4 hq hv od rfl) ?_
  intro Q d hQ _ hd _ eq
  apply obstruction4 1 rfl hd
  have t : 4*d<1*Q := ratio_lt (by omega) eq (by omega) (by omega)
  omega

theorem family5 {q a c e : Nat} (odd : q%2=1) (oa : a%2=1)
    (low : q<4*a) (high : 2*a<q) (one : c+e=1) (adm : Admissible q a c e) :
    InfiniteOdd (q+5) := by
  obtain ⟨v,hv,od,f⟩ := one_form odd (by omega) one adm
  refine complete f (local5 low high oa hv od one) ?_
  intro Q d hQ _ hd _ eq
  apply obstruction5 a one hd
  have t : 2*d<1*Q := ratio_lt (by omega) eq (by omega) (by omega)
  omega

theorem family7 {q a c e : Nat} (odd : q%2=1) (oa : a%2=1)
    (ne : a≠3 ∧ a≠9 ∧ a≠15) (low : q<2*a) (high : 5*a<3*q)
    (one : c+e=1) (adm : Admissible q a c e) : InfiniteOdd (q+7) := by
  obtain ⟨v,hv,od,f⟩ := one_form odd (by omega) one adm
  refine complete f (local7 low high oa ne hv od one) ?_
  intro Q d hQ _ hd _ eq
  apply obstruction7 a one hd
  · have t : 1*Q<2*d := ratio_gt (by omega) eq (by omega) (by omega)
    omega
  · exact ratio_lt (by omega) eq (by omega) high

theorem all_odd {n : Nat} (hn : 9≤n) (odd : n%2=1) : InfiniteOdd n := by
  have h := family4 (q:=n-4) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 4≤n)] at h

theorem all_four {n : Nat} (hn : 8≤n) (four : n%4=0) : InfiniteOdd n := by
  let q := n-5
  let a := (q-1)/2
  have hq : q≥3 := by unfold q; omega
  have r : 2*a+1=q := by unfold a q; omega
  have adm : Admissible q a 0 1 := by
    refine ⟨2,p2,?_⟩
    rw [Nat.mul_comm a 2,r,Nat.mod_self,Nat.zero_mod]
  have h := family5 (by omega) (by unfold a q; omega) (by omega) (by omega) rfl adm
  rwa [show q+5=n by unfold q;omega] at h

theorem pow_inverse {P q : Nat} (odd : q%2=1) (p : Pow2 P) :
    ∃ U, Pow2 U ∧ (P*U)%q=1%q := by
  obtain ⟨B,pB,lB,eB⟩ := long_period odd P
  obtain ⟨k,rfl⟩ := p
  obtain ⟨m,rfl⟩ := pB
  have le : k≤m := Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lB)
  refine ⟨2^(m-k),⟨_,rfl⟩,?_⟩
  rw [← Nat.pow_add,Nat.add_sub_of_le le,eB]

theorem adm_less {P q : Nat} (odd : q%2=1) (p : Pow2 P) (le : P≤q) :
    Admissible q (q-P) 0 1 := by
  obtain ⟨U,pU,hU⟩ := pow_inverse odd p
  refine ⟨U,pU,?_⟩
  rw [← mod_add_l hU _,← Nat.add_mul,Nat.sub_add_cancel le,Nat.mul_mod_right,Nat.zero_mod]

theorem adm_more {P q : Nat} (odd : q%2=1) (p : Pow2 P) (le : q≤P) :
    Admissible q (P-q) 1 0 := by
  obtain ⟨U,pU,hU⟩ := pow_inverse odd p
  refine ⟨U,pU,?_⟩
  rw [Nat.add_zero,← Nat.add_mul_mod_self_left ((P-q)*U) q U,
    ← Nat.add_mul,Nat.sub_add_cancel le,hU]

end TM
