import TmOne

namespace TM

theorem local4 {q v c e : Nat} (hq : 5≤q) (hv : v<32)
    (od : v%2=1) (one : c+e=1) : Local q 1 c e 32 v 4 := by
  refine ⟨67-2*v,1,q-1,by omega,?_⟩
  intro i hi
  rw [one,Nat.mul_one]
  obtain ⟨lo,eq⟩ := bottom5 hv od (show i<5 by omega)
  refine ⟨lo,eq.trans ?_⟩
  by_cases h : i=0
  · subst i
    rw [Nat.div_eq_of_lt (by omega : q-1+0<q)]
    decide +kernel
  · rw [Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega)]
    have he : i=1 ∨ i=2 ∨ i=3 := by omega
    rcases he with rfl|rfl|rfl <;> decide +kernel

theorem local5 {q a v c e : Nat} (low : q<4*a) (high : 2*a<q) (oa : a%2=1)
    (hv : v<32) (od : v%2=1) (one : c+e=1) : Local q a c e 32 v 5 := by
  obtain ⟨w,d0,d1,d2⟩ := high3 a oa
  let j := max (q-a) (2*q-4*a)
  have h1 : q≤j+a := by unfold j; omega
  have h2 : j+3*a<2*q := by unfold j; omega
  have h3 : 2*q≤j+4*a := by unfold j; omega
  have h4 : j<q := by unfold j; omega
  refine ⟨67-2*v,w,j,h4,?_⟩
  intro i hi
  rw [one]
  obtain ⟨lo,eq⟩ := bottom5 hv od hi
  refine ⟨lo,eq.trans ?_⟩
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · rw [Nat.zero_mul,Nat.add_zero,Nat.div_eq_of_lt h4,Nat.add_zero,d0]; rfl
  · rw [Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega),d1]; rfl
  · rw [Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega),d1]; rfl
  · rw [Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega),d1]; rfl
  · rw [Nat.div_eq_of_lt_le (k:=2) (by omega) (by omega),d2]; rfl

theorem local7 {q a v c e : Nat} (low : q<2*a) (high : 5*a<3*q)
    (oa : a%2=1) (ne : a≠3 ∧ a≠9 ∧ a≠15)
    (hv : v<32) (od : v%2=1) (one : c+e=1) : Local q a c e 32 v 7 := by
  obtain ⟨w,d0,d1,d2,d3,d4⟩ := high5 a oa ne.1 ne.2.1 ne.2.2
  let j := 3*q-4*a
  have h1 : j+4*a=3*q := by unfold j;omega
  have h2 : j<q := by omega
  refine ⟨47-v,w,j,h2,?_⟩
  intro i hi
  rw [one]
  obtain ⟨lo,eq⟩ := bottom7 hv od hi
  refine ⟨lo,eq.trans ?_⟩
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Nat.zero_mul,Nat.add_zero,Nat.div_eq_of_lt h2,Nat.add_zero,d0]; rfl
  · rw [Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega),d1]; rfl
  · rw [Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega),d1]; rfl
  · rw [Nat.div_eq_of_lt_le (k:=2) (by omega) (by omega),d2]; rfl
  · rw [Nat.div_eq_of_lt_le (k:=3) (by omega) (by omega),d3]; rfl
  · rw [Nat.div_eq_of_lt_le (k:=3) (by omega) (by omega),d3]; rfl
  · rw [Nat.div_eq_of_lt_le (k:=4) (by omega) (by omega),d4]; rfl

end TM
