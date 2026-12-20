import TmOpp

namespace TM

def High3 (a : Nat) : Prop :=
  ∃ w, diff a w = false ∧ diff a (w+1) = true ∧ diff a (w+2) = false

def High5 (a : Nat) : Prop :=
  ∃ w, diff a w = true ∧ diff a (w+1) = true ∧ diff a (w+2) = false ∧
       diff a (w+3) = true ∧ diff a (w+4) = true

theorem high3 (a : Nat) (ha : a%2=1) : High3 a := by
  let u := a/2
  have hu : a=2*u+1 := by unfold u; omega
  by_cases e : u≠0 ∧ u≠3
  · obtain ⟨z,h1,h2,h3⟩ := opposite u e.1 e.2
    refine ⟨2*z,?_⟩
    unfold diff
    rw [show 2*z+a=2*(z+u)+1 by omega,
        show 2*z+1+a=2*(z+u+1) by omega,
        show 2*z+2+a=2*(z+u+1)+1 by omega,
        show 2*z+2=2*(z+1) by omega]
    simp only [t_even,t_odd,h1,h2,h3]
    cases t z <;> decide
  · obtain ⟨z,h1,h2,h3⟩ := opposite (u+1) (by omega) (by omega)
    refine ⟨2*z+1,?_⟩
    unfold diff
    rw [show 2*z+1+a=2*(z+(u+1)) by omega,
        show 2*z+1+1+a=2*(z+(u+1))+1 by omega,
        show 2*z+1+2+a=2*(z+(u+1)+1) by omega,
        show 2*z+1+1=2*(z+1) by omega,
        show 2*z+1+2=2*(z+1)+1 by omega]
    simp only [t_even,t_odd,h1,h2,h3]
    cases t z <;> decide

theorem t4 (n : Nat) : t (4*n) = t n := by
  rw [show 4*n=2*(2*n) by omega,t_even,t_even]

theorem t41 (n : Nat) : t (4*n+1) = !(t n) := by
  rw [show 4*n=2*(2*n) by omega,t_odd,t_even]

theorem t42 (n : Nat) : t (4*n+2) = !(t n) := by
  rw [show 4*n+2=2*(2*n+1) by omega,t_even,t_odd]

theorem t43 (n : Nat) : t (4*n+3) = t n := by
  rw [show 4*n+3=2*(2*n+1)+1 by omega,t_odd,t_odd,Bool.not_not]

theorem high5 (a : Nat) (ha : a%2=1) (h3 : a≠3) (h9 : a≠9)
    (h15 : a≠15) : High5 a := by
  by_cases e : a%4=3
  · let u := a/4
    have hu : a=4*u+3 := by unfold u;omega
    obtain ⟨z,f,g,h⟩ := opposite u (by omega) (by omega)
    refine ⟨4*z,?_⟩
    unfold diff
    rw [show 4*z+a=4*(z+u)+3 by omega,
        show 4*z+1+a=4*(z+u+1) by omega,
        show 4*z+2+a=4*(z+u+1)+1 by omega,
        show 4*z+3+a=4*(z+u+1)+2 by omega,
        show 4*z+4+a=4*(z+u+1)+3 by omega,
        show 4*z+4=4*(z+1) by omega]
    simp only [t4,t41,t42,t43,f,g,h]
    cases t z <;> decide
  · let u := a/4+1
    have hu : a+3=4*u := by unfold u;omega
    obtain ⟨z,f,g,h⟩ := opposite u (by omega) (by omega)
    refine ⟨4*z+3,?_⟩
    unfold diff
    rw [show 4*z+3+a=4*(z+u) by omega,
        show 4*z+3+1+a=4*(z+u)+1 by omega,
        show 4*z+3+2+a=4*(z+u)+2 by omega,
        show 4*z+3+3+a=4*(z+u)+3 by omega,
        show 4*z+3+4+a=4*(z+u+1) by omega,
        show 4*z+3+1=4*(z+1) by omega,show 4*z+3+2=4*(z+1)+1 by omega,
        show 4*z+3+3=4*(z+1)+2 by omega,show 4*z+3+4=4*(z+1)+3 by omega]
    simp only [t4,t41,t42,t43,f,g,h]
    cases t z <;> decide

end TM
