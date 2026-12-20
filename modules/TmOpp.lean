import TmBasic

/-!  Short prescribed factors of the high digit difference word. -/

namespace TM

theorem diff_exists (n : Nat) (hn : n>0) (b : Bool) :
    ∃ x, diff n x = b := by
  induction n using Nat.strongRecOn generalizing b with
  | ind n ih =>
    by_cases h : n=1
    · subst n
      cases b with
      | false => exact ⟨1,by exact (diff_odd 0).trans (congrArg Bool.not (diff_even 0))⟩
      | true => exact ⟨0,diff_even 0⟩
    rcases Nat.mod_two_eq_zero_or_one n with e|e
    · obtain ⟨x,hx⟩ := ih (n/2) (by omega) (by omega) b
      refine ⟨2*x,?_⟩
      unfold diff
      rw [t_even,show 2*x+n=2*(x+n/2) by omega,t_even]
      exact hx
    · obtain ⟨x,hx⟩ := ih (n/2) (by omega) (by omega) (!b)
      refine ⟨2*x,?_⟩
      unfold diff at hx ⊢
      rw [t_even,show 2*x+n=2*(x+n/2)+1 by omega,t_odd]
      revert hx
      cases b <;> cases t x <;> cases t (x+n/2) <;> decide

theorem diff_restricted (b : Nat) (positive : 0<b) (c : Bool) :
    ∃ r, (r+b)%2=0 ∧ diff b r=c := by
  rcases Nat.mod_two_eq_zero_or_one b with h|h
  · obtain ⟨u,hu⟩ := diff_exists (b/2) (by omega) c
    refine ⟨2*u,by omega,?_⟩
    unfold diff
    rw [t_even,show 2*u+b=2*(u+b/2) by omega,t_even]
    exact hu
  · obtain ⟨u,hu⟩ := diff_exists (b/2+1) (by omega) (!c)
    refine ⟨2*u+1,by omega,?_⟩
    unfold diff at hu ⊢
    rw [t_odd,show 2*u+1+b=2*(u+(b/2+1)) by omega,t_even]
    revert hu
    cases c <;> cases t u <;> cases t (u+(b/2+1)) <;> decide

theorem same_triple (m : Nat) (ne : m≠1) :
    ∃ y, t y=t (y+m) ∧ t y=t (y+m+1) := by
  by_cases h : m=0
  · subst m
    refine ⟨1,rfl,?_⟩
    exact (t_even 1).symm
  let b := m/2
  have hb : 0<b := by unfold b; omega
  have a : ∀ r, (r+b)%2=0 → t (2*(r+b)+1)=t (2*(r+b)+1+1) := by
    intro r hr
    rw [t_odd,show 2*(r+b)+1+1=2*(r+b+1) by omega,t_even]
    have hh := t_odd ((r+b)/2)
    rw [show 2*((r+b)/2)=r+b by omega] at hh
    have he := t_even ((r+b)/2)
    rw [show 2*((r+b)/2)=r+b by omega] at he
    rw [hh,he]
  rcases Nat.mod_two_eq_zero_or_one m with p|p
  · obtain ⟨r,hr,hd⟩ := diff_restricted b hb false
    refine ⟨2*r+1,?_⟩
    rw [show 2*r+1+m=2*(r+b)+1 by unfold b; omega,← a r hr,t_odd,t_odd]
    unfold diff at hd
    revert hd
    cases t r <;> cases t (r+b) <;> decide
  · obtain ⟨r,hr,hd⟩ := diff_restricted b hb true
    refine ⟨2*r,?_⟩
    rw [show 2*r+m=2*(r+b)+1 by unfold b; omega,← a r hr,t_even,t_odd]
    unfold diff at hd
    revert hd
    cases t r <;> cases t (r+b) <;> decide

def Opp (u z : Nat) : Prop :=
  t (z+u)= !(t z) ∧ t (z+1)= !(t z) ∧ t (z+u+1)=t z

theorem opposite (u : Nat) (hu : u≠0) (ne : u≠3) : ∃ z, Opp u z := by
  rcases Nat.mod_two_eq_zero_or_one u with p|p
  · obtain ⟨y,hy⟩ := diff_exists (u/2) (by omega) true
    refine ⟨2*y,?_⟩
    unfold Opp
    rw [show 2*y+u=2*(y+u/2) by omega,t_even,t_even,t_odd,t_odd]
    unfold diff at hy
    revert hy
    cases t y <;> cases t (y+u/2) <;> decide
  · obtain ⟨y,h1,h2⟩ := same_triple (u/2) (by omega)
    refine ⟨2*y,?_⟩
    unfold Opp
    rw [show 2*y+u=2*(y+u/2)+1 by omega,
        show 2*(y+u/2)+1+1=2*(y+u/2+1) by omega,t_even,t_odd,t_odd,t_even,←h1,←h2]
    simp

end TM
