import TmTransition
import TmSound

/-! Soundness of the finite certificate and the uniform lower bound 6. -/

namespace TM.Finite

theorem step (s : Fin 69) (b : Fin 2) {d : Nat} (old : Sound d s.val) :
    Sound (2*d+b.val) (edge s.val b.val) := by
  intro c w ok
  obtain ⟨small,parents⟩ := transition s b c w ok
  have lift : ∀ e : Fin 2,
      has s.val (pa c.val b.val e.val) (w.val ^^^ val c.val b.val) = true →
      ∃ x, Matches (2*d+b.val) x c.val w.val := by
    intro e hit
    obtain ⟨x,h⟩ := old ⟨_,(offset_check c b e).1⟩ ⟨_,small⟩ hit
    exact ⟨_,step_match c b e h⟩
  rcases parents with hit|hit
  · exact lift ⟨0,by decide⟩ hit
  · exact lift ⟨1,by decide⟩ hit

theorem has_state (d : Nat) :
    ∃ s : Fin 69, min 32 d ≤ cap s.val ∧ Sound d s.val := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases e : d=0
    · subst d
      exact ⟨⟨0,by decide⟩,by decide +kernel,sound_zero⟩
    obtain ⟨s,le,ok⟩ := ih (d/2) (by omega)
    let b : Fin 2 := ⟨d%2,by omega⟩
    obtain ⟨bound,l,_⟩ := edge_check s b
    change min 32 (2*cap s.val+d%2) ≤ cap (edge s.val b.val) at l
    refine ⟨⟨_,bound⟩,?_,?_⟩
    · change min 32 d ≤ cap (edge s.val b.val)
      omega
    · have h := step s b ok
      change Sound (2*(d/2)+d%2) (edge s.val b.val) at h
      rwa [Nat.div_add_mod] at h

theorem at_least_six {d : Nat} (large : 64≤d) (odd : d%2=1) :
    ∃ x, Run d x 6 := by
  obtain ⟨s,le,ok⟩ := has_state (d/2)
  let b : Fin 2 := ⟨1,by decide⟩
  have accept := (edge_check s b).2.2 (by omega) rfl
  have h := six_of_sound (step s b ok) accept
  have e : 2*(d/2)+b.val=d := by change 2*(d/2)+1=d;omega
  rwa [e] at h

#print axioms at_least_six

end TM.Finite
