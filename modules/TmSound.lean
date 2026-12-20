import TmMachine
import TmBasic

namespace TM.Finite

def Matches (d x c w : Nat) : Prop :=
  ∀ i : Fin 5, diff ((i.val+1)*d+off c i.val) x = w.testBit i.val

def Sound (d s : Nat) : Prop :=
  ∀ c : Fin 24, ∀ w : Fin 32, has s c.val w.val = true →
    ∃ x, Matches d x c.val w.val

theorem initial_check :
    ∀ c : Fin 24, ∀ w : Fin 32, has 0 c.val w.val=true → ∃ x : Fin 16,
    ∀ i : Fin 5, diff (off c.val i.val) x.val=w.val.testBit i.val := by
  decide +kernel

theorem sound_zero : Sound 0 0 := by
  intro c w ok
  obtain ⟨x,e⟩ := initial_check c w ok
  refine ⟨x.val,?_⟩
  intro i
  simpa using e i

theorem diff_digit (x n r e : Nat) (he : e<2) :
    diff (2*n+r) (2*x+e) =
    (diff (n+(r+e)/2) x ^^ (r%2 == 1)) := by
  unfold diff
  rcases Nat.mod_two_eq_zero_or_one r with r0|r1
  · rcases Nat.eq_or_lt_of_le (show e≤1 by omega) with h|h
    · subst e
      rw [show 2*x+1+(2*n+r)=2*(x+(n+(r+1)/2))+1 by omega,t_odd,t_odd,r0]
      cases t x <;> cases t (x+(n+(r+1)/2)) <;> rfl
    · have h' : e=0 := by omega
      subst e
      rw [show 2*x+0+(2*n+r)=2*(x+(n+(r+0)/2)) by omega,Nat.add_zero,t_even,t_even,r0]
      simp
  · rcases Nat.eq_or_lt_of_le (show e≤1 by omega) with h|h
    · subst e
      rw [show 2*x+1+(2*n+r)=2*(x+(n+(r+1)/2)) by omega,t_odd,t_even,r1]
      cases t x <;> cases t (x+(n+(r+1)/2)) <;> rfl
    · have h' : e=0 := by omega
      subst e
      rw [show 2*x+0+(2*n+r)=2*(x+(n+(r+0)/2))+1 by omega,Nat.add_zero,t_even,t_odd,r1]
      cases t x <;> cases t (x+(n+(r+0)/2)) <;> rfl

theorem step_match (c : Fin 24) (b e : Fin 2) {d x w : Nat}
    (old : Matches d x (pa c.val b.val e.val) (w ^^^ val c.val b.val)) :
    Matches (2*d+b.val) (2*x+e.val) c.val w := by
  intro i
  have e1 := old i
  obtain ⟨shifted,word⟩ := (offset_check c b e).2 i
  rw [shifted,Nat.testBit_xor,word] at e1
  have eq : (i.val+1)*(2*d+b.val)+off c.val i.val =
      2*((i.val+1)*d)+(off c.val i.val+(i.val+1)*b.val) := by grind
  rw [eq,diff_digit _ _ _ _ e.isLt,e1,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem six_of_sound {d s : Nat} (ok : Sound d s) (accept : has s 0 0=true) :
    ∃ x, Run d x 6 := by
  obtain ⟨x,h⟩ := ok ⟨0,by decide⟩ ⟨0,by decide⟩ accept
  refine ⟨x,?_⟩
  intro i hi
  cases i with
  | zero => simp
  | succ i =>
    let j : Fin 5 := ⟨i,by omega⟩
    have e := h j
    change diff ((i+1)*d+off 0 i) x = Nat.testBit 0 i at e
    rw [show off 0 i=0 from start_offsets j, Nat.add_zero,Nat.zero_testBit] at e
    unfold diff at e
    revert e
    cases t x <;> cases t (x+(i+1)*d) <;> decide

end TM.Finite
