import TmBits

/-! Reduction for d = a*2^k+1 at all odd exponents k ≥ 7. -/

namespace TM

theorem complement (k r : Nat) (hr : r<2^k) :
    t (2^k-1-r) = (t r ^^ (k%2 == 1)) := by
  induction k generalizing r with
  | zero =>
    have : r=0 := by omega
    subst r; decide +kernel
  | succ k ih =>
    rw [Nat.pow_succ] at hr ⊢
    have e := ih (r/2) (by omega)
    have bit : (k.succ%2==1) = !(k%2==1) := by
      rcases Nat.mod_two_eq_zero_or_one k with h|h
      · rw [h,show k.succ%2=1 by omega]; rfl
      · rw [h,show k.succ%2=0 by omega]; rfl
    rw [bit]
    rcases Nat.mod_two_eq_zero_or_one r with p|p
    · rw [show 2^k*2-1-r=2*(2^k-1-r/2)+1 by omega,t_odd,e]
      have h := t_even (r/2)
      rw [show 2*(r/2)=r by omega] at h
      rw [h]
      cases t (r/2) <;> cases (k%2==1) <;> rfl
    · rw [show 2^k*2-1-r=2*(2^k-1-r/2) by omega,t_even,e]
      have h := t_odd (r/2)
      rw [show 2*(r/2)+1=r by omega] at h
      rw [h]
      cases t (r/2) <;> cases (k%2==1) <;> rfl

theorem small_clean {B z i : Nat} (p : Pow2 B) (y a : Nat) (hi : z+i<B) :
    t (z+B*y+i*(B*a+1)) = (t (z+i) ^^ t (y+i*a)) := by
  rw [show z+B*y+i*(B*a+1)=z+i+B*(y+i*a) by grind,t_block p hi]

theorem small_carry {B z i : Nat} (p : Pow2 B) (y a : Nat) (hi : B≤z+i)
    (hu : z+i<2*B) :
    t (z+B*y+i*(B*a+1)) = (t (z+i-B) ^^ t (y+i*a+1)) := by
  rw [show z+B*y+i*(B*a+1)=z+i+B*(y+i*a) by grind,
      show z+i+B*(y+i*a)=z+i-B+B*(y+i*a+1) by rw [Nat.mul_succ];omega,
      t_block p (by omega : z+i-B<B)]

theorem clean_transfer {B D n z y a : Nat}
    (p : Pow2 B) (p' : Pow2 D) (long : 128≤D)
    (short : n≤15) (no : z+n≤B) (hz : z<B)
    (run : Run (B*a+1) (z+B*y) n) :
    ∃ x, Run (D*a+1) x n := by
  obtain ⟨s,hs,he⟩ := two_blocks (U:=16) ⟨4,rfl⟩ z
  refine ⟨s+D*y,?_⟩
  intro i hi
  have hr := run i hi
  have co := he i (by omega)
  unfold diff at co
  rw [small_clean p y a (by omega : z+i<B),t_block p hz] at hr
  rw [small_clean p' y a (by omega : s+i<D),t_block p' (by omega : s<D)]
  revert hr co
  cases t z <;> cases t (z+i) <;> cases t s <;> cases t (s+i) <;>
    cases t y <;> cases t (y+i*a) <;> decide

theorem carry_colour {k l j : Nat} (hk : k%2=1) (hl : l%2=1)
    (j0 : 0<j) (jk : j≤2^k) (jl : j≤2^l) (y a i : Nat)
    (ik : i<2^k) (il : i<2^l) :
    t (2^k-j + 2^k*y + i*(2^k*a+1)) =
    t (2^l-j + 2^l*y + i*(2^l*a+1)) := by
  have p : Pow2 (2^k) := ⟨_,rfl⟩
  have p' : Pow2 (2^l) := ⟨_,rfl⟩
  by_cases h : i<j
  · rw [small_clean p y a (by omega : 2^k-j+i<2^k),
        small_clean p' y a (by omega : 2^l-j+i<2^l),
        show 2^k-j+i=2^k-1-(j-1-i) by omega,
        show 2^l-j+i=2^l-1-(j-1-i) by omega,
        complement k _ (by omega),complement l _ (by omega),hk,hl]
  · rw [small_carry p y a (by omega : 2^k≤2^k-j+i) (by omega),
        small_carry p' y a (by omega : 2^l≤2^l-j+i) (by omega),
        show 2^k-j+i-2^k=2^l-j+i-2^l by omega]

theorem scale_transfer {k l n a : Nat} (hk : k%2=1) (hl : l%2=1)
    (bk : 128≤2^k) (bl : 128≤2^l) (short : n≤15)
    (h : ∃ x, Run (2^k*a+1) x n) : ∃ x, Run (2^l*a+1) x n := by
  obtain ⟨x,hx⟩ := h
  let z := x%2^k
  let y := x/2^k
  have hz : z<2^k := Nat.mod_lt _ (by omega)
  have hr : Run (2^k*a+1) (z+2^k*y) n := by
    unfold z y
    rwa [Nat.mod_add_div]
  by_cases no : z+n≤2^k
  · exact clean_transfer ⟨k,rfl⟩ ⟨l,rfl⟩ bl short no hz hr
  let j := 2^k-z
  have hj : j<n := by unfold j;omega
  have jp : 0<j := by unfold j;omega
  have st : 2^k-j=z := by unfold j;omega
  have eq : ∀ i, i<n → t (z+2^k*y+i*(2^k*a+1)) = t (2^l-j+2^l*y+i*(2^l*a+1)) := by
    intro i hi
    have e := carry_colour hk hl jp (by omega) (by omega) y a i (by omega) (by omega)
    rwa [st] at e
  refine ⟨2^l-j+2^l*y,?_⟩
  intro i hi
  have e0 := eq 0 (by omega)
  simp only [Nat.zero_mul,Nat.add_zero] at e0
  rw [←eq i hi,hr i hi,e0]

end TM
