import Std

/-!
  Thue--Morse, indexed from 0. The recurrence is parity of binary digit sum.
  All lengths count terms and "Exact" ranges over arbitrary natural starts.
-/

namespace TM

/-- A structurally recursive digit-parity evaluator with a step budget.
    It stops at zero, so computing t n only visits O(log n) digits. -/
def parity : Nat → Nat → Bool
  | 0, _ => false
  | k+1, n => if n=0 then false else parity k (n/2) ^^ (n%2 == 1)

def t (n : Nat) : Bool := parity n n

theorem parity_stable {n k l : Nat} (hk : n ≤ k) (hl : n ≤ l) :
    parity k n = parity l n := by
  induction k generalizing n l with
  | zero =>
    have : n=0 := by omega
    subst n
    cases l <;> simp [parity]
  | succ k ih =>
    cases l with
    | zero =>
      have : n=0 := by omega
      subst n
      simp [parity]
    | succ l =>
      rw [parity,parity]
      by_cases h : n=0
      · simp [h]
      rw [ih (n:=n/2) (l:=l) (by omega) (by omega)]

theorem t_rec (n : Nat) : t n = if n=0 then false else t (n/2) ^^ (n%2 == 1) := by
  cases n with
  | zero => rfl
  | succ n =>
    change parity (n+1) (n+1) = _
    rw [parity,parity_stable (n:=(n+1)/2) (k:=n) (l:=(n+1)/2) (by omega) (Nat.le_refl _)]
    rfl

def diff (b y : Nat) : Bool := t y ^^ t (y+b)
def Run (d x n : Nat) : Prop := ∀ i, i < n → t (x+i*d) = t x
def Exact (d n : Nat) : Prop :=
  (∃ x, Run d x n) ∧ ∀ x, ¬ Run d x (n+1)
def InfiniteOdd (n : Nat) : Prop :=
  ∀ bound, ∃ d, bound < d ∧ d%2 = 1 ∧ Exact d n
def Pow2 (B : Nat) : Prop := ∃ k : Nat, B = 2^k

theorem Pow2.pos {B : Nat} (h : Pow2 B) : 0 < B := by
  obtain ⟨k,rfl⟩ := h
  exact Nat.pow_pos (by decide)

theorem Pow2.mul {B D : Nat} (h : Pow2 B) (h' : Pow2 D) : Pow2 (B*D) := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨l,rfl⟩ := h'
  exact ⟨k+l,(Nat.pow_add _ _ _).symm⟩

theorem p2 : Pow2 2 := ⟨1,rfl⟩
theorem p4 : Pow2 4 := ⟨2,rfl⟩
theorem p8 : Pow2 8 := ⟨3,rfl⟩
theorem p32 : Pow2 32 := ⟨5,rfl⟩

theorem t_zero : t 0 = false := by rfl

theorem t_even (n : Nat) : t (2*n) = t n := by
  by_cases h : n = 0
  · rw [h]
  rw [t_rec,if_neg (by omega),show 2*n/2 = n by omega, show 2*n%2 = 0 by omega]
  simp

theorem t_odd (n : Nat) : t (2*n+1) = !(t n) := by
  rw [t_rec,if_neg (by omega),show (2*n+1)/2 = n by omega, show (2*n+1)%2 = 1 by omega]
  simp

theorem t_pair (n : Nat) : t (2*n) ≠ t (2*n+1) := by
  rw [t_even,t_odd]; simp

theorem t_block {B r : Nat} (p : Pow2 B) (hr : r < B) (u : Nat) :
    t (r + B*u) = (t r ^^ t u) := by
  obtain ⟨k,rfl⟩ := p
  induction k generalizing r with
  | zero =>
    have : r = 0 := by omega
    simp [this,t_zero]
  | succ k ih =>
    rw [Nat.pow_succ] at hr ⊢
    have he := ih (r:=r/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one r with h|h
    · rw [show r+2^k*2*u = 2*(r/2+2^k*u) by rw [Nat.mul_right_comm (2^k) 2 u]; omega,
         t_even, he, ← t_even (r/2), show 2*(r/2) = r by omega]
    · rw [show r+2^k*2*u = 2*(r/2+2^k*u)+1 by rw [Nat.mul_right_comm (2^k) 2 u]; omega,
         t_odd, he, show t r = !(t (r/2)) from
             (congrArg t (show r = 2*(r/2)+1 by omega)).trans (t_odd _)]
      cases t (r/2) <;> cases t u <;> rfl

theorem xor_cancel (x y z : Bool) : ((x ^^ z) ^^ (y ^^ z)) = (x ^^ y) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem diff_mod {B : Nat} (p : Pow2 B) (b x : Nat) (hr : x%B + b < B) :
    diff b x = diff b (x%B) := by
  unfold diff
  have hx := Nat.mod_add_div x B
  have h1 := t_block p (Nat.mod_lt x p.pos) (x/B)
  have h2 := t_block p hr (x/B)
  rw [hx] at h1
  rw [show x%B+b+B*(x/B)=x+b by omega] at h2
  rw [h1,h2,xor_cancel]

theorem diff_high {B : Nat} (p : Pow2 B) (a x : Nat) :
    diff (B*a) x = diff a (x/B) := by
  unfold diff
  have hx := Nat.mod_add_div x B
  have h1 := t_block p (Nat.mod_lt x p.pos) (x/B)
  have h2 := t_block p (Nat.mod_lt x p.pos) (x/B+a)
  rw [hx] at h1
  rw [Nat.mul_add, ← Nat.add_assoc,hx] at h2
  rw [h1,h2,Bool.xor_comm (t (x%B)),Bool.xor_comm (t (x%B)),xor_cancel]

theorem diff_even (u : Nat) : diff 1 (2*u) = true := by
  unfold diff
  rw [t_even,t_odd]
  cases t u <;> rfl

theorem diff_odd (u : Nat) : diff 1 (2*u+1) = !(diff 1 u) := by
  unfold diff
  rw [t_odd,show 2*u+1+1=2*(u+1) by omega,t_even]
  cases t u <;> cases t (u+1) <;> rfl

theorem run_mono {x d n m : Nat} (h : Run d x n) (le : m ≤ n) : Run d x m :=
  fun i hi => h i (by omega)

theorem exact_iff {d n : Nat} :
    Exact d n ↔ (∃ x, Run d x n) ∧ ∀ x L, Run d x L → L ≤ n := by
  constructor
  · intro h
    refine ⟨h.1, fun x L r => ?_⟩
    apply Nat.le_of_not_lt
    intro hL
    exact h.2 x (run_mono r (by omega))
  · intro h
    exact ⟨h.1, fun x r => Nat.not_succ_le_self n (h.2 x (n+1) r)⟩

theorem exact_unique {d m n : Nat} (hm : Exact d m) (hn : Exact d n) : m = n := by
  rw [exact_iff] at hm hn
  obtain ⟨x,rx⟩ := hm.1
  obtain ⟨y,ry⟩ := hn.1
  exact Nat.le_antisymm (hn.2 x m rx) (hm.2 y n ry)

end TM
