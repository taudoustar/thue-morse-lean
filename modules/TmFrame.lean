import TmPhase

/-!
 For q*d+c = Q*a+e, where one of c,e vanishes, comparison across q
 places becomes a local comparison of two first differences. 
-/

namespace TM

structure Form (q a c e R v : Nat) : Prop where
  odd : q%2=1
  pos : 0<a
  cop : Nat.Coprime q a
  radix : Pow2 R
  sides : c=0 ∨ e=0
  offset : (c+e)%2=1
  admissible : ∃ U, Pow2 U ∧ (a*U+e)%q=c%q
  suffix : (c+q*v)%R=e%R

def Local (q a c e R v h : Nat) : Prop :=
  ∃ z w j, j<q ∧ ∀ i, i<h →
    (z+i*v)%R+(c+e)<R ∧
    diff (c+e) ((z+i*v)%R) = diff a (w+(j+i*a)/q)

def Obstruction (a c e h Q d : Nat) : Prop :=
  ∀ y, ¬ ∀ i, i<h+1 → diff (c+e) (y+i*d) = diff a ((y+i*d+e)/Q)

theorem xor_transfer (b x y : Bool) :
    x=y ↔ (b ^^ x)=(b ^^ y) := by
  cases b <;> cases x <;> cases y <;> decide

theorem comparison {q a c e Q d : Nat} (s : c=0 ∨ e=0) (p : Pow2 Q)
    (eq : c+q*d=a*Q+e) (y i : Nat) :
    t (y+c+i*d) = t (y+c+(i+q)*d) ↔
    diff (c+e) (y+i*d) = diff a ((y+i*d+e)/Q) := by
  rw [← diff_high p, show y+c+(i+q)*d=(y+i*d+e)+Q*a by
    rw [Nat.add_mul,show y+c+(i*d+q*d) = y+i*d+(c+q*d) by omega,eq,Nat.mul_comm Q a]
    omega]
  unfold diff
  rw [show y+c+i*d=y+i*d+c by omega]
  rcases s with s|s
  · subst c
    rw [Nat.zero_add,Nat.add_zero,Bool.xor_comm (t (y+i*d))]
    exact xor_transfer _ _ _
  · subst e
    simp only [Nat.add_zero]
    exact xor_transfer _ _ _

theorem run_extend {d x q h : Nat} (hq : 0<q)
    (first : ∀ i, i<q → t (x+i*d)=false)
    (tail : ∀ i, i<h → t (x+i*d)=t (x+(i+q)*d)) :
    Run d x (q+h) := by
  have zero := first 0 hq
  rw [Nat.zero_mul,Nat.add_zero] at zero
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    rw [zero]
    by_cases h' : i<q
    · exact first i h'
    have hh := tail (i-q) (by omega)
    rw [Nat.sub_add_cancel (by omega : q≤i)] at hh
    rw [← hh]
    exact (ih (i-q) (by omega) (by omega)).trans zero

theorem run_move {d x n : Nat} (h : Run d x n) (c : Nat) :
    ∃ y, Run d (y+c) n := by
  let M := x + n*d + c
  let B := 2^M
  have big : M<B := Nat.lt_two_pow_self
  have p : Pow2 B := ⟨M,rfl⟩
  have xb : x<B := by unfold M at big; omega
  refine ⟨x+B-c,?_⟩
  rw [Nat.sub_add_cancel (show c≤x+B by unfold M at big; omega)]
  intro i hi
  have le := Nat.mul_le_mul_right d (Nat.le_of_lt hi)
  have lb : x+i*d<B := by unfold M at big; omega
  have l1 := t_block p lb 1
  have l2 := t_block p xb 1
  rw [Nat.mul_one] at l1 l2
  rw [show x+B+i*d=x+i*d+B by omega,l1,l2,h i hi]

theorem no_longer {q a c e h Q d : Nat} (s : c=0 ∨ e=0) (p : Pow2 Q)
    (eq : c+q*d=a*Q+e) (bad : Obstruction a c e h Q d) :
    ∀ x, ¬ Run d x (q+h+1) := by
  intro x run
  obtain ⟨y,hy⟩ := run_move run c
  apply bad y
  intro i hi
  apply (comparison s p eq y i).mp
  exact (hy i (by omega)).trans (hy (i+q) (by omega)).symm

theorem Form.residue {q a c e R v : Nat} (f : Form q a c e R v)
    {Q d : Nat} (dv : R ∣ Q) (eq : c+q*d=a*Q+e) : d%R=v%R := by
  apply cancel_coprime_l (f.radix.coprime f.odd)
  apply mod_cancel_l (z:=c)
  rw [eq,Nat.add_comm (a*Q),Nat.mul_comm a Q,step_mod (P:=a) dv e,f.suffix]

theorem Form.d_odd {q a c e R v : Nat} (f : Form q a c e R v)
    {Q d : Nat} (p : Pow2 Q) (big : 1<Q) (eq : c+q*d=a*Q+e) : d%2=1 := by
  have eq' := congrArg (fun n => n%2) eq
  change (c+q*d)%2 = (a*Q+e)%2 at eq'
  have hm := p.even big
  rw [Nat.add_mod, Nat.mul_mod, f.odd, Nat.one_mul, Nat.mod_mod,
      Nat.add_mod (a*Q), Nat.mul_mod a,hm,Nat.mul_zero,Nat.zero_mod,
      Nat.zero_add,Nat.mod_mod] at eq'
  have := f.offset
  omega

end TM
