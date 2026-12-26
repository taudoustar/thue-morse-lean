import Std

/-!
  Two equal base-B digits give a short witness for every odd target q+4.
  This standalone file uses elementary lemmas from the Thue-Morse
  classification at taudoustar/thue-morse-lean, commit f972bdc.
  The additional results start at the namespace Twin below.
  Check with Lean 4.24.0 using: lean TmFollowup.lean
-/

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

-- Imported elementary lemmas from the previous classification.

theorem two_digits_lt {P D r K : Nat} (hr : r<K) (hp : P<D) : r+K*P<K*D := by
  have h := Nat.mul_le_mul_left K (show P+1 ≤ D from hp)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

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

theorem div_upper {u v k Q : Nat} (p : 0<Q) (h : v≤u+k*Q) :
    v/Q ≤ u/Q+k := by
  rw [← Nat.add_mul_div_right u k p]
  exact Nat.div_le_div_right h

theorem div_lower {u v k Q : Nat} (p : 0<Q) (h : u+k*Q ≤ v) :
    u/Q+k ≤ v/Q := by
  rw [← Nat.add_mul_div_right u k p]
  exact Nat.div_le_div_right h

theorem diff_one_mod4 {u : Nat} (h : u%4=1) : diff 1 u=false := by
  rw [diff_mod p4 _ u (by omega),h]
  decide +kernel

theorem diff_one_mod2 {u : Nat} (h : u%2=0) : diff 1 u=true := by
  have e := diff_even (u/2)
  rw [show 2*(u/2)=u by omega] at e
  exact e

def height (y d e Q i : Nat) := (y+i*d+e)/Q

theorem forced_up {d y h Q e a : Nat} (od : d%2=1)
    (eq : ∀ i, i<h+1 → diff 1 (y+i*d) = diff a ((y+i*d+e)/Q))
    (i : Nat) (hi : i<h)
    (hot : (y+i*d)%4=1 ∨ (y+(i+1)*d)%4=1) :
    height y d e Q i < height y d e Q (i+1) := by
  have neq : diff 1 (y+i*d) ≠ diff 1 (y+(i+1)*d) := by
    rw [Nat.succ_mul] at hot ⊢
    rcases hot with hot|hot
    · rw [diff_one_mod4 hot,diff_one_mod2 (by omega : (y+(i*d+d))%2=0)]
      decide
    · rw [diff_one_mod4 hot,diff_one_mod2 (by omega : (y+i*d)%2=0)]
      decide
  rw [eq i (by omega),eq (i+1) (by omega)] at neq
  have le : height y d e Q i ≤ height y d e Q (i+1) := by
    apply Nat.div_le_div_right
    rw [Nat.succ_mul]
    omega
  exact Nat.lt_of_le_of_ne le (fun he => neq (congrArg (diff a) he))

theorem obstruction4 {d Q c e : Nat} (a : Nat) (one : c+e=1)
    (od : d%2=1) (ratio : 4*d<Q) : Obstruction a c e 4 Q d := by
  intro y eq
  rw [one] at eq
  have up := forced_up od eq
  have top : height y d e Q 4 ≤ height y d e Q 0 + 1 :=
    div_upper (by omega) (by omega)
  have mid : height y d e Q 1 ≤ height y d e Q 3 :=
    Nat.div_le_div_right (by omega)
  have inc : ∀ i, height y d e Q i ≤ height y d e Q (i+1) := by
    intro i
    apply Nat.div_le_div_right
    rw [Nat.succ_mul]
    omega
  have s0 := inc 0
  have s1 := inc 1
  have s2 := inc 2
  have s3 := inc 3
  have r : y%4=1 ∨ (y+d)%4=1 ∨ (y+2*d)%4=1 ∨ (y+3*d)%4=1 := by omega
  rcases r with r|r|r|r
  · have a := up 0 (by decide) (by omega)
    have b := up 3 (by decide) (by omega)
    simp only [Nat.reduceAdd] at a b s0 s1 s2 s3
    omega
  · have a := up 0 (by decide) (by omega)
    have b := up 1 (by decide) (by omega)
    simp only [Nat.reduceAdd] at a b s0 s1 s2 s3
    omega
  · have a := up 1 (by decide) (by omega)
    have b := up 2 (by decide) (by omega)
    simp only [Nat.reduceAdd] at a b s0 s1 s2 s3
    omega
  · have a := up 2 (by decide) (by omega)
    have b := up 3 (by decide) (by omega)
    simp only [Nat.reduceAdd] at a b s0 s1 s2 s3
    omega


/-! The new explicit constructions. -/
namespace Twin

theorem radix_mod {B : Nat} (p : Pow2 B) (large : 8 ≤ B) : B%8=0 := by
  obtain ⟨k,rfl⟩ := p
  have h : 3≤k := (Nat.pow_le_pow_iff_right (a:=2) (by decide : 1<2)).mp large
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)

theorem choose {d : Nat} (hd : d%2=1) :
    0<(12-d%8)%8 ∧ (12-d%8)%8<8 ∧ ((12-d%8)%8+d)%8=4 := by
  omega

theorem twin_body {B q D c d x : Nat} (pb : Pow2 B)
    (hb : B=1+q*D) (hc : c<D) (hd : d=D*(B+1))
    (hx : x+d=2*(B*B)+c*(B+1)) :
    ∀ i, 1≤i → i≤q → t (x+i*d)=true := by
  intro i hi hq
  cases i with
  | zero => omega
  | succ i =>
    let M := c+i*D
    have hl : M<B := by
      have hh := Nat.mul_le_mul_right D hq
      rw [Nat.succ_mul] at hh
      unfold M
      omega
    have ha : x+(i+1)*d=(M+B*M)+(B*B)*2 := by
      rw [Nat.succ_mul, show x+(i*d+d)=x+d+i*d by omega, hx, hd]
      unfold M
      grind
    rw [ha,t_block (pb.mul pb) (two_digits_lt hl hl),t_block pb hl,Bool.xor_self]
    decide +kernel

theorem first_links {q Q d x c : Nat} (pq : Pow2 Q) (mq : Q%8=0)
    (eq : 1+q*d=Q) (od : d%2=1) (hd : 4*d<Q)
    (hc : 0<c) (hcd : c<d) (hm : (c+d)%8=4) (hx : x+d=2*Q+c) :
    ∀ i, i<4 → t (x+i*d)=t (x+(i+q)*d) := by
  intro i hi
  have z : 1≤x := by omega
  let y := x-1
  have hh : x=y+1 := by unfold y; omega
  have he : 1+q*d=1*Q+0 := by omega
  rw [hh]
  apply (comparison (c:=1) (e:=0) (Or.inr rfl) pq he y i).mpr
  simp only [Nat.add_zero]
  have split : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases split with rfl|rfl|rfl|rfl
  · rw [diff_one_mod4 (by omega : (y+0*d)%4=1),
      Nat.div_eq_of_lt_le (k:=1) (by omega : 1*Q≤y+0*d) (by omega)]
    decide +kernel
  · rw [diff_one_mod2 (by omega : (y+1*d)%2=0),
      Nat.div_eq_of_lt_le (k:=2) (by omega : 2*Q≤y+1*d) (by omega)]
    decide +kernel
  · have h : (y+2*d)%8=3 := by omega
    rw [diff_mod p8 1 (y+2*d) (by omega),h,
      Nat.div_eq_of_lt_le (k:=2) (by omega : 2*Q≤y+2*d) (by omega)]
    decide +kernel
  · rw [diff_one_mod2 (by omega : (y+3*d)%2=0),
      Nat.div_eq_of_lt_le (k:=2) (by omega : 2*Q≤y+3*d) (by omega)]
    decide +kernel

theorem join_body {d x q : Nat} (hq : 5≤q)
    (body : ∀ i, 1≤i → i≤q → t (x+i*d)=true)
    (joins : ∀ i, i<4 → t (x+i*d)=t (x+(i+q)*d)) :
    Run d x (q+4) := by
  have hx := joins 0 (by decide)
  simp only [Nat.zero_add,Nat.zero_mul,Nat.add_zero,body q (by omega) (by omega)] at hx
  intro i hi
  by_cases e : i=0
  · simp [e]
  rw [hx]
  by_cases l : i≤q
  · exact body i (by omega) l
  have r := joins (i-q) (by omega)
  rw [Nat.sub_add_cancel (by omega : q≤i)] at r
  exact r.symm.trans (body _ (by omega) (by omega))

/-- The two equal digits are shifted by this number. -/
def digit (d : Nat) : Nat := (12-d%8)%8

def witness (B d : Nat) : Nat := 2*(B*B)-d+digit d*(B+1)

/-- The precise lower witness and a bound over every natural starting point. -/
theorem twin_spec {q B D : Nat} (hq : 5≤q) (p : Pow2 B)
    (eq : B=1+q*D) (big : 8≤D) :
    let d := D*(B+1)
    d%2=1 ∧ Run d (witness B d) (q+4) ∧ Exact d (q+4) := by
  let d := D*(B+1)
  let c := digit d
  let x := witness B d
  let Q := B*B
  have hB : 8≤B := by
    have h := Nat.mul_le_mul_right D (show 1≤q by omega)
    rw [Nat.one_mul] at h
    omega
  have pd : Pow2 Q := p.mul p
  have huge : 8≤Q := by
    have h := Nat.mul_le_mul_left B (show 1≤B by omega)
    rw [Nat.mul_one] at h
    unfold Q
    omega
  have mq := radix_mod pd huge
  have mb := radix_mod p hB
  have primary : 1+q*d=Q := by
    unfold d Q
    rw [eq]
    grind
  have od : d%2=1 := by
    have h : (q*d)%2=1 := by omega
    rw [Nat.mul_mod] at h
    by_cases z : d%2=0
    · simp [z] at h
    omega
  have ratio : 4*d<Q := by
    have h := Nat.mul_le_mul_right d hq
    omega
  have hspec : 0<c ∧ c<8 ∧ (c+d)%8=4 := choose od
  have small : c<D := by omega
  have hpos : 0<c*(B+1) := Nat.mul_pos hspec.1 (by omega)
  have lt : c*(B+1)<d := Nat.mul_lt_mul_of_pos_right small (by omega)
  have tail : (c*(B+1)+d)%8=4 := by
    have m0 : c*B%8=0 := by rw [Nat.mul_mod,mb]; simp
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have xx : x+d=2*Q+c*(B+1) := by
    change 2*Q-d+c*(B+1)+d=_
    omega
  have r : Run d x (q+4) :=
    join_body hq (twin_body p eq small rfl xx)
      (first_links pd mq primary od ratio hpos lt tail xx)
  have he : 1+q*d=1*Q+0 := by omega
  exact ⟨od,r,⟨x,r⟩,no_longer (c:=1) (e:=0) (Or.inr rfl) pd he
        (obstruction4 1 rfl od ratio)⟩

/-- Every power of two Y >= 16 gives a cubic difference for length Y+5. -/
theorem power_plus_five {Y : Nat} (p : Pow2 Y) (hy : 16≤Y) :
    let d := (Y-1)*(Y*Y+1)
    d%2=1 ∧ d<(Y+5)^3 ∧ Run d (witness (Y*Y) d) (Y+5) ∧ Exact d (Y+5) := by
  have he : Y*Y=1+(Y+1)*(Y-1) := by
    have big : 0<Y*Y := Nat.mul_pos (by omega) (by omega)
    rw [Nat.mul_sub,Nat.mul_one,Nat.add_mul,Nat.one_mul]
    omega
  have main := twin_spec (q:=Y+1) (D:=Y-1) (by omega) (p.mul p) he (by omega)
  have lt : (Y-1)*(Y*Y+1)<(Y+5)^3 := by
    have a : Y*Y+1<(Y+5)*(Y+5) := by
      rw [Nat.add_mul,Nat.mul_add]
      omega
    rw [show (Y+5)^3=(Y+5)*((Y+5)*(Y+5)) by
      rw [Nat.pow_succ,Nat.pow_two,Nat.mul_comm]]
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right (Y*Y+1) (by omega : Y-1≤Y+5))
      (Nat.mul_lt_mul_of_pos_left a (by omega))
  exact ⟨main.1,lt,main.2⟩

theorem example_69 : Exact 258111 69 :=
  (power_plus_five (Y:=64) ⟨6,rfl⟩ (by decide)).2.2.2

theorem example_261 : Exact 16711935 261 :=
  (power_plus_five (Y:=256) ⟨8,rfl⟩ (by decide)).2.2.2

theorem oddCoprime {m : Nat} (hm : m%2 = 1) : Nat.Coprime m 2 := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,hm,Nat.gcd_one_left]

theorem mod_mul_r {x y m : Nat} (h : x%m = y%m) (z : Nat) :
    x*z%m = y*z%m := by
  rw [← Nat.mod_mul_mod, h, Nat.mod_mul_mod]

theorem mod_cancel_r {x y m z : Nat} (h : (x+z)%m=(y+z)%m) :
    x%m=y%m := by
  obtain ⟨u,v,h⟩ := Nat.mod_eq_mod_iff.mp h
  exact Nat.mod_eq_mod_iff.mpr ⟨u,v,by omega⟩

theorem mod_cancel_l {x y m z : Nat} (h : (z+x)%m=(z+y)%m) :
    x%m=y%m := by
  rw [Nat.add_comm z x, Nat.add_comm z y] at h
  exact mod_cancel_r h

theorem cancel_coprime_aux {x y m a : Nat} (cp : Nat.Coprime m a)
    (h : x*a%m=y*a%m) (le : x ≤ y) : x%m=y%m := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_mul] at h
  have hz : 0%m=z*a%m := mod_cancel_l (z:=x*a) (by rw [Nat.add_zero]; exact h)
  rw [Nat.zero_mod] at hz
  have : m ∣ z := cp.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hz.symm)
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd this, Nat.add_zero,Nat.mod_mod]

theorem cancel_coprime {x y m a : Nat} (cp : Nat.Coprime m a)
    (h : x*a%m=y*a%m) : x%m=y%m := by
  rcases Nat.le_total x y with le|le
  · exact cancel_coprime_aux cp h le
  · exact (cancel_coprime_aux cp h.symm le).symm

theorem cancel_coprime_l {x y m a : Nat} (cp : Nat.Coprime m a)
    (h : a*x%m=a*y%m) : x%m=y%m := by
  rw [Nat.mul_comm a x, Nat.mul_comm a y] at h
  exact cancel_coprime cp h


/-- A finite version of the collision principle with an explicit bound. -/
theorem collide_bounded (n : Nat) (f : Nat → Nat)
    (h : ∀ i, i≤n → f i<n) :
    ∃ i j, i<j ∧ j≤n ∧ f i=f j := by
  induction n generalizing f with
  | zero => have := h 0 (by decide); omega
  | succ n ih =>
    by_cases e : ∃ i, i≤n ∧ f i=f (n+1)
    · obtain ⟨i,le,eq⟩ := e
      exact ⟨i,n+1,by omega,by omega,eq⟩
    have avoid : ∀ i, i≤n → f i≠f (n+1) := fun i hi eq => e ⟨i,hi,eq⟩
    let g := fun i => if f i<f (n+1) then f i else f i-1
    have hg : ∀ i, i≤n → g i<n := by
      intro i hi
      have h1 := avoid i hi
      have h2 := h i (by omega)
      have h3 := h (n+1) (by omega)
      unfold g
      split <;> omega
    obtain ⟨i,j,lt,le,eq⟩ := ih g hg
    have a := avoid i (by omega)
    have b := avoid j le
    refine ⟨i,j,lt,by omega,?_⟩
    unfold g at eq
    split at eq <;> split at eq <;> omega

theorem period_bound {q : Nat} (odd : q%2=1) :
    ∃ k : Nat, 0<k ∧ k≤q ∧ 2^k%q=1%q := by
  have hq : q>0 := by omega
  obtain ⟨i,j,lt,le,eq⟩ := collide_bounded q (fun i => 2^i%q) (fun i _ => Nat.mod_lt _ hq)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  refine ⟨k,by omega,by omega,?_⟩
  apply cancel_coprime_l ((oddCoprime odd).pow_right i)
  rw [Nat.mul_one, ← Nat.pow_add]
  exact eq.symm

theorem next_power (x : Nat) (hx : 0<x) :
    ∃ k : Nat, x<2^k ∧ 2^k≤2*x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x=1
    · exact ⟨1,by omega,by omega⟩
    obtain ⟨k,lo,hi⟩ := ih (x/2) (by omega) (by omega)
    refine ⟨k+1,?_,?_⟩ <;> rw [Nat.pow_succ] <;> omega

theorem find_radix {q : Nat} (hq : 5≤q) (odd : q%2=1) :
    ∃ B D : Nat, Pow2 B ∧ B=1+q*D ∧ 8≤D ∧ B≤(16*q)*2^q := by
  obtain ⟨m,lo,hi⟩ := next_power (8*q) (by omega)
  obtain ⟨k,hk,le,eq⟩ := period_bound odd
  have power : ∀ r : Nat, 2^(k*r)%q=1%q := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,Nat.pow_add,mod_mul_r ih,Nat.one_mul,eq]
  let e := k*(m/k+1)
  have bounds : m≤e ∧ e≤m+q := by
    have h := Nat.mod_add_div m k
    have h' := Nat.mod_lt m hk
    unfold e
    rw [Nat.mul_succ]
    omega
  have high : 2^e ≤ 16*q*2^q := by
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) bounds.2)
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have low : 8*q<2^e :=
    Nat.lt_of_lt_of_le lo (Nat.pow_le_pow_right (by decide) bounds.1)
  have he : (2^e)%q=1 := by
    rw [show 2^e%q=1%q from power _,Nat.mod_eq_of_lt (by omega : 1<q)]
  have rel : 1+q*(2^e/q)=2^e := by
    have r := Nat.mod_add_div (2^e) q
    rwa [he] at r
  refine ⟨2^e,2^e/q,⟨e,rfl⟩,rel.symm,?_,high⟩
  apply (Nat.le_of_not_lt _)
  intro bad
  have l := Nat.mul_le_mul_left q (show 2^e/q≤7 by omega)
  rw [Nat.mul_comm q 7] at l
  omega

/-- A difference of at most 2q + O(log q) bits for every odd q >= 5. -/
theorem short_odd {q : Nat} (hq : 5≤q) (odd : q%2=1) :
    ∃ d, d%2=1 ∧ d<256*q*4^q ∧ Exact d (q+4) := by
  obtain ⟨B,D,p,eq,hd,ub⟩ := find_radix hq odd
  have s := twin_spec hq p eq hd
  refine ⟨D*(B+1),s.1,?_,s.2.2⟩
  have base : 1+q*(D*(B+1))=B*B := by
    rw [eq]
    grind
  have b := Nat.mul_le_mul ub ub
  have mult : q*(256*q*4^q)=16*q*2^q*(16*q*2^q) := by
    rw [show 4^q=2^q*2^q by rw [← Nat.mul_pow]]
    grind
  apply (Nat.mul_lt_mul_left (by omega : 0<q)).mp
  rw [mult]
  omega

#print axioms short_odd

#print axioms twin_spec
#print axioms power_plus_five
#print axioms example_69
#print axioms example_261

end Twin
end TM

/-!
  All starts of longest monochromatic progressions at differences 2^k ± 1.
  The binary coloring t, Run and Exact are defined above.
  No library other than Lean's Std is needed.
-/
namespace TM.Starts

def Match (B Q : Nat) := ∀ j, j<Q → (t (B+j) ^^ t j)=t B

theorem same_parity {u : Nat} (h : t u=t (u+1)) : u%2=1 := by
  by_cases e : u%2=0
  · have d := t_pair (u/2)
    rw [show 2*(u/2)=u by omega] at d
    exact False.elim (d h)
  omega

theorem opp_even {u : Nat} (e : u%2=0) : t (u+1)= !(t u) := by
  have h := diff_one_mod2 e
  unfold diff at h
  revert h
  cases t u <;> cases t (u+1) <;> decide

theorem match_parity {B Q : Nat} (h : Match B Q) (l : 3≤Q) : B%2=0 := by
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  rw [show t 1=true by decide +kernel,Bool.xor_true] at h1
  rw [show t 2=true by decide +kernel,Bool.xor_true] at h2
  have r : t (B+1)=t (B+1+1) := by simpa using h1.trans h2.symm
  have := same_parity r
  omega

theorem halve {B Q : Nat} : Match (2*B) (2*Q) ↔ Match B Q := by
  constructor
  · intro h j hj
    have a := h (2*j) (by omega)
    rwa [← Nat.mul_add,t_even,t_even,t_even] at a
  · intro h j hj
    have a := h (j/2) (by omega)
    rw [t_even]
    rcases Nat.mod_two_eq_zero_or_one j with e|e
    · rw [show j=2*(j/2) by omega,← Nat.mul_add,t_even,t_even]
      exact a
    · rw [show j=2*(j/2)+1 by omega,← Nat.add_assoc,← Nat.mul_add,t_odd,t_odd]
      simpa using a

theorem match_iff {R : Nat} (p : Pow2 R) (B : Nat) :
    Match B (2*R) ↔ ∃ H, B=R*H ∧ diff 1 H=true := by
  obtain ⟨k,rfl⟩ := p
  induction k generalizing B with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one,Nat.one_mul,exists_eq_left']
    constructor
    · intro h
      have v := h 1 (by omega)
      rw [show t 1=true by decide +kernel] at v
      unfold diff
      revert v
      cases t (B+1) <;> cases t B <;> decide
    · intro h j hj
      unfold diff at h
      rcases show j=0 ∨ j=1 by omega with e|e
      · simp [e,t_zero]
      · rw [e,show t 1=true by decide +kernel]
        revert h
        cases t (B+1) <;> cases t B <;> decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2]
    constructor
    · intro h
      have pos := Nat.pow_pos (n:=k) (by decide : 0<2)
      have even := match_parity h (by omega)
      have eq : B=2*(B/2) := by omega
      rw [eq,halve] at h
      obtain ⟨H,he,d⟩ := (ih _).mp h
      exact ⟨H,by rw [Nat.mul_assoc,← he]; omega,d⟩
    · rintro ⟨H,rfl,d⟩
      rw [Nat.mul_assoc,halve]
      exact (ih _).mpr ⟨H,rfl,d⟩

theorem complement {Q : Nat} (p : Pow2 Q) (j : Nat) (hj : j<Q) :
    t (Q-1-j)=(t (Q-1) ^^ t j) := by
  obtain ⟨k,rfl⟩ := p
  induction k generalizing j with
  | zero =>
    have e : j=0 := by omega
    simp [e,t_zero]
  | succ k ih =>
    rw [Nat.pow_succ] at hj ⊢
    rw [show 2^k*2-1=2*(2^k-1)+1 by omega,t_odd]
    have e := ih (j/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have tj : t j=t (j/2) := by
        have v := t_even (j/2)
        rwa [show 2*(j/2)=j by omega] at v
      rw [show 2*(2^k-1)+1-j=2*(2^k-1-j/2)+1 by omega,t_odd,e,tj]
      simp
    · have tj : t j= !(t (j/2)) := by
        have v := t_odd (j/2)
        rwa [show 2*(j/2)+1=j by omega] at v
      rw [show 2*(2^k-1)+1-j=2*(2^k-1-j/2) by omega,t_even,e,tj]
      simp

theorem endcolor (k : Nat) : t (2^k-1)=(k%2==1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have pos : 0<2^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,show 2^k*2-1=2*(2^k-1)+1 by omega,t_odd,ih]
    simp only [Bool.not_eq_eq_eq_not]
    rcases Nat.mod_two_eq_zero_or_one k with e|e
    · rw [e,show (k+1)%2=1 by omega]; rfl
    · rw [e,show (k+1)%2=0 by omega]; rfl

structure Scale (R Q : Nat) : Prop where
  half : Pow2 R
  big : 2≤R
  eq : Q=2*R

theorem Scale.size {R Q : Nat} (p : Scale R Q) : 4≤Q := by
  have := p.big
  rw [p.eq];omega

theorem Scale.dy {R Q : Nat} (p : Scale R Q) : Pow2 Q := p.eq ▸ (p2.mul p.half)

def step (Q : Nat) (plus : Bool) := if plus then Q+1 else Q-1
def low (Q : Nat) (plus : Bool) := if plus then 0 else Q-1
def width (plus : Bool) := if plus then 1 else 2
def beginAt (Q : Nat) (plus : Bool) (B : Nat) := low Q plus + Q*B
def flip (Q : Nat) (plus : Bool) := if plus then false else t (Q-1)

variable {R Q B : Nat}

theorem inside (p : Scale R Q) (s : Bool) (B j : Nat) (hj : j<Q) :
    t (beginAt Q s B+j*step Q s) = (t (B+j) ^^ t j ^^ flip Q s) := by
  cases s
  · simp only [beginAt,low,step,flip,Bool.false_eq_true,if_false]
    rw [show Q-1+Q*B+j*(Q-1)=Q-1-j+Q*(B+j) by
          rw [Nat.mul_sub,Nat.mul_one,Nat.mul_add,Nat.mul_comm j Q]
          have h := Nat.mul_le_mul_right j (by omega : 1≤Q)
          omega, t_block p.dy (by omega : Q-1-j<Q),complement p.dy j hj]
    cases t (Q-1) <;> cases t j <;> cases t (B+j) <;> rfl
  · simp only [beginAt,low,step,flip,if_true,Nat.zero_add]
    rw [show Q*B+j*(Q+1)=j+Q*(B+j) by grind,t_block p.dy hj]
    simp [Bool.xor_comm]

theorem center (p : Scale R Q) (s : Bool) (B : Nat) :
    t (beginAt Q s B)=(t B ^^ flip Q s) := by
  have h := inside p s B 0 (by have := p.size;omega)
  simpa [t_zero] using h

theorem uncancel {a b c : Bool} (h : (a ^^ c)=(b ^^ c)) : a=b := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

theorem center_match (p : Scale R Q) (s : Bool) (B : Nat) :
    Run (step Q s) (beginAt Q s B) Q ↔ Match B Q := by
  unfold Run Match
  simp only [center p s]
  constructor
  · intro h j hj
    have u := h j hj
    rw [inside p s _ _ hj] at u
    exact uncancel u
  · intro h j hj
    rw [inside p s _ _ hj,h j hj]

theorem next (Q : Nat) (s : Bool) (B : Nat) :
    beginAt Q s B+Q*step Q s = beginAt Q s (B+step Q s) := by
  unfold beginAt
  rw [Nat.mul_add,Nat.add_assoc]

theorem shift_run {d x n : Nat} (run : Run d x n) (i l : Nat) (h : i+l≤n) :
    Run d (x+i*d) l := by
  intro j hj
  rw [Nat.add_assoc,← Nat.add_mul,run (i+j) (by omega),run i (by omega)]

theorem pick_boundary (p : Scale R Q) (s : Bool) (x : Nat) :
    ∃ r B, r<Q ∧ x+r*step Q s=beginAt Q s B := by
  have q := p.size
  have e := Nat.mod_add_div x Q
  have sm := Nat.mod_lt x (by omega : 0<Q)
  cases s
  · simp only [beginAt,low,step,Bool.false_eq_true,if_false]
    by_cases h : x%Q=Q-1
    · exact ⟨0,x/Q,by omega,by omega⟩
    · refine ⟨x%Q+1,x/Q+x%Q,by omega,?_⟩
      rw [Nat.succ_mul,Nat.mul_sub,Nat.mul_one,Nat.mul_add,Nat.mul_comm (x%Q) Q]
      have le := Nat.mul_le_mul_right (x%Q) (by omega : 1≤Q)
      omega
  · simp only [beginAt,low,step,if_true,Nat.zero_add]
    by_cases h : x%Q=0
    · exact ⟨0,x/Q,by omega,by omega⟩
    · refine ⟨Q-x%Q,x/Q+(Q-x%Q)+1,by omega,?_⟩
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one,Nat.mul_add,
          Nat.mul_comm (Q-x%Q) Q]
      omega

/-- At the k-th sample before a block boundary, read off the high and low digits. -/
theorem before (p : Scale R Q) (s : Bool) {x k : Nat} (lo : 1≤k) (hi : k≤Q)
    (eq : x+k*step Q s=beginAt Q s B) :
    ∃ z, B+1=z+k+(if s then 2 else 0) ∧
       t x=(t z ^^ t (if s then Q-k else k-1)) := by
  have q := p.size
  have div := Nat.mod_add_div x Q
  have lt := Nat.mod_lt x (show 0<Q by omega)
  have col := t_block p.dy lt (x/Q)
  rw [div,Bool.xor_comm] at col
  refine ⟨x/Q,?_⟩
  cases s
  · simp only [step,beginAt,low,Bool.false_eq_true,if_false] at eq ⊢
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm k Q] at eq
    have l := Nat.mul_le_mul_right k (by omega : 1≤Q)
    have e : B+1=x/Q+k := by
      by_cases e1 : B+1 < x/Q+k
      · have h := Nat.mul_le_mul_left Q (by omega : B+2≤x/Q+k)
        rw [Nat.mul_add,Nat.mul_add] at h
        omega
      by_cases e2 : x/Q+k < B+1
      · have h := Nat.mul_le_mul_left Q (by omega : x/Q+k≤B)
        rw [Nat.mul_add] at h
        omega
      omega
    have h := congrArg (Q*·) e
    simp only [Nat.mul_add,Nat.mul_one] at h
    exact ⟨e,by rw [← show x%Q=k-1 by omega];exact col⟩
  · simp only [step,beginAt,low,if_true,Nat.zero_add] at eq ⊢
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm k Q] at eq
    have e : B=x/Q+k+1 := by
      by_cases e1 : B < x/Q+k+1
      · have h := Nat.mul_le_mul_left Q (by omega : B≤x/Q+k)
        rw [Nat.mul_add] at h
        omega
      by_cases e2 : x/Q+k+1 < B
      · have h := Nat.mul_le_mul_left Q (by omega : x/Q+k+2≤B)
        rw [Nat.mul_add,Nat.mul_add] at h
        omega
      omega
    have h := congrArg (Q*·) e
    simp only [Nat.mul_add,Nat.mul_one] at h
    exact ⟨by omega,by rw [← show x%Q=Q-k by omega];exact col⟩

theorem past_run (p : Scale R Q) (s : Bool) {x r n k : Nat}
    (run : Run (step Q s) x n) (eq : x+r*step Q s=beginAt Q s B)
    (hr : r<n) (hk : 1≤k) (lk : k≤r) (sk : k≤Q) :
    ∃ z, B+1=z+k+(if s then 2 else 0) ∧
       (t B ^^ flip Q s)=(t z ^^ t (if s then Q-k else k-1)) := by
  have e : x+(r-k)*step Q s+k*step Q s=beginAt Q s B := by
    rw [Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel lk,eq]
  obtain ⟨z,hz,h⟩ := before p s hk sk e
  rw [run _ (by omega),← run r hr,eq,center p s] at h
  exact ⟨z,hz,h⟩

theorem no_cross (p : Scale R Q) (s : Bool) {x r n : Nat}
    (run : Run (step Q s) x n) (eq : x+r*step Q s=beginAt Q s B)
    (hr : r+3≤n) (le : 3≤r) : False := by
  have q := p.size
  have rw0 := shift_run run r 3 hr
  rw [eq] at rw0
  have even : B%2=0 := by
    apply match_parity (Q:=3) _ (by decide)
    intro j hj
    have h := rw0 j hj
    rw [inside p s _ _ (by omega),center p s] at h
    exact uncancel h
  obtain ⟨z,hz,h⟩ := past_run p s (k:=3) run eq (by omega) (by omega) le (by omega)
  obtain ⟨y,hy,h'⟩ := past_run p s (k:=2) run eq (by omega) (by omega) (by omega) (by omega)
  have l : t (if s then Q-3 else 3-1)=t (if s then Q-2 else 2-1) := by
    cases s
    · exact (by decide +kernel : t 2=t 1)
    · have a := complement p.dy 1 (by omega)
      have b := complement p.dy 2 (by omega)
      rw [show t 2=t 1 by decide +kernel] at b
      exact b.trans a.symm
  rw [l,h'] at h
  have eqc := uncancel h
  rw [show y=z+1 by omega] at eqc
  have e := same_parity eqc.symm
  split at hz <;> omega

theorem two_divides (p : Scale R Q) : 2 ∣ R := by
  have h := p.half
  have l := p.big
  obtain ⟨k,e⟩ := h
  rw [e] at l ⊢
  have t : 1≤k := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp l
  exact Nat.pow_dvd_pow 2 t

theorem above_half (p : Scale R Q) :
    t (Q-1)= !(t (R-1)) := by
  have := p.big
  rw [show Q-1=2*(R-1)+1 by rw [p.eq];omega,t_odd]

theorem end_pair (p : Scale R Q) : t (Q-2)= !(t (Q-1)) := by
  have := p.size
  have h := complement p.dy 1 (by omega)
  rw [show t 1=true by decide +kernel,Bool.xor_true] at h
  exact h

theorem half_start (p : Scale R Q) (s : Bool) (st : flip Q s=false) (H : Nat) :
    t (beginAt Q s (R*H))=t H := by
  have h := t_block p.half (show 0<R from p.half.pos) H
  rw [center p s,st]
  simpa [t_zero] using h

theorem left_edge (p : Scale R Q) (s : Bool) (st : flip Q s=false)
    {H x : Nat} (eq : x+width s*step Q s=beginAt Q s (R*(H+1))) :
    t x=t H := by
  have q := p.size
  have l := p.big
  have ec := above_half p
  have e : R*(H+1)%2=0 := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (two_divides p) (Nat.dvd_mul_right R _))
  have he : t (R*(H+1)-1)=(t (R-1) ^^ t H) := by
    rw [show R*(H+1)-1=R-1+R*H by rw [Nat.mul_succ];omega,
        t_block p.half (by omega : R-1<R)]
  obtain ⟨z,hz,k⟩ := before p s (by cases s <;> decide : 1≤width s)
      (by cases s <;> simp [width] <;> omega) eq
  cases s
  · simp only [width,flip,Bool.false_eq_true,if_false,Nat.add_zero] at hz k st
    rw [show z=R*(H+1)-1 by omega,he,show t (2-1)=true by decide +kernel] at k
    rw [st] at ec
    rw [k]
    revert ec
    cases t (R-1) <;> cases t H <;> decide
  · simp only [width,if_true] at hz k
    have h := opp_even (u:=z) (by omega)
    rw [show z+1=R*(H+1)-1 by omega,he] at h
    rw [k,ec]
    revert h
    cases t z <;> cases t (R-1) <;> cases t H <;> decide

theorem minus_join (p : Scale R Q) {x : Nat}
    (e : x+step Q false=beginAt Q false B) : t x=t B := by
  obtain ⟨z,hz,k⟩ := before p false (by decide : 1≤1)
    (by have := p.size;omega) (by simpa using e : x+1*step Q false=beginAt Q false B)
  simp [t_zero] at k hz
  rwa [show z=B by omega] at k

theorem lead_pos (p : Scale R Q) (s : Bool) {x : Nat}
    (eq : x+width s*step Q s=beginAt Q s B) : 0<B := by
  have q := p.size
  obtain ⟨z,hz,_⟩ := before p s (by cases s <;> decide : 1≤width s)
      (by cases s <;> simp [width] <;> omega) eq
  cases s <;> simp [width] at hz <;> omega

theorem right_edge (p : Scale R Q) (s : Bool) (st : flip Q s=false)
    (H : Nat) :
    t (beginAt Q s (R*H)+(Q+(width s-1))*step Q s)= !(t (H+2)) := by
  have q := p.size
  have l := p.big
  have e : (R*H+Q)%2=0 := by
    have a : R*H%2=0 := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (two_divides p) (Nat.dvd_mul_right R _))
    rw [p.eq];omega
  have he : t (R*H+Q)=t (H+2) := by
    rw [show R*H+Q=R*(H+2) by rw [Nat.mul_add,Nat.mul_comm R 2,p.eq]]
    simpa [t_zero] using t_block p.half (show 0<R from p.half.pos) (H+2)
  rw [Nat.add_mul,← Nat.add_assoc,next,inside p s _ _ (by cases s <;> simp [width] <;> omega),st]
  cases s
  · simp only [width,step,Bool.false_eq_true,if_false]
    rw [show R*H+(Q-1)+(2-1)=R*H+Q by omega,he,show t (2-1)=true by decide +kernel]
    simp
  · simp only [width,step,if_true,Nat.sub_self,Nat.add_zero,t_zero]
    rw [← Nat.add_assoc,opp_even e,he]
    simp

theorem four_mult (p : Scale R Q) {H : Nat} (e : H%2=0) : R*H%4=0 := by
  obtain ⟨x,hx⟩ := two_divides p
  obtain ⟨y,hy⟩ := Nat.dvd_of_mod_eq_zero e
  rw [hx,hy,show 2*x*(2*y)=4*(x*y) by grind]
  omega

variable {x r n H : Nat}

theorem width_bounds (s : Bool) : 1≤width s ∧ width s≤2 := by
  cases s <;> decide

theorem left_force (p : Scale R Q) (s : Bool) (st : flip Q s=false)
    (run : Run (step Q s) x n)
    (eq : x+r*step Q s=beginAt Q s (R*H)) (hr : r<n) (le : width s≤r) :
    0<H ∧ H%2=0 ∧ diff 1 (H-1)=false := by
  let z := x+(r-width s)*step Q s
  have pre : z+width s*step Q s=beginAt Q s (R*H) := by
    unfold z
    rw [Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel le,eq]
  have hp : 0<R*H := lead_pos p s pre
  have hH : 0<H := Nat.pos_of_mul_pos_left hp
  have a : t z=t H := by
    unfold z
    rw [run _ (by omega),← run _ hr,eq,half_start p s st]
  have mid : t (H-1)=t (H-1+1) := by
    have pre' : z+width s*step Q s=beginAt Q s (R*(H-1+1)) := by
      rwa [Nat.sub_add_cancel hH]
    rw [← left_edge p s st pre',a,Nat.sub_add_cancel hH]
  have h := same_parity mid
  exact ⟨hH,by omega,by unfold diff;rw [mid,Bool.xor_self]⟩

theorem right_force (p : Scale R Q) (s : Bool) (st : flip Q s=false)
    (run : Run (step Q s) x n)
    (eq : x+r*step Q s=beginAt Q s (R*H)) (hr : r+Q+width s≤n)
    (dh : diff 1 H=true) :
    H%2=0 ∧ diff 1 (H+1)=false := by
  have b := width_bounds s
  have h := shift_run run r (Q+width s) (by omega)
  rw [eq] at h
  have q := h (Q+(width s-1)) (by omega)
  rw [right_edge p s st,half_start p s st] at q
  have c : t (H+1)=t (H+2) := by
    unfold diff at dh
    revert q dh
    cases t H <;> cases t (H+1) <;> cases t (H+2) <;> decide
  have od := same_parity (u:=H+1) c
  exact ⟨by omega,by unfold diff;rw [c,Bool.xor_self]⟩

theorem no_double_left (p : Scale R Q)
    (run : Run (step Q true) x n)
    (eq : x+r*step Q true=beginAt Q true (R*H))
    (hr : r<n) (le : 2≤r) : False := by
  have q := p.size
  have a := left_force p true rfl run eq hr (by exact Nat.le_trans (by decide) le)
  have four := four_mult p a.2.1
  obtain ⟨y,hy,k⟩ := past_run p true (k:=1) run eq hr (by omega) (by omega) (by omega)
  obtain ⟨z,hz,h⟩ := past_run p true (k:=2) run eq hr (by omega) le (by omega)
  simp only [if_true] at hy hz h k
  have v := diff_one_mod4 (u:=z) (by omega)
  unfold diff at v
  rw [show z+1=y by omega] at v
  rw [k,end_pair p] at h
  revert v h
  cases t z <;> cases t y <;> cases t (Q-1) <;> decide

theorem no_double_right (p : Scale R Q)
    (run : Run (step Q true) x n)
    (eq : x+r*step Q true=beginAt Q true (R*H))
    (hr : r+Q+2≤n) (dh : diff 1 H=true) : False := by
  have q := p.size
  have a := right_force p true rfl run eq (by unfold width; simp; omega) dh
  have four := four_mult p a.1
  have fq : Q%4=0 := by
    obtain ⟨x,hx⟩ := two_divides p
    rw [p.eq,hx];omega
  have h := shift_run run (r+Q) 2 hr
  rw [Nat.add_mul,← Nat.add_assoc,eq,next] at h
  have u := h 1 (by decide)
  rw [inside p _ _ _ (by omega),center p] at u
  let v := R*H+step Q true
  have v1 := diff_one_mod4 (u:=v) (by simp [v,step];omega)
  unfold diff v at v1
  rw [show t 1=true by decide +kernel] at u
  simp only [flip,if_true] at u
  revert v1 u
  cases t (R*H+step Q true) <;> cases t (R*H+step Q true+1) <;> decide

theorem block_bounds (p : Scale R Q) (s : Bool) (st : flip Q s=false)
    (run : Run (step Q s) x n)
    (eq : x+r*step Q s=beginAt Q s (R*H))
    (hr : r+Q≤n) (dh : diff 1 H=true) :
    r≤width s ∧ n≤r+Q+width s := by
  have q := p.size
  cases s
  · have a : r≤2 :=
      Nat.le_of_not_lt fun h => no_cross p false run eq (by omega) h
    have b : n≤r+Q+2 := by
      apply Nat.le_of_not_lt
      intro e
      have h : x+(r+Q)*step Q false=beginAt Q false (R*H+step Q false) := by
        rw [Nat.add_mul,← Nat.add_assoc,eq,next]
      exact no_cross p false run h (by omega) (by omega)
    exact ⟨a,b⟩
  · exact ⟨Nat.le_of_not_lt fun e => no_double_left p run eq (by omega) e,
      Nat.le_of_not_lt fun e => no_double_right p run eq e dh⟩

/-- Admissible positive block indices for both nonexceptional signs. -/
def Pair (K : Nat) := 0<K ∧ diff 1 (K-1)=true ∧ diff 1 K=true

def Listed (Q : Nat) (s : Bool) (x : Nat) :=
  ∃ K, Pair K ∧ x+step Q s = Q*(Q*K)

theorem lead_iff (p : Scale R Q) (s : Bool) (K : Nat) :
    x+width s*step Q s=beginAt Q s (R*(2*K)) ↔ x+step Q s=Q*(Q*K) := by
  rw [show R*(2*K)=Q*K by rw [← Nat.mul_assoc,Nat.mul_comm R 2,p.eq]]
  cases s <;> simp [width,step,beginAt,low] <;> omega

theorem double_zeros {K : Nat} (h : 0<K) :
    diff 1 (2*K-1)=false ∧ diff 1 (2*K+1)=false ↔ Pair K := by
  unfold Pair
  rw [show 2*K-1=2*(K-1)+1 by omega,diff_odd,diff_odd]
  simp [h]

theorem standard_only (p : Scale R Q) (s : Bool) (st : flip Q s=false)
    (run : Run (step Q s) x n) (large : Q+2*width s≤n) :
    n=Q+2*width s ∧ Listed Q s x := by
  obtain ⟨r,B,l,eq⟩ := pick_boundary p s x
  have w := width_bounds s
  have q := p.size
  have rr : r≤2 := Nat.le_of_not_lt fun e => no_cross p s run eq (by omega) e
  have good := shift_run run r Q (by omega)
  rw [eq,center_match p,p.eq] at good
  obtain ⟨H,rfl,dh⟩ := (match_iff p.half B).mp good
  obtain ⟨lb,ub⟩ := block_bounds p s st run eq (by omega) dh
  have ra : r=width s := by omega
  subst r
  obtain ⟨pos,ev,left⟩ := left_force p s st run eq (by omega) (by omega)
  have right := (right_force p s st run eq (by omega) dh).2
  obtain ⟨K,hK⟩ := Nat.dvd_of_mod_eq_zero ev
  subst H
  exact ⟨by omega,K,(double_zeros (by omega : 0<K)).mp ⟨left,right⟩,
         (lead_iff p s K).mp eq⟩

theorem minus_next (p : Scale R Q) (st : flip Q false=false)
    {y : Nat} (e : y+step Q false=beginAt Q false B) :
    t y=t (beginAt Q false B) := by
  rw [minus_join p e,center p false B,st,Bool.xor_false]

theorem standard_yes (p : Scale R Q) (s : Bool) (st : flip Q s=false)
    (listed : Listed Q s x) : Run (step Q s) x (Q+2*width s) := by
  obtain ⟨K,hk,eq⟩ := listed
  have e := (lead_iff p s K).mpr eq
  have w := width_bounds s
  have q := p.size
  have pos := hk.1
  obtain ⟨dl,dr⟩ := (double_zeros pos).mpr hk
  have cl : t x=t (2*K) := by
    have e' : x+width s*step Q s=beginAt Q s (R*(2*K-1+1)) := by
      rw [Nat.sub_add_cancel (by omega : 1≤2*K)]
      exact e
    rw [left_edge p s st e']
    unfold diff at dl
    rw [Nat.sub_add_cancel (by omega : 1≤2*K)] at dl
    revert dl
    cases t (2*K-1) <;> cases t (2*K) <;> decide
  have dh := diff_even K
  have cr : (!(t (2*K+2)))=t (2*K) := by
    unfold diff at dr dh
    revert dr dh
    cases t (2*K) <;> cases t (2*K+1) <;> cases t (2*K+2) <;> decide
  have core : Run (step Q s) (beginAt Q s (R*(2*K))) Q := by
    rw [center_match p s,p.eq]
    exact (match_iff p.half _).mpr ⟨_,rfl,dh⟩
  have mid : ∀ i, width s≤i → i<width s+Q → t (x+i*step Q s)=t x := by
    intro i hi lt
    rw [show x+i*step Q s=beginAt Q s (R*(2*K))+(i-width s)*step Q s by
          rw [← e,Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le hi],
        core _ (by omega),half_start p s st,cl]
  intro i hi
  by_cases lo : i<width s
  · by_cases z : i=0
    · simp [z]
    · cases s
      · change i<2 at lo
        rw [show i=1 by omega]
        have tmp : x+1*step Q false+step Q false=beginAt Q false (R*(2*K)) := by
          rw [show x+1*step Q false+step Q false=x+width false*step Q false by
            change x+1*step Q false+step Q false=x+2*step Q false
            omega,e]
        rw [minus_next p st tmp,half_start p false st,cl]
      · change i<1 at lo
        omega
  by_cases bot : i<width s+Q
  · exact mid i (by omega) bot
  by_cases last : i=width s+(Q+(width s-1))
  · rw [last,Nat.add_mul,← Nat.add_assoc,e,right_edge p s st,cl,cr]
  · cases s
    · simp only [width,Bool.false_eq_true,if_false] at hi bot last
      have at0 : i=2+Q := by omega
      have at1 : x+i*step Q false=beginAt Q false (R*(2*K)+step Q false) := by
        rw [at0,Nat.add_mul,← Nat.add_assoc]
        exact (congrArg (· + Q*step Q false) e).trans (next _ _ _)
      have at2 : x+(i-1)*step Q false+step Q false =
          beginAt Q false (R*(2*K)+step Q false) := by
        rw [Nat.add_assoc,← Nat.succ_mul,show (i-1).succ=i by omega,at1]
      rw [at1,← minus_next p st at2]
      exact mid _ (by change 2≤i-1;omega) (by change i-1<2+Q;omega)
    · simp only [width,if_true] at hi bot last
      omega

theorem pair_ge {K : Nat} (h : Pair K) : 3≤K := by
  have p := h.1
  by_cases l : K=1 ∨ K=2
  · rcases l with rfl|rfl <;> exact False.elim ((by unfold Pair; decide +kernel : ¬Pair _) h)
  omega

def Least (d n x : Nat) : Prop := Run d x n ∧ ∀ y, Run d y n → x≤y

theorem standard_all (p : Scale R Q) (s : Bool) (st : flip Q s=false) :
    let d := step Q s
    let l := Q+2*width s
    Exact d l ∧ (∀ x, Run d x l ↔ Listed Q s x) ∧ Least d l (Q*(Q*3)-d) := by
  have q := p.size
  have le : step Q s ≤ Q*(Q*3) := by
    have h := Nat.mul_le_mul_left Q (show 2≤Q*3 by omega)
    cases s <;> simp [step] <;> omega
  have start : Listed Q s (Q*(Q*3)-step Q s) :=
    ⟨3,by unfold Pair;decide +kernel,Nat.sub_add_cancel le⟩
  have run := standard_yes p s st start
  refine ⟨⟨⟨_,run⟩,?_⟩,?_,run,?_⟩
  · intro x h
    have := (standard_only p s st h (by omega)).1
    omega
  · intro x
    exact ⟨fun h => (standard_only p s st h (by omega)).2,standard_yes p s st⟩
  · intro y h
    obtain ⟨K,hk,eq⟩ := (standard_only p s st h (by omega)).2
    have a := Nat.mul_le_mul_left Q (Nat.mul_le_mul_left Q (pair_ge hk))
    omega

theorem odd_stop (p : Scale R Q) (f : t (Q-1)=true)
    (run : Run (step Q false) x n) (eq : x+r*step Q false=beginAt Q false B)
    (lo : 0<r) (hi : r<n) : False := by
  obtain ⟨z,hz,h⟩ := past_run p false (k:=1) run eq hi (by decide) lo (by have := p.size;omega)
  simp [flip,f,t_zero] at h hz
  rw [show z=B by omega] at h
  revert h
  cases t B <;> decide

def OddListed (R Q x : Nat) := ∃ H, diff 1 H=true ∧ x=Q-1+Q*(R*H)

theorem odd_only (p : Scale R Q) (f : t (Q-1)=true)
    (run : Run (step Q false) x n) (large : Q≤n) : n=Q ∧ OddListed R Q x := by
  obtain ⟨r,B,l,eq⟩ := pick_boundary p false x
  have e : r=0 :=
    Nat.eq_zero_of_not_pos fun h => odd_stop p f run eq h (by omega)
  subst r
  rw [Nat.zero_mul,Nat.add_zero] at eq
  have up : n≤Q := by
    apply Nat.le_of_not_lt
    intro u
    have h : x+Q*step Q false=beginAt Q false (B+step Q false) := by rw [eq,next]
    exact odd_stop p f run h (by have := p.size;omega) u
  have good := run_mono run large
  rw [eq,center_match p,p.eq] at good
  obtain ⟨H,rfl,dh⟩ := (match_iff p.half _).mp good
  exact ⟨by omega,H,dh,eq⟩

theorem odd_yes (p : Scale R Q) (a : OddListed R Q x) : Run (step Q false) x Q := by
  obtain ⟨H,dh,rfl⟩ := a
  change Run _ (beginAt Q false _) _
  rw [center_match p,p.eq]
  exact (match_iff p.half _).mpr ⟨_,rfl,dh⟩

theorem odd_all (p : Scale R Q) (f : t (Q-1)=true) :
    Exact (Q-1) Q ∧ (∀ x, Run (Q-1) x Q ↔ OddListed R Q x) ∧
    Least (Q-1) Q (Q-1) := by
  have run := odd_yes p (x:=Q-1) ⟨0,by decide +kernel,by simp⟩
  refine ⟨⟨⟨_,run⟩,?_⟩,?_,run,?_⟩
  · intro x h
    have := (odd_only p f h (by omega)).1
    omega
  · intro y
    exact ⟨fun h => (odd_only p f h (by omega)).2,odd_yes p⟩
  · intro y h
    obtain ⟨H,_,eq⟩ := (odd_only p f h (by omega)).2
    omega

theorem scale_pow (k : Nat) (hk : 2≤k) : Scale (2^(k-1)) (2^k) := by
  refine ⟨⟨k-1,rfl⟩,?_,?_⟩
  · exact Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k-1 by omega)
  · rw [Nat.mul_comm,← Nat.pow_succ,show (k-1).succ=k by omega]

/-- Difference Q+1 at all powers Q=2^k >=4, including every maximum start. -/
theorem plus_all (k : Nat) (hk : 2≤k) :
    let Q := 2^k
    Exact (Q+1) (Q+2) ∧
    (∀ x, Run (Q+1) x (Q+2) ↔ ∃ K, Pair K ∧ x+(Q+1)=Q*(Q*K)) ∧
    Least (Q+1) (Q+2) (Q*(Q*3)-(Q+1)) :=
  standard_all (scale_pow k hk) true rfl

/-- Difference Q-1 at all even exponents k >=2. -/
theorem minus_even_all (k : Nat) (hk : 2≤k) (he : k%2=0) :
    let Q := 2^k
    Exact (Q-1) (Q+4) ∧
    (∀ x, Run (Q-1) x (Q+4) ↔ ∃ K, Pair K ∧ x+(Q-1)=Q*(Q*K)) ∧
    Least (Q-1) (Q+4) (Q*(Q*3)-(Q-1)) :=
  standard_all (scale_pow k hk) false (by simp [flip,endcolor,he])

/-- Difference Q-1 at all odd exponents k >=3. -/
theorem minus_odd_all (k : Nat) (hk : 2≤k) (ho : k%2=1) :
    let Q := 2^k
    Exact (Q-1) Q ∧
    (∀ x, Run (Q-1) x Q ↔ ∃ H, diff 1 H=true ∧ x=Q-1+Q*(2^(k-1)*H)) ∧
    Least (Q-1) Q (Q-1) :=
  odd_all (scale_pow k hk) (by simp [endcolor,ho])

#print axioms plus_all
#print axioms minus_even_all
#print axioms minus_odd_all

end TM.Starts
