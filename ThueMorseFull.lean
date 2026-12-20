import Std

/-!
# Exact maxima of monochromatic progressions in Thue--Morse
Proof for Joshi--Rust, arXiv:2501.05830v2, Question 3.7.
Lean 4.24.0, Std only. The main theorem is TM.JoshiRust near the end.
For the mathematical specification see TM.t, TM.fiber_definition and TM.Exact.
This source can be checked directly with
    lean -j1 -DwarningAsError=true ThueMorseFull.lean
-/

/- Source module: TmBasic.lean -/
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

/- Source module: TmMod.lean -/
/-!  Elementary modular arithmetic for the digit construction. -/

namespace TM

theorem oddCoprime {m : Nat} (hm : m%2 = 1) : Nat.Coprime m 2 := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,hm,Nat.gcd_one_left]

theorem Pow2.coprime {B m : Nat} (h : Pow2 B) (hm : m%2 = 1) :
    Nat.Coprime B m := by
  obtain ⟨k,rfl⟩ := h
  exact (oddCoprime hm).symm.pow_left k

theorem Pow2.dvd {A B : Nat} (h : Pow2 A) (hB : Pow2 B) (l : A ≤ B) : A ∣ B := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨m,rfl⟩ := hB
  exact Nat.pow_dvd_pow _ (Nat.le_of_not_lt fun e =>
    Nat.not_lt.mpr l (Nat.pow_lt_pow_right (by decide) e))

theorem Pow2.even {A : Nat} (h : Pow2 A) (l : 1 < A) : A%2 = 0 :=
  Nat.mod_eq_zero_of_dvd (p2.dvd h l)

theorem mod_mul_r {x y m : Nat} (h : x%m = y%m) (z : Nat) :
    x*z%m = y*z%m := by
  rw [← Nat.mod_mul_mod, h, Nat.mod_mul_mod]

theorem mod_mul_l {x y m : Nat} (h : x%m = y%m) (z : Nat) :
    z*x%m = z*y%m := by
  rw [← Nat.mul_mod_mod, h, Nat.mul_mod_mod]

theorem mod_add_r {x y m : Nat} (h : x%m = y%m) (z : Nat) :
    (x+z)%m = (y+z)%m := by
  rw [← Nat.mod_add_mod, h, Nat.mod_add_mod]

theorem mod_add_l {x y m : Nat} (h : x%m = y%m) (z : Nat) :
    (z+x)%m = (z+y)%m := by
  rw [← Nat.add_mod_mod, h, Nat.add_mod_mod]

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

theorem collision (n : Nat) (f : Nat → Nat) (h : ∀ i, f i < n) :
    ∃ i j, i < j ∧ f i = f j := by
  induction n generalizing f with
  | zero => exact False.elim (Nat.not_lt_zero _ (h 0))
  | succ n ih =>
    by_cases e : ∃ i, f i = n
    · obtain ⟨i,ei⟩ := e
      by_cases e' : ∃ j, i < j ∧ f j = n
      · obtain ⟨j,lt,ej⟩ := e'
        exact ⟨i,j,lt,ei.trans ej.symm⟩
      have h' : ∀ j, f (i+1+j) < n := by
        intro j
        have := h (i+1+j)
        have hne : f (i+1+j) ≠ n := fun e => e' ⟨_,by omega,e⟩
        omega
      obtain ⟨u,v,lt,eq⟩ := ih (fun j => f (i+1+j)) h'
      exact ⟨_,_,Nat.add_lt_add_left lt _,eq⟩
    · apply ih
      intro i
      have := h i
      have : f i ≠ n := fun eq => e ⟨i,eq⟩
      omega

theorem period {q : Nat} (odd : q%2=1) : ∃ k : Nat, 0 < k ∧ 2^k%q=1%q := by
  have hq : q>0 := by omega
  obtain ⟨i,j,lt,eq⟩ := collision q (fun i => 2^i%q) (fun i => Nat.mod_lt _ hq)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  refine ⟨k,by omega,?_⟩
  apply cancel_coprime_l ((oddCoprime odd).pow_right i)
  rw [Nat.mul_one, ← Nat.pow_add]
  exact eq.symm

theorem long_period {q : Nat} (odd : q%2=1) (N : Nat) :
    ∃ K, Pow2 K ∧ N<K ∧ K%q=1%q := by
  obtain ⟨k,hk,he⟩ := period odd
  have hp : ∀ r : Nat, 2^(k*r)%q=1%q := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,Nat.pow_add, mod_mul_r ih,Nat.one_mul, he]
  refine ⟨2^(k*N), ⟨_,rfl⟩,?_,hp N⟩
  have hx : N ≤ k*N := by simpa using (Nat.mul_le_mul_right N hk)
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) hx)

theorem mod_to_mul {x y q : Nat} (le : x ≤ y) (h : x%q=y%q) :
    ∃ d, x+q*d=y := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
  have hz : 0%q=z%q := mod_cancel_l (z:=x) (by rw [Nat.add_zero]; exact h)
  rw [Nat.zero_mod] at hz
  obtain ⟨d,hd⟩ := Nat.dvd_of_mod_eq_zero hz.symm
  exact ⟨d,by rw [hd]⟩

theorem radix {q : Nat} (odd : q%2=1) (N : Nat) :
    ∃ L, N<L ∧ L%2=1 ∧ Pow2 (1+q*L) := by
  obtain ⟨K,p,lt,h⟩ := long_period odd (1+q*N)
  obtain ⟨L,rfl⟩ := mod_to_mul (by omega : 1 ≤ K) h.symm
  have m := p.even (by omega)
  rw [Nat.add_mod,Nat.mul_mod,odd] at m
  simp at m
  exact ⟨L,(Nat.mul_lt_mul_left (by omega : 0<q)).mp (by omega),by omega,p⟩

end TM

/- Source module: TmPair.lean -/
/-!
  Two consecutive free blocks can toggle any one chosen coordinate.
  We take the radix D = 1 + q*L to avoid inverses inside these blocks.
-/

namespace TM

theorem diff_same {S u : Nat} (p : Pow2 S) (ne : u%S+1 ≠ S) :
    diff 1 u = diff 1 (u+S) := by
  have hu := Nat.mod_lt u p.pos
  have eq : (u+S)%S=u%S := Nat.add_mod_right u S
  rw [diff_mod p _ u (by omega),diff_mod p _ (u+S) (by omega),eq]

theorem diff_special {S u : Nat} (p : Pow2 S) (he : u%(4*S)+1 = S) :
    diff 1 u ≠ diff 1 (u+S) := by
  have ps := p.pos
  have pm := p4.mul p
  have lo : u%(4*S)=S-1 := by omega
  have hi : (u+S)%(4*S)=(S-1)+S := by
    rw [← Nat.mod_add_mod,lo,Nat.mod_eq_of_lt (by omega)]
  rw [diff_mod pm _ u (by omega),diff_mod pm _ (u+S) (by omega),lo,hi]
  unfold diff
  rw [show S-1+1=S by omega,show S-1+S+1=2*S by omega,t_even]
  have hx := t_block p (show S-1 < S by omega) 1
  rw [Nat.mul_one] at hx
  have h1 : t 1 = true := by rw [show 1=2*0+1 by decide,t_odd,t_zero]; rfl
  rw [hx,h1]
  cases t (S-1) <;> cases t S <;> decide

theorem toggle_pair {q a S L : Nat} (qa : Nat.Coprime q a) (p : Pow2 S)
    (big : q<S) (odd : L%2=1) (m : Nat) (hm : m<q) :
    ∃ P, P+S+1<8*S ∧
      ∀ i, i<q → (diff 1 (P+(i*a%q)*L) ^^ diff 1 (P+S+(i*a%q)*L)) = (i==m) := by
  have ps := p.pos
  have pq : 0 < q := by omega
  let h := (m*a%q)*L
  let P := 4*S+(S-1)-h%(4*S)
  have lt := Nat.mod_lt h (show 0<4*S by omega)
  have he : (P+h)%(4*S)+1 = S := by
    rw [← Nat.add_mod_mod,show P+h%(4*S)=S-1+4*S by unfold P; omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨P,by unfold P; omega,?_⟩
  intro i hi
  rw [show P+S+(i*a%q)*L=P+(i*a%q)*L+S by omega]
  by_cases eq : i=m
  · subst i
    have x := diff_special p he
    change (diff 1 (P+h) ^^ diff 1 (P+h+S)) = (m==m)
    simp
    revert x
    cases diff 1 (P+h) <;> cases diff 1 (P+h+S) <;> decide
  · have ne : (P+(i*a%q)*L)%S+1 ≠ S := by
      intro hbad
      have hem : (P+h)%S+1 = S := by
        rw [← Nat.mod_mod_of_dvd (P+h) (Nat.dvd_mul_left S 4),
            Nat.mod_eq_of_lt (show (P+h)%(4*S)<S by omega)]
        exact he
      have e : ((i*a%q)*L)%S = ((m*a%q)*L)%S :=
        mod_cancel_l (z:=P) (show (P+(i*a%q)*L)%S=(P+h)%S by omega)
      have t1 := cancel_coprime (p.coprime odd) e
      rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ pq) big),
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ pq) big)] at t1
      have t2 := cancel_coprime qa t1
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hm] at t2
      exact eq t2
    rw [diff_same p ne, Bool.xor_self]
    simp [eq]

end TM

/- Source module: TmDigit.lean -/
/-!
  The residue r_i = i*a mod q controls the i-th low digit block.
  Adding one block of radix D = 1+q*L adds precisely the colour
  t(P+r_i*L) to coordinate i, independently of the lower blocks.
-/

namespace TM

def Chunk (q a K d X : Nat) (w : Nat → Bool) : Prop :=
  X<K ∧ ∀ i, i<q → ∃ r, r<K ∧ X+i*d = r + K*(i*a/q) ∧ t r = w i

def cut (q a L P i : Nat) : Bool := t (P+(i*a%q)*L)

theorem two_digits_lt {P D r K : Nat} (hr : r<K) (hp : P<D) : r+K*P<K*D := by
  have h := Nat.mul_le_mul_left K (show P+1 ≤ D from hp)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

theorem digit_bound {P q L i a : Nat} (hq : 0<q) (hp : P<L) :
    P+(i*a%q)*L < 1+q*L := by
  have h := Nat.mul_le_mul_right L (show i*a%q+1≤q from Nat.mod_lt _ hq)
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

theorem digit_identity {X i d r K a q : Nat} (L P : Nat)
    (eq : X+i*d = r + K*(i*a/q)) :
    X+K*P+i*(d+K*(a*L)) = (r+K*(P+(i*a%q)*L)) + K*(1+q*L)*(i*a/q) := by
  have ha := Nat.mod_add_div (i*a) q
  calc
    _ = X+i*d + K*P + K*(i*a)*L := by grind
    _ = r + K*(i*a/q) + K*P + K*(i*a%q + q*(i*a/q))*L := by rw [ha,eq]
    _ = _ := by grind

theorem chunk_step {q a K d X L P : Nat} {w : Nat → Bool}
    (hq : 0<q) (hk : Pow2 K) (hw : Chunk q a K d X w) (hP : P<L) :
    Chunk q a (K*(1+q*L)) (d+K*(a*L)) (X+K*P) (fun i => w i ^^ cut q a L P i) := by
  have hl := Nat.mul_le_mul_right L (show 1≤q from hq)
  rw [Nat.one_mul] at hl
  refine ⟨two_digits_lt hw.1 (by omega),?_⟩
  intro i hi
  obtain ⟨r,hr,eq,hw⟩ := hw.2 i hi
  exact ⟨_,two_digits_lt hr (digit_bound hq hP),digit_identity L P eq,by
    dsimp [cut]
    rw [t_block hk hr,hw]⟩

theorem step_equation {q a K d c e : Nat} (L : Nat) (eq : c+q*d=a*K+e) :
    c+q*(d+K*(a*L))=a*(K*(1+q*L))+e := by
  calc
    _ = c+q*d+q*K*a*L := by grind
    _ = a*K+e+q*K*a*L := by rw [eq]
    _ = _ := by grind

theorem step_ge (q K L : Nat) : K ≤ K*(1+q*L) := by
  have h := Nat.mul_le_mul_left K (show 1 ≤ 1+q*L by omega)
  simpa using h

theorem step_mod {R K : Nat} (dv : R ∣ K) (X P : Nat) :
    (X+K*P)%R = X%R := by
  obtain ⟨z,rfl⟩ := dv
  rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem pair_colours {q a L P S m : Nat}
    (pair : ∀ i, i<q → (diff 1 (P+(i*a%q)*L) ^^ diff 1 (P+S+(i*a%q)*L)) = (i==m))
    {i : Nat} (hi : i < q) (v : Bool) :
    (v ^^ cut q a L (P+1) i ^^ cut q a L (P+S+1) i) =
    (v ^^ cut q a L P i ^^ cut q a L (P+S) i ^^ (i==m)) := by
  rw [← pair i hi]
  unfold cut diff
  rw [show P+1+(i*a%q)*L=P+(i*a%q)*L+1 by omega,
      show P+S+1+(i*a%q)*L=P+S+(i*a%q)*L+1 by omega]
  generalize t (P+(i*a%q)*L) = x
  generalize t (P+S+(i*a%q)*L) = y
  generalize t (P+(i*a%q)*L+1) = z
  generalize t (P+S+(i*a%q)*L+1) = u
  cases v <;> cases x <;> cases y <;> cases z <;> cases u <;> rfl

end TM

/- Source module: TmFill.lean -/
/-! Simultaneous prescription of all q colours, with a fixed low suffix. -/

namespace TM

def Fill (q a R X₀ K d m : Nat) : Prop :=
  ∀ target : Nat → Bool, ∃ X w, X₀ ≤ X ∧ X%R = X₀%R ∧ Chunk q a K d X w ∧
      ∀ i, i<m → w i = target i

theorem xor_restore {v x y z : Bool} (h : v = (x ^^ y ^^ z)) :
    (v ^^ y ^^ z) = x := by
  subst v
  cases x <;> cases y <;> cases z <;> rfl

theorem fill_next {q a R X₀ K d m L S : Nat}
    (cp : Nat.Coprime q a) (p : Pow2 S) (big : q<S) (odd : L%2=1)
    (m_lt : m<q) (long : 8*S<L) (pD : Pow2 (1+q*L))
    (pK : Pow2 K) (dv : R ∣ K) (f : Fill q a R X₀ K d m) :
    Fill q a R X₀ (K*(1+q*L)*(1+q*L))
      (d+K*(a*L)+K*(1+q*L)*(a*L)) (m+1) := by
  intro target
  have hq : 0<q := by omega
  obtain ⟨P,lp,pair⟩ := toggle_pair cp p big odd m m_lt
  obtain ⟨X,w,hX,eX,chunk,yes⟩ := f
    (fun i => target i ^^ cut q a L P i ^^ cut q a L (P+S) i)
  let base := fun i => w i ^^ cut q a L P i ^^ cut q a L (P+S) i
  have ok : ∀ i, i<m → base i = target i := fun i hi => xor_restore (yes i hi)
  have dv' : R ∣ K*(1+q*L) := Nat.dvd_trans dv (Nat.dvd_mul_right _ _)
  by_cases done : base m = target m
  · have c1 := chunk_step hq pK chunk (show P<L by omega)
    have c2 := chunk_step hq (pK.mul pD) c1 (show P+S<L by omega)
    refine ⟨_,_,?_,?_,c2,?_⟩
    · omega
    · rw [step_mod dv',step_mod dv,eX]
    · intro i hi
      change base i = _
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
      · rw [h,done]
      · exact ok i h
  · have c1 := chunk_step hq pK chunk (show P+1<L by omega)
    have c2 := chunk_step hq (pK.mul pD) c1 (show P+S+1<L by omega)
    refine ⟨_,_,?_,?_,c2,?_⟩
    · omega
    · rw [step_mod dv',step_mod dv,eX]
    · intro i hi
      rw [pair_colours pair (show i<q by omega)]
      change (base i ^^ (i==m)) = _
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
      · subst i
        simp only [beq_self_eq_true, Bool.xor_true]
        revert done
        cases base m <;> cases target m <;> decide
      · have ne : i ≠ m := by omega
        have b : (i==m) = false := by simp [ne]
        rw [b,Bool.xor_false,ok i h]

theorem fill_all {q a c e R X₀ B d₀ : Nat}
    (odd : q%2=1) (cp : Nat.Coprime q a) (pB : Pow2 B) (dvB : R ∣ B)
    (equ : c+q*d₀=a*B+e) (ini : Fill q a R X₀ B d₀ 0) :
    ∃ K d, B ≤ K ∧ Pow2 K ∧ R ∣ K ∧ c+q*d=a*K+e ∧ Fill q a R X₀ K d q := by
  let S := 2^q
  have p : Pow2 S := ⟨q,rfl⟩
  have big : q<S := Nat.lt_two_pow_self
  obtain ⟨L,long,oddL,pD⟩ := radix odd (8*S)
  suffices ∀ m, m≤q → ∃ K d, B ≤ K ∧ Pow2 K ∧ R ∣ K ∧ c+q*d=a*K+e ∧
        Fill q a R X₀ K d m from this q (Nat.le_refl q)
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨B,d₀,Nat.le_refl _,pB,dvB,equ,ini⟩
  | succ m ih =>
    intro hm
    obtain ⟨K,d,hK,pK,dv,eq,f⟩ := ih (by omega)
    have f' := fill_next cp p big oddL hm long pD pK dv f
    refine ⟨_,_,?_,(pK.mul pD).mul pD,?_,step_equation L (step_equation L eq),f'⟩
    · exact Nat.le_trans (Nat.le_trans hK (step_ge _ _ _)) (step_ge _ _ _)
    · exact Nat.dvd_trans (Nat.dvd_trans dv (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)

end TM

/- Source module: TmPhase.lean -/
/-!  Establish the starting block, and reserve a phase at the top. -/

namespace TM

theorem between_blocks {q K t b f g : Nat} (hq : 0<q)
    (eq : q*t+f=b*K+g) (lo : f≤g) (hi : g<K) :
    ∃ r, r<K ∧ t=r+K*(b/q) := by
  have bh : b*K=q*(K*(b/q))+(b%q)*K := by
    calc
      _ = (b%q + q*(b/q))*K := by rw [Nat.mod_add_div]
      _ = _ := by grind
  have lh : K*(b/q) ≤ t :=
    Nat.le_of_mul_le_mul_left (by omega) hq
  have cut := Nat.mul_le_mul_right K (show b%q+1 ≤ q from Nat.mod_lt _ hq)
  rw [Nat.add_mul, Nat.one_mul] at cut
  have uh : t < K+K*(b/q) := by
    apply (Nat.mul_lt_mul_left hq).mp
    rw [Nat.mul_add]
    omega
  exact ⟨t-K*(b/q),by omega,by omega⟩

theorem initial_block {q a c e X B d : Nat}
    (hq : 0<q) (xc : c≤X) (big : q*(X+e)<B)
    (eq : c+q*d=a*B+e) (i : Nat) (hi : i<q) :
    ∃ r, r<B ∧ X+i*d=r+B*(i*a/q) := by
  have lo := Nat.le_trans (Nat.mul_le_mul_right c (Nat.le_of_lt hi))
    (Nat.mul_le_mul_left q xc)
  have ue := Nat.mul_le_mul_right e (Nat.le_of_lt hi)
  rw [Nat.mul_add] at big
  apply between_blocks (f:=i*c) (g:=q*X+i*e) hq _ (by omega) (by omega)
  calc
    _ = q*X+i*(c+q*d) := by grind
    _ = _ := by rw [eq]; grind

theorem initial_fill {q a c e X B d : Nat} (R : Nat)
    (hq : 0<q) (xc : c≤X) (big : q*(X+e)<B) (eq : c+q*d=a*B+e) :
    Fill q a R X B d 0 := by
  intro target
  refine ⟨X,fun i => t ((X+i*d)%B),Nat.le_refl _,rfl,⟨?_,?_⟩,?_⟩
  · have le := Nat.mul_le_mul_right (X+e) hq
    rw [Nat.one_mul] at le
    omega
  · intro i hi
    obtain ⟨r,hr,he⟩ := initial_block hq xc big eq i hi
    refine ⟨r,hr,he,?_⟩
    change t r = t ((X+i*d)%B)
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  · intro i hi
    omega

theorem initial_data {q a c e R X : Nat} (odd : q%2=1) (pos : 0<a)
    (cp : Nat.Coprime q a) (pR : Pow2 R) (xc : c≤X)
    (adm : ∃ U, Pow2 U ∧ (a*U+e)%q=c%q) (N : Nat) :
    ∃ K d, N<K ∧ Pow2 K ∧ R ∣ K ∧ c+q*d=a*K+e ∧ Fill q a R X K d q := by
  obtain ⟨U,pu,hu⟩ := adm
  have hq : 0<q := by omega
  obtain ⟨V,pv,lV,hV⟩ := long_period odd (N+R+c+q*(X+e))
  let B := U*V
  have lb : V≤B := by simpa [B] using Nat.mul_le_mul_right V pu.pos
  have pB := pu.mul pv
  have ha := Nat.mul_le_mul_right B pos
  rw [Nat.one_mul] at ha
  have congr : (a*B+e)%q=c%q := by
    unfold B
    rw [← Nat.mul_assoc,mod_add_r (mod_mul_l hV _) _,Nat.mul_one,hu]
  obtain ⟨d,hd⟩ := mod_to_mul (show c ≤ a*B+e by omega) congr.symm
  have ini := initial_fill R hq xc (show q*(X+e)<B by omega) hd
  obtain ⟨K,d',hK,rest⟩ := fill_all odd cp pB (pR.dvd pB (show R≤B by omega)) hd ini
  exact ⟨K,d',Nat.lt_of_lt_of_le (show N<B by omega) hK,rest⟩

def top (q w j V : Nat) : Nat := w*(1+q*V)+(j*V+2)

theorem phase_eq {q a c e X K d V : Nat} (i j w : Nat)
    (xc : c≤X) (eq : c+q*d=a*(K*(1+q*V))+e) :
    q*((X-c+e)+K*top q w j V+i*d)+(K*j+(q+i)*c) =
      (w*q+j+i*a)*(K*(1+q*V))+(q*(X+e)+2*q*K+i*e) := by
  unfold top
  calc
    _ = q*((X-c+c)+e)+q*K*(w*(1+q*V)+(j*V+2))+K*j+i*(c+q*d) := by grind
    _ = _ := by rw [Nat.sub_add_cancel xc,eq]; grind

theorem phase {q a c e X K d V h j : Nat} (w : Nat)
    (hq : 0<q) (hj : j<q) (hv : 6≤V)
    (xc : c≤X) (hx : X<K) (ek : e<K)
    (hc : (q+h)*c<K) (he : h*e<K) (eq : c+q*d=a*(K*(1+q*V))+e)
    (i : Nat) (hi : i<h) :
    ((X-c+e)+K*top q w j V+i*d)/(K*(1+q*V)) = w+(j+i*a)/q := by
  have hK : 0<K := by omega
  have hprod := Nat.mul_pos hK (show 0<1+q*V by omega)
  have lo : K*j+(q+i)*c ≤ q*(X+e)+2*q*K+i*e := by
    have lj := Nat.mul_le_mul_left K hj
    rw [Nat.mul_succ,Nat.mul_comm K q] at lj
    have lc := Nat.mul_le_mul_right c (show q+i≤q+h by omega)
    rw [Nat.mul_assoc 2]
    omega
  have hi' : q*(X+e)+2*q*K+i*e < K*(1+q*V) := by
    have l1 := Nat.mul_le_mul_right (q*K) hv
    have l2 := Nat.mul_le_mul_left q (show X+e≤2*K by omega)
    have l3 := Nat.mul_le_mul_right e (Nat.le_of_lt hi)
    rw [show q*(2*K)=2*(q*K) by grind] at l2
    rw [show K*(1+q*V)=K+V*(q*K) by grind,Nat.mul_assoc 2]
    omega
  obtain ⟨r,hr,er⟩ := between_blocks hq (phase_eq i j w xc eq) lo hi'
  rw [er,Nat.add_mul_div_left _ _ hprod,Nat.div_eq_of_lt hr,Nat.zero_add,
      show w*q+j+i*a=(j+i*a)+w*q by omega,Nat.add_mul_div_right _ _ hq,Nat.add_comm]

end TM

/- Source module: TmFrame.lean -/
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

/- Source module: TmLower.lean -/
/-! A realizable finite pattern implies a lower bound at arbitrarily large scales. -/

namespace TM

theorem first_chunk {q a X K d : Nat} {w : Nat → Bool}
    (p : Pow2 K) (ch : Chunk q a K d X w) (Z V : Nat)
    (good : ∀ i, i<q → w i = t (Z+i*a/q+i*(a*V))) :
    ∀ i, i<q → t (X+K*Z+i*(d+K*(a*V))) = false := by
  intro i hi
  obtain ⟨r,hr,eq,he⟩ := ch.2 i hi
  have ee : X+K*Z+i*(d+K*(a*V))=r+K*(Z+i*a/q+i*(a*V)) := by
    calc
      _ = X+i*d + K*Z + i*K*(a*V) := by grind
      _ = _ := by rw [eq]; grind
  rw [ee,t_block p hr,he,good i hi,Bool.xor_self]

theorem local_run {q a c e R v h z w j K d₀ V : Nat}
    (f : Form q a c e R v) (hj : j<q)
    (lo : ∀ i, i<h → (z+i*v)%R+(c+e)<R ∧
          diff (c+e) ((z+i*v)%R) = diff a (w+(j+i*a)/q))
    (hv : 6≤V) (pV : Pow2 (1+q*V)) (pK : Pow2 K) (dv : R ∣ K)
    (ek : e<K) (hc : (q+h)*c<K) (he : h*e<K) (eq : c+q*d₀=a*K+e)
    (ff : Fill q a R (z+c) K d₀ q) :
    ∃ x, Run (d₀+K*(a*V)) x (q+h) := by
  let Z := top q w j V
  let d := d₀+K*(a*V)
  let Q := K*(1+q*V)
  have hq : 0<q := by omega
  have eq' : c+q*d=a*Q+e := step_equation V eq
  have dvQ : R ∣ Q := Nat.dvd_trans dv (Nat.dvd_mul_right K _)
  have ed := f.residue dvQ eq'
  obtain ⟨X,u,Xc,Xr,ch,ok⟩ := ff (fun i => t (Z+i*a/q+i*(a*V)))
  have xc : c≤X := by omega
  have xr : (X-c)%R=z%R :=
    mod_cancel_r (z:=c) (by rw [Nat.sub_add_cancel xc,Xr])
  let y := X-c+K*Z
  have yr : y%R=z%R := (step_mod dv _ _).trans xr
  have st : X+K*Z=y+c := by unfold y; omega
  refine ⟨X+K*Z,run_extend hq (first_chunk pK ch Z V ok) ?_⟩
  intro i hi
  rw [st]
  apply (comparison f.sides (pK.mul pV) eq' y i).mpr
  have mid : (y+i*d+e)/Q=w+(j+i*a)/q := by
    rw [show y+i*d+e=(X-c+e)+K*top q w j V+i*d by unfold y Z; omega]
    exact phase w hq hj hv xc ch.1 ek hc he eq' i hi
  have res : (y+i*d)%R=(z+i*v)%R := by
    rw [mod_add_r yr,mod_add_l (mod_mul_l ed i)]
  have safe : (y+i*d)%R+(c+e)<R := res.symm ▸ (lo i hi).1
  rw [diff_mod f.radix _ _ safe,res,mid]
  exact (lo i hi).2

theorem arbitrary_lower {q a c e R v h : Nat} (f : Form q a c e R v)
    (u : Local q a c e R v h) (N : Nat) :
    ∃ Q d, N<Q ∧ N<d ∧ Pow2 Q ∧ d%2=1 ∧ d%R=v%R ∧
      c+q*d=a*Q+e ∧ ∃ x, Run d x (q+h) := by
  obtain ⟨z,w,j,hj,lo⟩ := u
  obtain ⟨V,hv,_,pV⟩ := radix f.odd 6
  obtain ⟨K,d₀,big,pK,dv,eq,ff⟩ := initial_data f.odd f.pos f.cop f.radix
    (show c≤z+c by omega) f.admissible (N+1+e+(q+h)*c+h*e+c+q*N)
  have run := local_run f hj lo (Nat.le_of_lt hv) pV pK dv
    (by omega) (by omega) (by omega) eq ff
  let d := d₀+K*(a*V)
  let Q := K*(1+q*V)
  have eq' : c+q*d=a*Q+e := step_equation V eq
  have ge : K≤Q := step_ge _ _ _
  have hd : N<d := by
    have le := Nat.mul_le_mul_right Q f.pos
    rw [Nat.one_mul] at le
    apply (Nat.mul_lt_mul_left (show 0<q by omega)).mp
    omega
  have pQ : Pow2 Q := pK.mul pV
  exact ⟨Q,d,by omega,hd,pQ,f.d_odd pQ (by omega) eq',
    f.residue (Nat.dvd_trans dv (Nat.dvd_mul_right K _)) eq',eq',run⟩

def Upper (q a c e R v h : Nat) : Prop :=
  ∀ Q d, 1024<Q → Pow2 Q → d%2=1 → d%R=v%R → c+q*d=a*Q+e → Obstruction a c e h Q d

theorem complete {q a c e R v h : Nat} (f : Form q a c e R v)
    (u : Local q a c e R v h) (up : Upper q a c e R v h) : InfiniteOdd (q+h) := by
  intro bound
  obtain ⟨Q,d,big,large,pQ,odd,res,eq,run⟩ := arbitrary_lower f u (bound+1024)
  exact ⟨d,by omega,odd,run,
    no_longer f.sides pQ eq (up Q d (by omega) pQ odd res eq)⟩

end TM

/- Source module: TmOpp.lean -/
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

/- Source module: TmHigh.lean -/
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

/- Source module: TmOne.lean -/
/-! Common low data when the correction has size one. -/

namespace TM

def Admissible (q a c e : Nat) : Prop :=
  ∃ U, Pow2 U ∧ (a*U+e)%q=c%q

theorem adm_coprime {q a c e : Nat} (cp : Nat.Coprime q (c+e))
    (sides : c=0 ∨ e=0) (adm : Admissible q a c e) : Nat.Coprime q a := by
  obtain ⟨U,_,eq⟩ := adm
  let g := Nat.gcd q a
  have gq : g∣q := Nat.gcd_dvd_left _ _
  have ga : g∣a := Nat.gcd_dvd_right _ _
  have gu : g∣a*U := Nat.dvd_trans ga (Nat.dvd_mul_right _ _)
  have eq' : (a*U+e)%g=c%g := by
    rw [← Nat.mod_mod_of_dvd (a*U+e) gq,eq,Nat.mod_mod_of_dvd _ gq]
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd gu,Nat.zero_add,Nat.mod_mod] at eq'
  have gb : g∣c+e := by
    apply Nat.dvd_of_mod_eq_zero
    rcases sides with h|h
    · rw [h,Nat.zero_add,eq',h,Nat.zero_mod]
    · rw [h,Nat.add_zero,←eq',h,Nat.zero_mod]
  have gd := Nat.dvd_gcd gq gb
  rw [cp.gcd_eq_one] at gd
  exact Nat.eq_one_of_dvd_one gd

theorem one_form {q a c e : Nat} (odd : q%2=1) (pos : 0<a) (one : c+e=1)
    (adm : Admissible q a c e) :
    ∃ v, v<32 ∧ v%2=1 ∧ Form q a c e 32 v := by
  have h : ∀ r : Fin 32, r.val%2=1 → ∀ t : Fin 2, ∃ v : Fin 32, v.val%2=1 ∧
      (t.val+r.val*v.val)%32 = (1-t.val)%32 := by decide +kernel
  have hq : q%32%2=1 := by omega
  obtain ⟨v,od,he⟩ := h ⟨q%32,by omega⟩ hq ⟨c,by omega⟩
  change (c+q%32*v.val)%32 = (1-c)%32 at he
  have eqv : (c+q*v.val)%32=e%32 := by
    rw [← mod_add_l (Nat.mod_mul_mod q v.val 32) c,he,show 1-c=e by omega]
  have se : c=0 ∨ e=0 := by omega
  refine ⟨v.val,v.isLt,od,odd,pos,?_,p32,se,by omega,adm,eqv⟩
  apply adm_coprime _ se adm
  rw [one]
  exact Nat.coprime_one_right q

theorem bottom5 {v i : Nat} (hv : v<32) (od : v%2=1) (hi : i<5) :
    ((67-2*v)+i*v)%32+1<32 ∧
      diff 1 (((67-2*v)+i*v)%32)=(!(i==0 || i==4)) := by
  have h : ∀ v : Fin 32, v.val%2=1 → ∀ i : Fin 5,
      let u := (67-2*v.val+i.val*v.val)%32
      u+1<32 ∧ diff 1 u = (!(i.val==0 || i.val==4)) := by decide +kernel
  exact h ⟨v,hv⟩ od ⟨i,hi⟩

theorem bottom7 {v i : Nat} (hv : v<32) (od : v%2=1) (hi : i<7) :
    ((47-v)+i*v)%32+1<32 ∧
      diff 1 (((47-v)+i*v)%32)=(!(i==3)) := by
  have h : ∀ v : Fin 32, v.val%2=1 → ∀ i : Fin 7,
      let u := (47-v.val+i.val*v.val)%32
      u+1<32 ∧ diff 1 u = (!(i.val==3)) := by decide +kernel
  exact h ⟨v,hv⟩ od ⟨i,hi⟩

end TM

/- Source module: TmLocal.lean -/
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

/- Source module: TmUp.lean -/
/-! Integer parts force upper bounds independent of the starting position. -/

namespace TM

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

theorem obstruction5 {d Q c e : Nat} (a : Nat) (one : c+e=1)
    (od : d%2=1) (ratio : 2*d<Q) : Obstruction a c e 5 Q d := by
  intro y eq
  rw [one] at eq
  have up := forced_up od eq
  have impossible : ∀ i, i<4 → (y+(i+1)*d)%4≠1 := by
    intro i hi hot
    have h1 := up i (by omega) (Or.inr hot)
    have h2 := up (i+1) (by omega) (Or.inl hot)
    have h3 : height y d e Q (i+1+1) ≤ height y d e Q i + 1 := by
      apply div_upper (by omega)
      rw [Nat.succ_mul,Nat.succ_mul]
      omega
    omega
  have a := impossible 0 (by decide)
  have b := impossible 1 (by decide)
  have c := impossible 2 (by decide)
  have f := impossible 3 (by decide)
  omega

theorem obstruction7 {d Q c e : Nat} (a : Nat) (one : c+e=1)
    (od : d%2=1) (low : Q<2*d) (high : 5*d<3*Q) : Obstruction a c e 7 Q d := by
  intro y eq
  rw [one] at eq
  have up := forced_up od eq
  have hp : 0<Q := by omega
  have top : ∀ i, height y d e Q (i+5) ≤ height y d e Q i + 3 := by
    intro i
    apply div_upper hp
    rw [Nat.add_mul]
    omega
  have bot : ∀ i, height y d e Q i + 1 ≤ height y d e Q (i+2) := by
    intro i
    apply div_lower hp
    rw [Nat.add_mul]
    omega
  have r : y%4=1 ∨ (y+d)%4=1 ∨ (y+2*d)%4=1 ∨ (y+3*d)%4=1 := by omega
  rcases r with r|r|r|r
  · have a := up 0 (by decide) (by omega)
    have b := up 3 (by decide) (by omega)
    have c := up 4 (by decide) (by omega)
    have l := bot 1
    have h := top 0
    simp only [Nat.reduceAdd] at a b c l h
    omega
  · have a := up 1 (by decide) (by omega)
    have b := up 4 (by decide) (by omega)
    have c := up 5 (by decide) (by omega)
    have l := bot 2
    have h := top 1
    simp only [Nat.reduceAdd] at a b c l h
    omega
  · have a := up 2 (by decide) (by omega)
    have b := up 5 (by decide) (by omega)
    have c := up 6 (by decide) (by omega)
    have l := bot 3
    have h := top 2
    simp only [Nat.reduceAdd] at a b c l h
    omega
  · have a := up 2 (by decide) (by omega)
    have b := up 3 (by decide) (by omega)
    have c := up 6 (by decide) (by omega)
    have l := bot 4
    have h := top 2
    simp only [Nat.reduceAdd] at a b c l h
    omega

end TM

/- Source module: TmFamilies.lean -/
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

/- Source module: TmCommon.lean -/
namespace TM

theorem off_boundary {n : Nat} (hn : 10≤n) (ev : n%4=2) :
    InfiniteOdd n ∨ ∃ l : Nat, 2≤l ∧ n=2^l+6 := by
  let y := n-5
  let l := y.log2
  let P := 2^l
  have yn : n=y+5 := by unfold y;omega
  have hy : y≠0 := by omega
  have yl : y%4=1 := by omega
  have pl : P≤y := Nat.log2_self_le hy
  have ph : y<2*P := by
    rw [Nat.mul_comm,show P=2^l from rfl,←Nat.pow_succ]
    exact (Nat.log2_lt hy).mp (Nat.lt_succ_self _)
  have le : 2≤l := by
    apply Nat.le_of_not_lt
    intro h
    have small : P≤2 := Nat.pow_le_pow_right (by decide : 0<2) (show l≤1 by omega)
    omega
  have p : Pow2 P := ⟨l,rfl⟩
  have pg : 4≤P := Nat.pow_le_pow_right (by decide : 0<2) le
  have p4m : P%4=0 := Nat.mod_eq_zero_of_dvd (p4.dvd p pg)
  have odd : y%2=1 := by omega
  by_cases eq : y=P+1
  · exact Or.inr ⟨l,le,by change n=P+6; omega⟩
  left
  by_cases h : 4*P < 3*y
  · have f := family5 odd (by omega) (by omega) (by omega) rfl (adm_less odd p pl)
    rwa [←yn] at f
  let q := y-2
  have yq : y=q+2 := by unfold q;omega
  have qn : n=q+7 := by omega
  have qp : q%2=1 := by omega
  have a1 : 16≤P := by omega
  have a2 : P%16=0 := Nat.mod_eq_zero_of_dvd
    (Pow2.dvd (A:=16) ⟨4,rfl⟩ p a1)
  by_cases b : 4*q<5*P
  · have half : Pow2 (P/2) := by
      refine ⟨l-1,?_⟩
      have pp : P=2^(l-1)*2 := by
        rw [←Nat.pow_succ,show (l-1).succ=l by omega]
      rw [pp,Nat.mul_div_cancel _ (by decide)]
    have f := family7 qp (by omega) (by omega) (by omega) (by omega) rfl
      (adm_less qp half (by omega))
    rwa [←qn] at f
  · have f := family7 qp (by omega) (by omega) (by omega) (by omega) rfl
      (adm_more qp (p2.mul p) (by omega))
    rwa [←qn] at f

theorem common_lengths {n : Nat} (hn : 8≤n) :
    InfiniteOdd n ∨ ∃ l : Nat, 2≤l ∧ n=2^l+6 := by
  by_cases h : n%2=1
  · exact Or.inl (all_odd (by omega) h)
  by_cases b : n%4=0
  · exact Or.inl (all_four hn b)
  exact off_boundary (by omega) (by omega)

end TM

/- Source module: TmTriple.lean -/
/-!
  Find three reliable low residues whose differences alternate.
  The search itself is not trusted: each triple is checked by the kernel.
-/

namespace TM

def res (R z v i : Nat) := (z+i*v)%R
def dlow (R b z v i : Nat) := diff b (res R z v i)

def good3 (R b z v h i j k : Nat) : Prop :=
  i<j ∧ j<k ∧ k≤h ∧ res R z v i+b<R ∧ res R z v j+b<R ∧ res R z v k+b<R ∧
  dlow R b z v i ≠ dlow R b z v j ∧ dlow R b z v j ≠ dlow R b z v k

instance (R b z v h i j k : Nat) : Decidable (good3 R b z v h i j k) := by
  unfold good3
  infer_instance

def seek (b v z : Nat) (pred : Bool → Bool) : Nat → Nat → Nat
  | 0, n => n
  | m+1, n =>
    if res 256 z v n+b<256 && pred (dlow 256 b z v n)
    then n else seek b v z pred m (n+1)

def ii (b v z : Nat) := seek b v z (fun _ => true) 14 0
def jj (b v z : Nat) := seek b v z
  (fun t => t != dlow 256 b z v (ii b v z)) 14 (ii b v z+1)
def kk (b v z : Nat) := seek b v z
  (fun t => t != dlow 256 b z v (jj b v z)) 14 (jj b v z+1)

def TripleTable (b v h : Nat) : Prop :=
  ∀ z : Fin 256, good3 256 b z.val v h (ii b v z.val) (jj b v z.val) (kk b v z.val)

instance (b v h : Nat) : Decidable (TripleTable b v h) := by
  unfold TripleTable
  infer_instance

set_option maxHeartbeats 4000000 in
theorem table11 : TripleTable 11 221 13 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem table13a : TripleTable 13 13 7 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem table13b : TripleTable 13 141 7 := by decide +kernel

end TM

/- Source module: TmBoundary.lean -/
namespace TM

theorem match_low {R b y d v : Nat} (p : Pow2 R) (h : d%R=v%R) (i : Nat)
    (good : res R (y%R) v i+b<R) :
    dlow R b (y%R) v i = diff b (y+i*d) := by
  have he : res R (y%R) v i=(y+i*d)%R := by
    unfold res
    rw [Nat.mod_add_mod,mod_add_l (mod_mul_l h i)]
  unfold dlow
  rw [he] at good ⊢
  exact (diff_mod p b _ good).symm

theorem obstruct_three {Q d b v h : Nat} (p : 0<Q) (dd : d%256=v%256)
    (ratio : h*d<Q) (tab : TripleTable b v h) :
    Obstruction b b 0 h Q d := by
  intro y eq
  simp only [Nat.add_zero] at eq
  let z := y%256
  let i := ii b v z
  let j := jj b v z
  let k := kk b v z
  have good : good3 256 b z v h i j k := tab ⟨z,Nat.mod_lt _ (by decide)⟩
  obtain ⟨ij,jk,kh,gi,gj,gk,ne1,ne2⟩ := good
  have pt : Pow2 256 := ⟨8,rfl⟩
  have ei := (match_low pt dd i gi).trans (eq i (by omega))
  have ej := (match_low pt dd j gj).trans (eq j (by omega))
  have ek := (match_low pt dd k gk).trans (eq k (by omega))
  have le1 := Nat.mul_le_mul_right d (Nat.le_of_lt ij)
  have le2 := Nat.mul_le_mul_right d (Nat.le_of_lt jk)
  have le3 := Nat.mul_le_mul_right d kh
  have lt1 : (y+i*d)/Q < (y+j*d)/Q := by
    apply Nat.lt_of_le_of_ne (Nat.div_le_div_right (by omega))
    intro hh
    exact ne1 (ei.trans ((congrArg (diff b) hh).trans ej.symm))
  have lt2 : (y+j*d)/Q < (y+k*d)/Q := by
    apply Nat.lt_of_le_of_ne (Nat.div_le_div_right (by omega))
    intro hh
    exact ne2 (ej.trans ((congrArg (diff b) hh).trans ek.symm))
  have bound : (y+k*d)/Q ≤ (y+i*d)/Q+1 := div_upper p (by omega)
  omega

theorem boundary_family {q b v h r w z : Nat} (odd : q%2=1) (positive : 0<b)
    (bo : b%2=1) (cp : Nat.Coprime q b) (large : h*b<q)
    (suf : (b+q*v)%256=0) (tab : TripleTable b v h) (rh : r≤h)
    (word : ∀ i : Fin h,
        res 256 z v i.val+b<256 ∧
        dlow 256 b z v i.val = diff b (w+(if i.val<r then 0 else 1))) (rpos : 0<r) :
    InfiniteOdd (q+h) := by
  have f : Form q b b 0 256 v := by
    refine ⟨odd,positive,cp,⟨8,rfl⟩,Or.inr rfl,bo,⟨1,⟨0,rfl⟩,?_⟩,suf⟩
    rw [Nat.mul_one,Nat.add_zero]
  have rb := Nat.mul_le_mul_right b rh
  have rp := Nat.mul_pos rpos positive
  have localData : Local q b b 0 256 v h := by
    refine ⟨z,w,q-r*b,by omega,?_⟩
    intro i hi
    have e0 : (q-r*b+i*b)/q=if i<r then 0 else 1 := by
      split
      · next lt =>
          have le := Nat.mul_lt_mul_of_pos_right lt positive
          exact Nat.div_eq_of_lt (by omega)
      · next ge =>
          have le := Nat.mul_le_mul_right b (Nat.le_of_not_lt ge)
          have u := Nat.mul_le_mul_right b (Nat.le_of_lt hi)
          exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [e0]
    exact word ⟨i,hi⟩
  apply complete f localData
  intro Q d hQ p _ hd eq
  apply obstruct_three p.pos hd _ tab
  have u : h*d<1*Q := ratio_lt (by omega) eq (by omega) (by omega)
  omega

theorem even_mod11 (k : Nat) :
    let v := 2^(2*k)%11
    v=1 ∨ v=4 ∨ v=5 ∨ v=9 ∨ v=3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Nat.mul_succ,Nat.pow_add,←Nat.mod_mul_mod]
    rcases ih with a|a|a|a|a <;> rw [a] <;> decide

theorem odd_mod13 (k : Nat) :
    let v := 2^(2*k+1)%13
    v=2 ∨ v=8 ∨ v=6 ∨ v=11 ∨ v=5 ∨ v=7 := by
  induction k with
  | zero => decide
  | succ k ih =>
    dsimp only at ih ⊢
    rw [show 2*k.succ+1=2*k+1+2 by omega,Nat.pow_add,←Nat.mod_mul_mod]
    rcases ih with a|a|a|a|a|a <;> rw [a] <;> decide

theorem even_coprime {l : Nat} (h : l%2=0) (le : 256≤2^l) : Nat.Coprime (2^l-7) 11 := by
  have pat := even_mod11 (l/2)
  rw [show 2*(l/2)=l by omega] at pat
  dsimp only at pat
  have r : ∀ i : Fin 11, i.val≠0 → Nat.gcd i.val 11=1 := by decide +kernel
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
  exact r ⟨(2^l-7)%11,by omega⟩ (by dsimp;omega)

theorem odd_coprime {l : Nat} (h : l%2=1) (le : 128≤2^l) : Nat.Coprime (2^l-1) 13 := by
  have pat := odd_mod13 (l/2)
  rw [show 2*(l/2)+1=l by omega] at pat
  dsimp only at pat
  have r : ∀ i : Fin 13, i.val≠0 → Nat.gcd i.val 13=1 := by decide +kernel
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
  exact r ⟨(2^l-1)%13,by omega⟩ (by dsimp;omega)

theorem boundary {l : Nat} (hl : 7≤l) : InfiniteOdd (2^l+6) := by
  by_cases e : l=7
  · subst l
    exact boundary_family (q:=127) (r:=5) (w:=0) (z:=41) (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
      table13b (by decide) (by decide +kernel) (by decide)
  have le : 8≤l := by omega
  have p : 256≤2^l := Nat.pow_le_pow_right (by decide : 0<2) le
  have m : 2^l%256=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 le)
  rcases Nat.mod_two_eq_zero_or_one l with h|h
  · rw [show 2^l+6=2^l-7+13 by omega]
    exact boundary_family (r:=10) (w:=1) (z:=150) (by omega) (by decide)
      (by decide) (even_coprime h p) (by omega) (by omega) table11
      (by decide) (by decide +kernel) (by decide)
  · rw [show 2^l+6=2^l-1+7 by omega]
    exact boundary_family (r:=5) (w:=0) (z:=41) (by omega) (by decide)
      (by decide) (odd_coprime h (by omega)) (by omega) (by omega) table13a
      (by decide) (by decide +kernel) (by decide)

end TM

/- Source module: TmClose.lean -/
/-!
  For 22, 38 and 70 we can bypass high-word enumeration entirely.
  The low differences always alternate twice inside a short interval.
-/

namespace TM

def CloseTable (R b v M : Nat) : Prop :=
  ∀ z : Fin R, ∃ i : Fin 8, ∃ j k : Fin (M-1),
    good3 R b z.val v 9 i.val (i.val+j.val+1) (i.val+k.val+2)

instance (R b v M : Nat) : Decidable (CloseTable R b v M) := by
  unfold CloseTable
  infer_instance

set_option maxHeartbeats 4000000 in
theorem close22 : CloseTable 64 3 15 2 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem close38 : CloseTable 64 7 51 4 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem close70 : CloseTable 128 7 19 4 := by decide +kernel

end TM

/- Source module: TmIsolated.lean -/
namespace TM

theorem short_span {Q d a b R v M : Nat} (p : 0<Q) (pR : Pow2 R)
    (dd : d%R=v%R) (ratio : M*d<Q) (tab : CloseTable R b v M) :
    Obstruction a 0 b 9 Q d := by
  intro y eq
  simp only [Nat.zero_add] at eq
  obtain ⟨i,u,w,good⟩ := tab ⟨y%R,Nat.mod_lt _ pR.pos⟩
  let j := i.val+u.val+1
  let k := i.val+w.val+2
  change good3 R b (y%R) v 9 i.val j k at good
  obtain ⟨ij,jk,kh,gi,gj,gk,ne1,ne2⟩ := good
  have ei := (match_low pR dd _ gi).trans (eq i.val (by omega))
  have ej := (match_low pR dd _ gj).trans (eq j (by omega))
  have ek := (match_low pR dd _ gk).trans (eq k (by omega))
  have le1 := Nat.mul_le_mul_right d (Nat.le_of_lt ij)
  have le2 := Nat.mul_le_mul_right d (Nat.le_of_lt jk)
  have le3 := Nat.mul_le_mul_right d (show k≤i.val+M by unfold k; omega)
  rw [Nat.add_mul i.val M] at le3
  have lt1 : (y+i.val*d+b)/Q < (y+j*d+b)/Q := by
    apply Nat.lt_of_le_of_ne (Nat.div_le_div_right (by omega))
    intro hh
    exact ne1 (ei.trans ((congrArg (diff a) hh).trans ej.symm))
  have lt2 : (y+j*d+b)/Q < (y+k*d+b)/Q := by
    apply Nat.lt_of_le_of_ne (Nat.div_le_div_right (by omega))
    intro hh
    exact ne2 (ej.trans ((congrArg (diff a) hh).trans ek.symm))
  have bound : (y+k*d+b)/Q ≤ (y+i.val*d+b)/Q+1 := div_upper p (by omega)
  omega

theorem exceptional {q a b R v M z w j : Nat} (f : Form q a 0 b R v)
    (small : M*b≤1024) (low : M*a<q) (tab : CloseTable R b v M)
    (hj : j<q) (pattern : ∀ i : Fin 9,
      (z+i.val*v)%R+b<R ∧ diff b ((z+i.val*v)%R) = diff a (w+(j+i.val*a)/q)) :
    InfiniteOdd (q+9) := by
  have h : Local q a 0 b R v 9 := by
    refine ⟨z,w,j,hj,?_⟩
    intro i hi
    rw [Nat.zero_add]
    exact pattern ⟨i,hi⟩
  apply complete f h
  intro Q d hQ pQ _ eq he
  apply short_span pQ.pos f.radix eq _ tab
  have t : M*d<1*Q := ratio_lt (by omega) he (by omega) (by omega)
  omega

theorem length22 : InfiniteOdd 22 := by
  have f : Form 13 5 0 3 64 15 := by
    refine ⟨by decide,by decide,by decide +kernel,⟨6,rfl⟩,Or.inl rfl,by decide,
      ⟨2,p2,by decide⟩,by decide⟩
  exact exceptional (z:=34) (w:=13) (j:=12) f (by decide) (by decide) close22
    (by decide) (by decide +kernel)

theorem length38 : InfiniteOdd 38 := by
  have f : Form 29 5 0 7 64 51 := by
    refine ⟨by decide,by decide,by decide +kernel,⟨6,rfl⟩,Or.inl rfl,by decide,
      ⟨16,⟨4,rfl⟩,by decide⟩,by decide⟩
  exact exceptional (z:=40) (w:=7) (j:=28) f (by decide) (by decide) close38
    (by decide) (by decide +kernel)

theorem length70 : InfiniteOdd 70 := by
  have f : Form 61 9 0 7 128 19 := by
    refine ⟨by decide,by decide,by decide +kernel,⟨7,rfl⟩,Or.inl rfl,by decide,
      ⟨128,⟨7,rfl⟩,by decide⟩,by decide⟩
  exact exceptional (z:=24) (w:=31) (j:=50) f (by decide) (by decide) close70
    (by decide) (by decide +kernel)

end TM

/- Source module: TmBits.lean -/
/-! Parallel exact verification of all starts in two consecutive blocks.
    The kernel can use its natural-number bit operations on the whole word. -/

namespace TM

def ones (m : Nat) : Nat := (1 <<< m)-1

theorem ones_bit (m i : Nat) : (ones m).testBit i = decide (i<m) := by
  rw [ones,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

def bits : Nat → Nat
  | 0 => 0
  | n+1 =>
    let w := bits n
    w ||| ((w ^^^ ones (2^n)) <<< (2^n))

theorem top_bit {x B : Nat} (p : Pow2 B) (l : B≤x) (h : x<2*B) :
    t x = !(t (x-B)) := by
  have e := t_block p (show x-B<B by omega) 1
  rw [Nat.mul_one,Nat.sub_add_cancel l,show t 1 = true by decide +kernel,Bool.xor_true] at e
  exact e

theorem packed (k x : Nat) :
    (bits k).testBit x = (t x && decide (x<2^k)) := by
  induction k generalizing x with
  | zero =>
    by_cases e : x=0
    · subst x; decide +kernel
    · have h : ¬x<2^0 := by omega
      simp [bits,h]
  | succ k ih =>
    rw [bits]
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_xor,ones_bit,ih,ih,Nat.pow_succ]
    by_cases l : x<2^k
    · simp [l,show ¬x≥2^k by omega,show x<2^k*2 by omega]
    by_cases h : x<2^k*2
    · have e := top_bit (x:=x) (B:=2^k) ⟨k,rfl⟩ (by omega) (by omega)
      simp [l,h,show x≥2^k by omega,show x-2^k<2^k by omega,e]
    · simp [l,h,show ¬ x-2^k<2^k by omega]

def gaps (m d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => gaps m d n ||| (m ^^^ (m >>> ((n+1)*d)))

theorem gaps_zero {m d x n : Nat} (same : ∀ i, i≤n →
    m.testBit (x+i*d) = m.testBit x) : (gaps m d n).testBit x = false := by
  induction n with
  | zero => simp [gaps]
  | succ n ih =>
    have e := ih (fun i h => same i (by omega))
    rw [gaps,Nat.testBit_or,e,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm _ x,
        same _ (Nat.le_refl _),Bool.xor_self]
    rfl

def rises (k d n : Nat) : Bool :=
  let mask := ones (2*(2^k))
  gaps (bits (k+2)) d n &&& mask == mask

theorem finite_block {k d x n : Nat} (span : n*d<2^k) (small : x<2*2^k)
    (r : rises k d n = true) : ¬Run d x (n+1) := by
  intro run
  have he : (gaps (bits (k+2)) d n &&& ones (2*2^k)) = ones (2*2^k) :=
    by simpa [rises] using r
  have b := congrArg (fun w : Nat => w.testBit x) he
  dsimp only at b
  rw [Nat.testBit_and,ones_bit,decide_eq_true small,Bool.and_true] at b
  have same : ∀ i, i≤n →
      (bits (k+2)).testBit (x+i*d) = (bits (k+2)).testBit x := by
    intro i hi
    have u := Nat.mul_le_mul_right d hi
    have l : x+i*d<2^(k+2) := by rw [Nat.pow_succ,Nat.pow_succ]; omega
    rw [packed,packed,decide_eq_true l,decide_eq_true (show x<2^(k+2) by omega),
        run _ (by omega)]
  rw [gaps_zero same] at b
  exact Bool.false_ne_true b

theorem diff_split {U r : Nat} (p : Pow2 U) (hr : r<U)
    (y i : Nat) (hi : i<U) :
    diff i (r+U*y) = if r+i<U then diff i r
      else (t r ^^ t (r+i-U) ^^ diff 1 y) := by
  unfold diff
  rw [t_block p hr]
  split
  · next h =>
    rw [show r+U*y+i=r+i+U*y by omega,t_block p h,xor_cancel]
  · next h =>
    rw [show r+U*y+i=r+i-U+U*(y+1) by rw [Nat.mul_succ]; omega,
        t_block p (by omega : r+i-U<U)]
    cases t r <;> cases t (r+i-U) <;> cases t y <;> cases t (y+1) <;> rfl

theorem two_blocks {U : Nat} (p : Pow2 U) (x : Nat) :
    ∃ z, z<2*U ∧ ∀ i, i<U → diff i z=diff i x := by
  have h : ∃ w, w<2 ∧ diff 1 w=diff 1 (x/U) := by
    cases diff 1 (x/U)
    · exact ⟨1,by decide,by decide +kernel⟩
    · exact ⟨0,by decide,by decide +kernel⟩
  obtain ⟨w,hw,he⟩ := h
  have hr := Nat.mod_lt x p.pos
  refine ⟨x%U+U*w,by rw [Nat.mul_comm 2 U]; exact two_digits_lt hr hw,?_⟩
  intro i hi
  have e := diff_split p hr (x/U) i hi
  rw [Nat.mod_add_div] at e
  rw [diff_split p hr w i hi,e,he]

theorem all_bound {k d n : Nat} (span : n*d<2^k) (r : rises k d n = true) :
    ∀ x, ¬Run d x (n+1) := by
  intro x run
  obtain ⟨z,hz,he⟩ := two_blocks (U:=2^k) ⟨k,rfl⟩ x
  apply finite_block span hz r
  intro i hi
  have ub := Nat.mul_le_mul_right d (Nat.le_of_lt_succ hi)
  have e := he (i*d) (by omega)
  unfold diff at e
  rw [run i hi,Bool.xor_self] at e
  revert e
  cases t z <;> cases t (z+i*d) <;> decide

end TM

/- Source module: TmScale.lean -/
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

/- Source module: TmAllLarge.lean -/
namespace TM

theorem scale_odd {a n : Nat} (pa : 0<a) (small : n≤14)
    (base : Exact (128*a+1) n) : InfiniteOdd n := by
  intro bound
  let k := 2*bound+7
  have bk : 128≤2^k :=
    Nat.pow_le_pow_right (by decide : 0<2) (show 7≤k by unfold k;omega)
  have hk : k%2=1 := by unfold k;omega
  have big : bound<2^k*a+1 := by
    have h : 2^k≤2^k*a := by simpa using Nat.mul_le_mul_left (2^k) pa
    have h' : k<2^k := Nat.lt_two_pow_self
    have l : bound≤k := by unfold k;omega
    omega
  have even := Pow2.even (A:=2^k) ⟨k,rfl⟩ (by omega)
  refine ⟨2^k*a+1,big,?_,?_,?_⟩
  · rw [Nat.add_mod,Nat.mul_mod,even,Nat.zero_mul]
  · exact scale_transfer (k:=7) (by decide) hk (by decide) bk (by omega) base.1
  · intro x hx
    obtain ⟨u,hu⟩ := scale_transfer hk (l:=7) (by decide) bk (by decide)
      (by omega : n+1≤15) ⟨x,hx⟩
    exact base.2 u hu

theorem verify_short {a n k x : Nat} (pa : 0<a) (small : n≤14)
    (start : ∀ i : Fin n, t (x+i.val*(128*a+1))=t x)
    (span : n*(128*a+1)<2^k) (r : rises k (128*a+1) n=true) : InfiniteOdd n :=
  scale_odd pa small ⟨⟨x,fun i hi => start ⟨i,hi⟩⟩,all_bound span r⟩

theorem length6 : InfiniteOdd 6 :=
  verify_short (a:=3) (x:=637) (k:=12) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)

theorem length7 : InfiniteOdd 7 :=
  verify_short (a:=9) (x:=4235) (k:=13) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)

theorem length10 : InfiniteOdd 10 :=
  verify_short (a:=17) (x:=13970) (k:=15) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)

theorem length14 : InfiniteOdd 14 :=
  verify_short (a:=37) (x:=79146) (k:=17) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel)

/-- For every length at least six and every threshold, some larger odd
    difference has that exact maximum in the infinite Thue--Morse word. -/
theorem every_large {n : Nat} (hn : 6≤n) : InfiniteOdd n := by
  by_cases small : n<8
  · have r : n=6 ∨ n=7 := by omega
    rcases r with rfl|rfl
    · exact length6
    · exact length7
  rcases common_lengths (by omega : 8≤n) with done|⟨l,le,rfl⟩
  · exact done
  by_cases large : 7≤l
  · exact boundary large
  have r : l=2 ∨ l=3 ∨ l=4 ∨ l=5 ∨ l=6 := by omega
  rcases r with rfl|rfl|rfl|rfl|rfl
  · exact length10
  · exact length14
  · exact length22
  · exact length38
  · exact length70

#print axioms every_large

end TM

/- Source module: TmData.lean -/
/-! A candidate finite certificate. No facts are assumed about these data. -/

namespace TM.Finite

def rawOffset : Nat := 0x491289009249000b1a2912512448d18d10da45a44368968911b46344a24924811a45b4412482400d2252240000

def rawParent : Nat := 0xb2983a9f296b0f45385fa80a25c28004e751064661ea3d99ae25213816e1fcdea0d990366443a9f289dd04ee47199f688f13536f1f4d2b95b4613eb44b1bc38393326517c1fa09d6e6f8806b178180ca4cd07998a620ea208000

def rawNext : Nat := 0x1f307ee59b060c173060c184460f58284ec1d3060e5c30670e139710583466c183262c183060620307ef582c62c1f3d52c183c76c18264ac182474b18b970d1b901ed9ab466992b236c182c62c182f5cb54ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080

def rawCap : Nat := 0x2082082082082082082082082082082082082082082082082082082082075c81a6605d65544d246080e34c2ca2481c61440c2040

def rawStart : Nat := 0x9000000810011000800000010001000106482a4081000080400140002e00004804541040420000c2100450041800009801404140200e400808981080800180001000000102c24080140000544000000101000001100890084100004000000001

def rawStates : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbe77ebddbe77ebdffffffffffffffffffffffffffffffffffffffffdbe77ebdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbf7ffffffffffffffffffffffffffffffffffdbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffdfffffeff7ffffffffffffffffffb4934197fffffffffffffffff597f597fd93c9bf7bdfffdfffcffbffdfdfffdffbdefbfff7d7f3b7ffd3cf9ffffffdffffffffffffd77bdfe9bffdbfffffffffffffffffdfcfd7fffbfffbdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbe77ebddbe77ebdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbe77ebdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffdbfffff7fff7fffffffffffbffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffdffffffffffffffffffef5dbd7fffffffffffffffffffffffffffffffffef5dbd7fffffffffffffffffff7fff7ffffdbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7fffffffffffffffffffffffffffffffffffffbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbfffffffffffffffffffdbffffffffffffffffffffffffffffffffffffffffffbfffffffffdfffffeffffffffdffffffffffffffffffffffffffbfffffffffffbdffffffdfffffffdfffffffdffffdffffefffffbdfffffbf7ffffffffffffffffffffffffffffffffffdbffffffffffffffffffffffffffffffffffffffffffbfffffffffdfffffeffffffffdffffffffffffffffffffffffffffffffffbfffdfffffffdffffffffffffffffffffffffffffdffdffffffbf7ffffffffffffffffffffffffefffffffeffffbf7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbffffffffffffffffffffffffffffffffffffffdbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbf7fffffffffffffffffffffffffffffffff7ffefffefffffffffffffffffffefffe7ffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb9ef9ff79dffddffd93c9bff597f597ffffffffffcbdbffd7dff7dffffeffff7fffffffffefe7ffff7fff7ffffdbfffdfffdff7feffffffbfffffffe9bffdbffd9f79dfefffffffffff7dfff7d3c79ff7d3d3b7fbfffbdfdfc7d7ffb4934197fffffff7ffffefff7ffffffffffeffffb4934197ff7fff7ffffdbffff597f597fd93c9bf7dfffdffffebdffdd7fff6ffffbefdffb7f3d7f7f6f3c7ffffff7fffeffffffffdb77dffe9bffdbfbffffffffeffffffffd7fffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7ffffffefffefffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffefffeffffffffffffffffffffffffffffffff7ffefffefffffffffffffffffffefffe7ffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbffdbe77ebddbe77ebdfffff7dffffff7dfffffdbffffffffffffffffffdbe77ebdfffffdfffffffffffffffffffffffdffffdfffffffdfffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfffff7fff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffdffffffffffffffff7fffef5dbd7fffffffffffffffffffffffffffffffffef5dbd7fffffffffffffffffff7fff7ffffdbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd9fffffffffffffffffffff7ffffffefffefffefd9fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffeffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffff7ffefffeffffffffffffffffffffffffffffffff7ffefffefffffffffffffffffffefffe7ffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbf7fffffffdffffffbffffffffffffffffffffffbf7ffffffffdfffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffbffffffffffffffffffffffffffffffffffffffffdffffffffffffffdbfffff07f7f770eee28eee065c3a602e482e48fdbfffff727e7e763bf82ffcffffffbfffffffbff9bffdbbbff3cffbf6f7f7e7f9bffdaffff3cfbff7f7f7b73a74167c0eeeeee0fdbffdbffdbfffff0ffc3bd06e6e6a4ef7f3c7f7f1bbfdbf06482a40f9bffdbff9bffdbffeffffffbfffffff06482a40bff2cffa76f7f7e62e482e48065c3a60aee28eee667e5e762ff827fc06f7f7704e6a6e6607ec2ff0fffffefdfdb7fdbf0eeeae603a74167cf7f777f7fff34ffff9bfedb7f7f3c7f7ffffbf7fffffffdffffffbffffffffffffffffffffffbf7ffffffffdfffffefffffffffffffffffffffffbffffffffffffffffffffffffdffffffdfffffffdfffffffdfffffffbdffbdffffffffffffffffffffffffffffffffffbdfffdffffefdbffffffffffffffffffffffffffffffffffffffdbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffefffffffffffffffffffffffffffffffffffffffefffffffffffffffffffeffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbf7fffffffffffffffffffffffffffffffffffdfbf7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffefff7ffffffefffefffeffffffffffffff7fffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffefffffffffffffffffffffebbffffffffefffffffff7fffffbffffbf7ffefffeffffffffffffffffffffffffffffffff7ffefffefffffffffffffffffffefffe7ffffffeffffefffffffff7fffffbffffffffff7feffffffbffffffffff7ffffffffffffefffffffffff7ffeffffffffffffffffffffffbffbfffffffffffffffb9ff9fff9dffddffd93c9bff597f597ffffffffffcbdbfdd7dff6dffffeffff7fffffffffefe7ffff7fff7ffffdbfffdfffdff7feffffffbfffffffe9bffdbffd97f9dfefffffffffff7ffff6d3c7dfb7d3d3f7fbfffbdfdfc7d7feb4934197dfffdfdfffeff3ffffffffffffffffffb4934197fffffffdfffffefff597f597fd93c9bf7bdfffdfffcffbffdfdfffdffbdefbfff7d7f3b7ffd3cf9ffffffdfffbffffffffd77bdfe9bffdbfffffffffffffffffdfcfd7fffbfffbdfffdfffffffffffffffffffff7ffffffefffefffeffdfffffffffffffffffffffffffffffffffffffffffffffffffeffffffffff7fffffffffffffffffffffffffbff7ffefffffffffffffffffffffffffffffffffffffffffffffffffbffffff7ffefffefffffebfffffffbdfffbfffff7ffffff7ffefffedbe77ebddbe77ebdfffe7ffe7fff7ffeffffefffff7fff5ffffdbbfffffffff7fefffeffbffffffdfbffffffdbe77ebdefffffff7ffe7fffffe7ffffdff7ffffffffffbffff7ffffffdffffffffffffffffffffffffdbfffff7fff7fffdfffffffbffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffdfffffffdffffffffffffffffffef5dbd7fffffffffffffffff7ffffffffffeffffef5dbd7fffffff7fffffbfffff7fff7ffffdbfffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffeffffffffffffdffffffffffbffffffffefffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd9fffffffdfffdfffdffbfffffffffffffffffffd9ffffffffffffffffffffffffffdfffffffdffffdffbfffffffffdfffffeffffdfffdffffffffffffffffffffffffffbfffffffffffbdffffffdfffffffdfffffffdffffdffbdeffdffbdfffffbf7f07f7f770eee28eee065c3a602e482e48ffffbf7f767e5e763ff827fcbffffffffefffffff9bffdbfbff3cffbf6f7f7e7f9bffdbffff3cffff7f7f7f73a74167c0eeeeee0fdb7fdbfffffffff07ec3ff04e6a6e6ef7f3c7f7f9bfedb706482a40f9bff9aff9bffd9bffffffbfffffffbf06482a40aff38ffbe6f7f7672e482e48065c3a60eee286ea727e7e663bf82ff807f7d760666e6a4e0ff83bd0fdbffffffd9ffdbf06eaeee03a74167cf777f7b7fff1cfbff1bbf99fd7e3c7f7fdbfffffffdfffffffdffffffffffffffffffffffdbffffffffffffffffffffffffffffffffffffffffffbffffeffffddffffeffffffffdffffff7ffffffdffffffffffffffffffffbff7dfffffffdffffffffffffffffffffdfffffffdffdffffdfbf7f7ffffffffffeffff7ffffffefffefffeffdfbf7f7fffff7ffffebfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffeaefffffefffffdffffffffffaffffffeeefffffeffff7fffbeffffbf7ffefffefb9ef9ff79dffddffd93c9bff597f5977ffefffeffcbdbffd7dff7dffffe7ede7fff7bfcffebe7fff77fff7ffff9bfffd7ffdff7feffdeeebffff7f8e9b7fdbffd9f79dfeffffdea7ffe7dfff7d3c79ff7d3d3b7fbfff99fdfc7d7ffb4934197efdff7f7efdfcfff7fdf7ffeffde7ffeb4934197fe7fff7fbffdbffff597f597fd93c9bf7dfffdfbffe3dffdd7f7f6ffffbefdefb7f3d7f7f6f3c7ff7ffe7fffaeffeff7fdb77dffe9bffdbfafffbffdeefffe7ff7d3fffefffffdbe7ffefffefffff7ffffffdffffebdbfffbd7fff7f7ffefffeffff3fffffff7f7f7ffeffee7ffefffa7ebcffe75ae77ebd9be67ebd3d7eeffbbd7eeffa7ebdffe6fffffebdffffffffdbe77ebc77fafffeff7ffffffffdffffb6fbfffeefff3d7eef5dbd7fffffffdffffffbfffffffdfffffffdffef5dbd7fffeffffddffffeffff7fef7ffffdbff7ffdeffffffdfffffffdfffff7fdffffffffffffffffffffffffffdfffbff7fffffdffffefff7ffffffffdffffffff7ffffdfffffffdffffffd9fffff07f7f770eee28eee065c3a602e482e48fd9fffff727e7e763bf82ffcfdffff9fffbffbbff9bffdbbbff3cffbf6f7f7e7f9bffdaffff3cfb7f7f7e7b73a74167c0eeeeee0fdbffdbff9bfffbf0ffc3bd06e6e6a4ef7f3c7f7f1bbfdbf06482a40f9bffdbbf9bffdaffebffbffbdffffdf06482a40bff2cfba76f7f7a62e482e48065c3a60aee28eee667e5e762ff827fc06f7f7704e6a6e6607ec2ff0fbfffebdfdb7fdbf0eeeae603a74167cf7f777f7fff34ffff9bfedb7f7f3c7f7ffdfbf7ffb9d59cef95f71daed93c9bfe597f597ffdfbf7fffc9d1ecd75fd4daff6fffffdffdffffff4fe3ffff5df55fff5d99ffdfdddfd7feeffdff9ffffdffe99fecb57996b95febdfd7fffd9fd6fdd6d3c75fb7c393f7799efbdfdfc7d2dcb4934197dbc757dddbc752fff7fdbc77ff7bad7db4934197dbe7749ddbe758bdd597b597fd83c93f7b1ffbdfbf4de3dfde5ddbd7f9dcfbdfd7c7b3b5dfc3ce1fffd7d4fddbe7529dfbd73b5fe997fdabdbff58bdfbef749d5fced3dffbdff8ddef5dbd7f07f7b770eee28e6e065c3a602e482e48ef5dbd7f767e5e763ff827fca57fff5beeb9bbef69bffda7bff3cfbbf6f7f7a7e9beedbb7df3cffdf7b6f6f73a74167c0eeeeee0edb77dbfbaffffab07ec3ff04e6a6e6eb6f38776e9bfedb606482a40f998b9af711ffd1bf9838927d197a51306482a40af918bebe457f7432e482e48065c3a60eee286ea527e7e663be82ff807f7d760666e6a4e0ff83bd098a7e983f519291706eaeee03a54167cf5438617d7918335e1bbf99ed76147f6b493419705e3e770c6a28ee6065c1a602e482648b4934197505e7e163b882bbc2197d587e892c1bb74bdd921dba14aa1d1676681bd3aa48b953287d374a1c3671a44167c0ee6c6e0d1217cbde1bbe9820bbc3b90686e6a0ee77145e2a09bbd2a06482a4001262cb048a06c2402583a6022482e4806482a4010624a3812a036842a482e48025c3a602ce28c04247a0a1226b8230406b6a030486a4e2603ac27b022703a4808246ca00ca6ac602a74120802a436a008624e2828b6052220b2863406482a409000000810011000800000010001000106482a4081000080400140002e00004804541040420000c2100450041800009801404140200e400808981080800180001000000102c24080140000544000000101000001100890084100004000000001

end TM.Finite

/- Source module: TmMachine.lean -/
/-!
  Each of the 69 states carries 24 sets of five-bit normalized words.
  The base-32 parent data store two offset indices, followed by an xor mask.
-/

namespace TM.Finite

def shift (c b : Nat) : Nat := 15*(c*2+b)
def off (c i : Nat) : Nat := (rawOffset >>> (c*15+3*i))%8
def pa (c b e : Nat) : Nat := (rawParent >>> (shift c b+5*e))%32
def val (c b : Nat) : Nat := (rawParent >>> (shift c b+10))%32
def edge (s b : Nat) : Nat := (rawNext >>> (7*(2*s+b)))%128
def cap (s : Nat) : Nat := (rawCap >>> (6*s))%64
def state (s : Nat) : Nat := rawStates >>> (768*s)
def has (s c w : Nat) : Bool := (state s).testBit (c*32+w)

theorem start_offsets : ∀ i : Fin 5, off 0 i.val=0 := by decide +kernel

theorem offset_check : ∀ c : Fin 24, ∀ b e : Fin 2,
    pa c.val b.val e.val < 24 ∧ ∀ i : Fin 5,
    off (pa c.val b.val e.val) i.val =
      (off c.val i.val+(i.val+1)*b.val+e.val)/2 ∧
    (val c.val b.val).testBit i.val =
      ((off c.val i.val+(i.val+1)*b.val)%2 == 1) := by decide +kernel

theorem edge_check : ∀ s : Fin 69, ∀ b : Fin 2,
    let r := edge s.val b.val
    r < 69 ∧ min 32 (2*cap s.val+b.val) ≤ cap r ∧
    (32≤cap s.val → b.val=1 → has r 0 0=true) := by decide +kernel

def traceStep (s b c w : Nat) : Prop :=
  let v := w ^^^ val c b
  has (edge s b) c w = true →
    v<32 ∧ (has s (pa c b 0) v=true ∨ has s (pa c b 1) v=true)

instance (s b c w : Nat) : Decidable (traceStep s b c w) := by
  unfold traceStep
  dsimp only
  infer_instance

end TM.Finite

/- Source module: TmTransition.lean -/
namespace TM.Finite

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
theorem transition : ∀ s : Fin 69, ∀ b : Fin 2, ∀ c : Fin 24, ∀ w : Fin 32,
    traceStep s.val b.val c.val w.val := by
  decide +kernel

end TM.Finite

/- Source module: TmSound.lean -/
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

/- Source module: TmSix.lean -/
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

/- Source module: TmSmall.lean -/
namespace TM

def shortValue (d : Nat) : Nat :=
  if d=1 then 2 else if d=11 ∨ d=13 ∨ d=35 then 4
  else if d=19 ∨ d=29 then 5 else 6

/-- Starts for d=1,3,...,63 in ten-bit fields, least significant first. -/
def shortStart (m : Nat) : Nat :=
  (0x630c8090380a0014151800000380605e0900001c230482529807050000001b0300001c2b00001
    >>> (10*m))%1024

theorem short_check : ∀ m : Fin 32,
    let d := 2*m.val+1
    let x := shortStart m.val
    let n := shortValue d
    (∀ i : Fin n, t (x+i.val*d) = t x) ∧
    (n < 6 → n*d<2^9 ∧ rises 9 d n = true) := by decide +kernel

theorem short_cases {d : Nat} (odd : d%2=1) (sm : d<64) :
    (∃ x, Run d x (shortValue d)) ∧
    (shortValue d < 6 → Exact d (shortValue d)) := by
  have h := short_check ⟨d/2,by omega⟩
  dsimp only at h
  rw [show 2*(d/2)+1=d by omega] at h
  have run : ∃ x, Run d x (shortValue d) := ⟨shortStart (d/2), fun i hi => h.1 ⟨i,hi⟩⟩
  exact ⟨run, fun le => ⟨run,all_bound (h.2 le).1 (h.2 le).2⟩⟩

def ShortList (d n : Nat) : Prop :=
  (n=2 ∧ d=1) ∨ (n=4 ∧ (d=11 ∨ d=13 ∨ d=35)) ∨ (n=5 ∧ (d=19 ∨ d=29))

/-- The complete list of odd differences attaining a maximum below 6. -/
theorem small_iff {d n : Nat} (odd : d%2=1) (lt : n<6) :
    Exact d n ↔ ShortList d n := by
  constructor
  · intro exactN
    have upper := (exact_iff.mp exactN).2
    have sm : d<64 := by
      apply Nat.lt_of_not_ge
      intro large
      obtain ⟨x,hx⟩ := Finite.at_least_six large odd
      have := upper x _ hx
      omega
    obtain ⟨⟨x,hx⟩,short⟩ := short_cases odd sm
    have b := upper x _ hx
    have v := exact_unique exactN (short (by omega))
    unfold ShortList
    unfold shortValue at v
    split at v
    · omega
    · split at v
      · omega
      · split at v <;> omega
  · intro list
    unfold ShortList at list
    have sm : d<64 := by omega
    have v : shortValue d=n := by
      unfold shortValue
      split
      · omega
      · split
        · omega
        · split <;> omega
    have e := (short_cases odd sm).2 (by omega)
    rwa [v] at e

theorem run_double {d n : Nat} :
    (∃ x, Run (2*d) x n) ↔ ∃ x, Run d x n := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x/2,?_⟩
    intro i hi
    have e := hx i hi
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · have eq : t x=t (x/2) := by
        exact (congrArg t (show x=2*(x/2) by omega)).trans (t_even _)
      rw [show x+i*(2*d)=2*(x/2+i*d) by rw [Nat.mul_left_comm i 2];omega,
        t_even,eq] at e
      exact e
    · have eq : t x= !(t (x/2)) := by
        exact (congrArg t (show x=2*(x/2)+1 by omega)).trans (t_odd _)
      rw [show x+i*(2*d)=2*(x/2+i*d)+1 by rw [Nat.mul_left_comm i 2];omega,
        t_odd,eq] at e
      simpa using e
  · rintro ⟨x,hx⟩
    refine ⟨2*x,?_⟩
    intro i hi
    rw [Nat.mul_left_comm i 2,←Nat.mul_add,t_even,t_even,hx i hi]

theorem double_iff {d n : Nat} : Exact (2*d) n ↔ Exact d n := by
  constructor
  · intro h
    refine ⟨run_double.mp h.1,?_⟩
    intro x hx
    obtain ⟨y,hy⟩ := run_double.mpr (Exists.intro x hx)
    exact h.2 y hy
  · intro h
    refine ⟨run_double.mpr h.1,?_⟩
    intro x hx
    obtain ⟨y,hy⟩ := run_double.mp (Exists.intro x hx)
    exact h.2 y hy

theorem reduce_odd {d n : Nat} (pos : 0<d) (e : Exact d n) :
    ∃ r, r%2=1 ∧ Exact r n := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rcases Nat.mod_two_eq_zero_or_one d with h|h
    · have hh : Exact (2*(d/2)) n := by rwa [show 2*(d/2)=d by omega]
      exact ih (d/2) (by omega) (by omega) (double_iff.mp hh)
    · exact ⟨d,h,e⟩

end TM

/- Source module: ThueMorse.lean -/
/-!
 Joshi & Rust, arXiv:2501.05830v2, §3.2.1, Question 3.7.

 t is the actual binary digit parity (TmBasic.t_zero, t_even and t_odd).
 d is the difference, n the number of terms, and x any nonnegative start.
 The formulation below defines the maximum through attainment and an
 upper bound over all starts and lengths. No finite sampling assumption.
-/

namespace TM

def OddFiber (n d : Nat) : Prop := d%2=1 ∧ Exact d n

def Greatest (n d : Nat) : Prop :=
  OddFiber n d ∧ ∀ r, OddFiber n r → r≤d

theorem fiber_definition (n d : Nat) :
    OddFiber n d ↔ d%2=1 ∧
      (∃ x : Nat, ∀ i, i<n → t (x+i*d) = t x) ∧
      (∀ x L : Nat, (∀ i, i<L → t (x+i*d) = t x) → L≤n) := by
  unfold OddFiber
  rw [exact_iff]
  rfl

theorem absent_iff (n : Nat) (pos : 0<n) :
    (¬ ∃ d, OddFiber n d) ↔ n=1 ∨ n=3 := by
  constructor
  · intro absent
    have small : n<6 := by
      apply Nat.lt_of_not_ge
      intro ge
      obtain ⟨d,_,od,ex⟩ := every_large ge 0
      exact absent ⟨d,od,ex⟩
    have no : ∀ d, d%2=1 → ¬ShortList d n := fun d od h =>
      absent ⟨d,od,(small_iff od small).mpr h⟩
    have h1 := no 1 (by decide)
    have h2 := no 11 (by decide)
    have h3 := no 19 (by decide)
    unfold ShortList at h1 h2 h3
    omega
  · rintro h ⟨d,od,ex⟩
    have short := (small_iff od (by omega : n<6)).mp ex
    unfold ShortList at short
    omega

theorem infinite_iff (n : Nat) :
    (∀ B : Nat, ∃ d : Nat, B<d ∧ OddFiber n d) ↔ 6≤n := by
  constructor
  · intro h
    obtain ⟨d,big,od,ex⟩ := h 35
    apply Nat.le_of_not_lt
    intro lt
    have list := (small_iff od lt).mp ex
    unfold ShortList at list
    omega
  · exact every_large

theorem greatest_iff (n d : Nat) :
    Greatest n d ↔ (n=2 ∧ d=1) ∨ (n=4 ∧ d=35) ∨ (n=5 ∧ d=29) := by
  constructor
  · rintro ⟨⟨od,ex⟩,mx⟩
    have small : n<6 := by
      apply Nat.lt_of_not_ge
      intro ge
      obtain ⟨r,lt,mem⟩ := (infinite_iff n).mpr ge d
      exact Nat.not_le_of_lt lt (mx r mem)
    have list := (small_iff od small).mp ex
    have top : ∀ r, r%2=1 → ShortList r n → r≤d :=
      fun r odd l => mx r ⟨odd,(small_iff odd small).mpr l⟩
    have h4 := top 35 (by decide)
    have h5 := top 29 (by decide)
    unfold ShortList at list h4 h5
    omega
  · intro h
    have small : n<6 := by omega
    have od : d%2=1 := by omega
    refine ⟨⟨od,(small_iff od small).mpr ?_⟩,?_⟩
    · unfold ShortList; omega
    · rintro r ⟨odd,ex⟩
      have l := (small_iff odd small).mp ex
      unfold ShortList at l
      omega

theorem full_range (n : Nat) (pos : 0<n) :
    (∃ d, 0<d ∧ Exact d n) ↔ n≠1 ∧ n≠3 := by
  constructor
  · rintro ⟨d,hd,ex⟩
    obtain ⟨r,od,er⟩ := reduce_odd hd ex
    have no : ¬(n=1 ∨ n=3) := fun h => (absent_iff n pos).mpr h ⟨r,od,er⟩
    omega
  · intro h
    have yes : ∃ d, OddFiber n d := by
      apply Classical.byContradiction
      intro a
      have := (absent_iff n pos).mp a
      omega
    obtain ⟨d,od,ex⟩ := yes
    exact ⟨d,by omega,ex⟩

/-- The three parts of Question 3.7, including the exact greatest values. -/
theorem JoshiRust (n : Nat) (pos : 0<n) :
    ((¬ ∃ d, OddFiber n d) ↔ n=1 ∨ n=3) ∧
    ((∀ bound, ∃ d, bound<d ∧ OddFiber n d) ↔ 6≤n) ∧
    (∀ d, Greatest n d ↔ (n=2 ∧ d=1) ∨ (n=4 ∧ d=35) ∨ (n=5 ∧ d=29)) :=
  ⟨absent_iff n pos,infinite_iff n,greatest_iff n⟩

#print axioms fiber_definition
#print axioms JoshiRust
#print axioms small_iff
#print axioms full_range

end TM
