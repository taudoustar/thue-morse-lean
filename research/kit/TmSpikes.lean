import TmFollowup

/-!
For Q = 2^(6j+1), j >= 2, let p = (Q-2)/9.  We prove
  Exact (9*(Q+1)) (p+4)   and   Exact (9*(Q-1)) (p+6).
Every natural start is covered by the upper bounds.
These results concern A(d). The exclusion of *other* differences
in the minimum problem uses a separate analytic argument.
Lean 4.24.0, Std only. Build TmFollowup.olean first.
-/
namespace TM.Spikes
open TM.Starts

set_option maxHeartbeats 1200000

theorem p64 : Pow2 64 := ⟨6,rfl⟩

/-- One of two lifts crosses a binary boundary with the opposite color. -/
theorem cross_diff {u v r : Nat} (hr : 55≤r) (sr : r<64)
    (a : u%256=r) (b : v%256=r+64) :
    diff 9 u ≠ diff 9 v := by
  have h1 : u=r+64*(4*(u/256)) := by omega
  have h2 : v=r+64*(4*(v/256)+1) := by omega
  have h3 : u+9=r-55+64*(4*(u/256)+1) := by omega
  have h4 : v+9=r-55+64*(4*(v/256)+1+1) := by omega
  have m : ∀ x k, x=r+64*k → x+9=r-55+64*(k+1) →
      diff 9 x = ((t r ^^ t (r-55)) ^^ diff 1 k) := by
    intro x k h g
    unfold diff
    rw [g,h,t_block p64 sr,t_block p64 (by omega : r-55<64)]
    cases t r <;> cases t (r-55) <;> cases t k <;> cases t (k+1) <;> rfl
  rw [m _ _ h1 h3,m _ _ h2 h4,diff_one_mod2 (by omega : 4*(u/256)%2=0),
      diff_one_mod4 (by omega : (4*(v/256)+1)%4=1)]
  simp

theorem chooseResidue (u r : Nat) (h : r<256) :
    ∃ i, i<256 ∧ (u+i*9)%256=r := by
  refine ⟨((r+256-u%256)*57)%256,by omega,?_⟩
  omega

theorem align64 {u v : Nat} {c : Bool}
    (h : ∀ i, i<257 → (t (u+i*9) ^^ t (v+i*9))=c) :
    u%64=v%64 := by
  apply Classical.byContradiction
  intro bad
  let r := if (v+64-u%64)%64 < 9 then 63 else 55
  have H : 55≤r ∧ r<64 := by unfold r;split <;> omega
  obtain ⟨i,hi,ei⟩ := chooseResidue u r (by omega)
  obtain ⟨j,hj,ej⟩ := chooseResidue u (r+64) (by omega)
  have cmp : ∀ k, k<256 → diff 9 (u+k*9)=diff 9 (v+k*9) := by
    intro k hk
    have g := (h k (by omega)).trans (h (k+1) (by omega)).symm
    simp only [Nat.add_mul,Nat.one_mul,←Nat.add_assoc] at g
    unfold diff
    revert g
    cases t (u+k*9) <;> cases t (v+k*9) <;> cases t (u+k*9+9) <;>
      cases t (v+k*9+9) <;> decide
  have e : (v+i*9)%64=(v+j*9)%64 := by omega
  have nz : (v+64-u%64)%64≠0 := by
    intro z
    have g : (u%64+((v+64-u%64)%64))%64=v%64 := by
      rw [Nat.add_mod_mod,show u%64+(v+64-u%64)=v+64 by omega,Nat.add_mod_right]
    rw [z,Nat.add_zero] at g
    exact bad (by simpa using g)
  have a : (v+i*9)%64+9<64 := by
    have eq : (v+i*9)%64=(r+(v+64-u%64)%64)%64 := by
      have ir : (u+i*9)%64=r := by omega
      rw [←ir,←Nat.add_mod,show u+i*9+(v+64-u%64)=v+i*9+64*(u/64+1) by omega,
          Nat.add_mul_mod_self_left]
    rw [eq]
    have bg : (v+64-u%64)%64<64 := Nat.mod_lt _ (by decide)
    unfold r
    clear hi hj ei ej e H
    generalize (v+64-u%64)%64 = g at nz bg ⊢
    split <;> omega
  apply cross_diff H.1 H.2 ei ej
  rw [cmp i hi,cmp j hj,diff_mod p64 _ _ a,diff_mod p64 9 (v+j*9) (by omega),e]

def shift (s : Bool) (r : Nat) := if s then r+1 else r-1
def signBit (s : Bool) (r : Nat) := t r ^^ t (shift s r)
def cap (s : Bool) (r : Nat) : Nat :=
  if s then
    if r=2 ∨ r=6 then 3 else if r=3 then 2 else 1
  else
    if r=0 then 0 else if r=3 ∨ r=7 then 3 else if r=4 then 2 else 1

theorem cap_le (s : Bool) (r : Nat) : cap s r ≤ 3 := by
  unfold cap;split <;> split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem cap_mismatch (s : Bool) {r : Nat} (h : r<9)
    (good : s=true ∨ 0<r) :
    signBit s r ≠ signBit s (r+cap s r*9) := by
  have all : ∀ b : Bool, ∀ i : Fin 9, (b=true ∨ 0<i.val) →
      signBit b i.val ≠ signBit b (i.val+cap b i.val*9) := by decide
  exact all s ⟨r,h⟩ good

def extra (s : Bool) : Nat := if s then 4 else 6

theorem end_table (s : Bool) {r : Nat} (h : r<9) :
    cap s (8-r) + (if r<2 then 1 else 0) + cap s ((r+7)%9) ≤ extra s := by
  have all : ∀ b : Bool, ∀ i : Fin 9,
    cap b (8-i.val) + (if i.val<2 then 1 else 0) + cap b ((i.val+7)%9) ≤ extra b :=
    by decide
  exact all s ⟨r,h⟩


structure Params (Q p : Nat) : Prop where
  dy : Pow2 Q
  eq : Q=9*p+2
  big : 514≤p
  div : Q%64=0
  last : t (Q-1)=true

variable {Q p : Nat}

def lowAt (Q : Nat) (s : Bool) (j : Nat) := if s then j else Q-1-j
def pt (Q : Nat) (s : Bool) (a j : Nat) := lowAt Q s j+Q*a
def delta (Q : Nat) (s : Bool) := 9*step Q s
def upAt (s : Bool) (a : Nat) := if s then a+1 else a-1

theorem repr (g : Params Q p) (s : Bool) (x : Nat) :
    ∃ a j, j<Q ∧ x=pt Q s a j := by
  have h := Nat.mod_lt x g.dy.pos
  have e := Nat.mod_add_div x Q
  refine ⟨x/Q,lowAt Q s (x%Q),?_,?_⟩ <;>
    cases s <;> simp [pt,lowAt] <;> omega

theorem color (g : Params Q p) (s : Bool) (a j : Nat) (hj : j<Q) :
    t (pt Q s a j) = ((t a ^^ t j) ^^ (!s)) := by
  cases s
  · simp only [pt,lowAt,Bool.false_eq_true,if_false]
    rw [t_block g.dy (by omega : Q-1-j<Q),complement g.dy j hj,g.last]
    cases t a <;> cases t j <;> rfl
  · simp [pt,lowAt,t_block g.dy hj,Bool.xor_comm]

theorem stay (g : Params Q p) (s : Bool) (a j i : Nat) (hj : j+i*9<Q) :
    pt Q s a j + i*delta Q s = pt Q s (a+i*9) (j+i*9) := by
  have l := Nat.mul_le_mul_left (i*9) (show 1≤Q from g.dy.pos)
  rw [Nat.mul_one] at l
  cases s
  · simp only [pt,lowAt,delta,step,Bool.false_eq_true,if_false]
    rw [←Nat.mul_assoc,Nat.mul_sub,Nat.mul_one,Nat.mul_add,Nat.mul_comm Q (i*9)]
    omega
  · simp only [pt,lowAt,delta,step,if_true]
    rw [←Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_comm Q (i*9)]
    omega

theorem wrap (g : Params Q p) (s : Bool) (a j i r : Nat)
    (hj : j<Q) (hr : r<Q) (e : j+i*9=Q+r) :
    pt Q s a j + i*delta Q s = pt Q s (upAt s (a+i*9)) r := by
  have l := Nat.mul_le_mul_left (i*9) (show 1≤Q from g.dy.pos)
  rw [Nat.mul_one] at l
  cases s
  · simp only [pt,lowAt,delta,step,upAt,Bool.false_eq_true,if_false]
    rw [←Nat.mul_assoc,Nat.mul_sub,Nat.mul_one]
    have h := Nat.mul_le_mul_left Q (by omega : 1≤a+i*9)
    rw [Nat.mul_one,Nat.mul_add,Nat.mul_comm Q (i*9)] at h
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_add,Nat.mul_comm Q (i*9)]
    omega
  · simp only [pt,lowAt,delta,step,upAt,if_true]
    rw [←Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one,
       Nat.mul_add,Nat.mul_comm Q (i*9)]
    omega

theorem block_align (g : Params Q p) (s : Bool) (a j : Nat)
    (hj : j+256*9<Q) (h : Run (delta Q s) (pt Q s a j) 257) :
    a%64=j%64 := by
  apply align64 (c:=t a ^^ t j)
  intro i hi
  have f := h i hi
  rw [stay g s _ _ _ (by omega),color g s _ _ (by omega),color g s _ _ (by omega)] at f
  exact uncancel f

theorem straddle (g : Params Q p) (s : Bool) (a j u r i : Nat)
    (hj : j<Q) (hr : r<9) (e : j+u*9=Q+r) (hi : i≤3) :
    t (pt Q s a j+(u+i)*delta Q s) =
      ((t (upAt s (a+u*9)+i*9) ^^ t (r+i*9)) ^^ (!s)) := by
  have := g.big
  have := g.eq
  rw [wrap g s _ _ _ (r+i*9) hj (by omega) (by omega),color g s _ _ (by omega)]
  have f : upAt s (a+(u+i)*9) = upAt s (a+u*9)+i*9 := by
    unfold upAt; split <;> omega
  rw [f]


theorem edge_color {s : Bool} {r i w a : Nat} (hr : r<9) (hi : i≤3)
    (good : s=true ∨ 0<r) (e : a=shift s r+64*w) :
    ((t (a+i*9) ^^ t (r+i*9)) ^^ (!s)) =
      (signBit s (r+i*9) ^^ (t w ^^ (!s))) := by
  have a1 : a+i*9=shift s (r+i*9)+64*w := by
    cases s <;> simp [shift] at * <;> omega
  have a2 : shift s (r+i*9)<64 := by unfold shift;split <;> omega
  rw [a1,t_block p64 a2]
  unfold signBit
  cases t (shift s (r+i*9)) <;> cases t (r+i*9) <;> cases t w <;> cases s <;> rfl

theorem right_special (g : Params Q p) {a j u n : Nat} (hj : j<Q)
    (e : j+u*9=Q) (al : a%64=j%64)
    (h : Run (delta Q false) (pt Q false a j) n) : n≤u := by
  have mod64 := g.div
  apply Nat.le_of_not_lt
  intro hu
  have aa : a+(u-1)*9=55+64*((a+u*9-1)/64) := by omega
  have bb : upAt false (a+u*9)=63+64*((a+u*9-1)/64) := by
    simp [upAt];omega
  have eq := (h (u-1) (by omega)).trans (h u hu).symm
  have eq2 := straddle g false a j u 0 0 hj (by decide) (by omega) (by decide)
  simp only [Nat.add_zero,Nat.zero_mul] at eq2
  rw [stay g false _ _ _ (by omega),color g false _ _ (by omega),
    show j+(u-1)*9=Q-1-8 by omega,complement g.dy _ (by omega : 8<Q),g.last,eq2,aa,bb,
    t_block p64 (by decide : 55<64), t_block p64 (by decide : 63<64)] at eq
  revert eq
  cases t ((a+u*9-1)/64) <;> decide

theorem right_bound (g : Params Q p) {a j u n r : Nat} (s : Bool)
    (hj : j<Q) (hr : r<9) (e : j+u*9=Q+r) (al : a%64=j%64)
    (h : Run (delta Q s) (pt Q s a j) n) : n≤u+cap s r := by
  by_cases good : s=true ∨ 0<r
  · have mod64 := g.div
    have hw : upAt s (a+u*9)=shift s r + 64*(upAt s (a+u*9)/64) := by
      cases s <;> simp [shift,upAt] at * <;> omega
    apply Nat.le_of_not_lt
    intro bad
    have mono (i : Nat) (hi : i≤cap s r) :
        (signBit s (r+i*9) ^^ (t (upAt s (a+u*9)/64) ^^ (!s)))=t (pt Q s a j) := by
      have le := cap_le s r
      have f := h (u+i) (by omega)
      rw [straddle g _ _ _ _ _ _ hj hr e (by omega),edge_color hr (by omega) good hw] at f
      exact f
    apply cap_mismatch s hr good
    have q := uncancel ((mono 0 (Nat.zero_le _)).trans (mono _ (Nat.le_refl _)).symm)
    simpa using q
  · have b : s=false := by cases s <;> simp_all
    have z : r=0 := by omega
    subst s r
    exact Nat.le_trans (right_special g hj (by omega) al h) (Nat.le_add_right _ _)


theorem past_color (g : Params Q p) {a j u r i w : Nat} (s : Bool)
    (_hj : j<Q) (hr : r<9) (e : j+u*9=Q+r) (hi : i≤3) (hu : i<u)
    (good : s=true ∨ 0<8-r)
    (hw : upAt s (a+u*9)=r+64*(w+1)) :
    t (pt Q s a j+(u-1-i)*delta Q s) =
    (signBit s (8-r+i*9) ^^ (t w ^^ true ^^ (!s))) := by
  have big := g.big
  have mq := g.eq
  have L : shift s (8-r+i*9)<64 := by unfold shift;split <;> omega
  have E : a+(u-1-i)*9=64-1-shift s (8-r+i*9)+64*w := by
    cases s <;> simp [upAt,shift] at * <;> omega
  rw [stay g s _ _ _ (by omega),color g s _ _ (by omega),E,
      show j+(u-1-i)*9=Q-1-(8-r+i*9) by omega,
      complement g.dy _ (by omega : 8-r+i*9<Q),g.last,
      t_block p64 (by omega : 64-1-shift s (8-r+i*9)<64),
      complement p64 _ L,show t (64-1)=false by decide]
  unfold signBit
  cases t (8-r+i*9) <;> cases t (shift s (8-r+i*9)) <;> cases t w <;> cases s <;> rfl

theorem left_special (g : Params Q p) {a j u n : Nat} (hj : j<Q)
    (e : j+u*9=Q+8) (al : upAt false (a+u*9)%64=8) (hu : u<n)
    (h : Run (delta Q false) (pt Q false a j) n) : False := by
  let w := upAt false (a+u*9)/64
  have w1 : upAt false (a+u*9)=8+64*w := by unfold w;omega
  have w2 : a+(u-1)*9=0+64*w := by simp [upAt] at w1;omega
  have eq := (h (u-1) (by omega)).trans (h u hu).symm
  have after := straddle g false a j u 8 0 hj (by decide) e (by decide)
  simp only [Nat.add_zero,Nat.zero_mul] at after
  rw [stay g false _ _ _ (by omega),color g false _ _ (by omega),
      show j+(u-1)*9=Q-1 by omega,g.last,after,w1,w2,
      t_block p64 (by decide : 0<64),t_block p64 (by decide : 8<64)] at eq
  revert eq
  cases t w <;> decide

theorem left_bound (g : Params Q p) {a j u r n : Nat} (s : Bool)
    (hj : j<Q) (hr : r<9) (e : j+u*9=Q+r) (al : upAt s (a+u*9)%64=r%64)
    (hu : u<n) (h : Run (delta Q s) (pt Q s a j) n) : u≤cap s (8-r) := by
  by_cases good : s=true ∨ 0<8-r
  · let w := upAt s (a+u*9)/64-1
    have hw : upAt s (a+u*9)=r+64*(w+1) := by
      unfold w
      cases s <;> simp [upAt] at * <;> omega
    apply Nat.le_of_not_lt
    intro bad
    have mono (i : Nat) (hi : i≤cap s (8-r)) :
        (signBit s (8-r+i*9) ^^ (t w ^^ true ^^ (!s)))=t (pt Q s a j) := by
      have le := cap_le s (8-r)
      have f := h (u-1-i) (by omega)
      rw [past_color g s hj hr e (by omega) (by omega) good hw] at f
      exact f
    apply cap_mismatch s (r:=8-r) (by omega) good
    have q := uncancel ((mono 0 (Nat.zero_le _)).trans (mono _ (Nat.le_refl _)).symm)
    simpa using q
  · have b : s=false := by cases s <;> simp_all
    have z : r=8 := by omega
    subst s r
    exact (left_special g hj e al hu h).elim


/-- Exclude all starts for one term beyond the claimed length. -/
theorem upper (g : Params Q p) (s : Bool) (x : Nat) :
    ¬Run (delta Q s) x (p+extra s+1) := by
  intro h
  obtain ⟨a,j,hj,rfl⟩ := repr g s x
  have big := g.big
  have qu := g.eq
  have ext : 4≤extra s := by cases s <;> decide
  let u := (Q+8-j)/9
  let r := j+u*9-Q
  have eq : j+u*9=Q+r := by unfold r u;omega
  have hr : r<9 := by unfold r u;omega
  by_cases hu : 257≤u
  · have al := block_align g s a j (by omega) (run_mono h (by omega))
    have e := right_bound g s hj hr eq al h
    have c := cap_le s r
    omega
  have nxt := shift_run h u (p+extra s+1-u) (by omega)
  rw [wrap g s _ _ _ r hj (by omega) eq] at nxt
  have al := block_align g s (upAt s (a+u*9)) r (by omega)
    (run_mono nxt (by omega))
  have l := left_bound g s hj hr eq al (by omega) h
  let len := p+(if r<2 then 1 else 0)
  have e : r+len*9=Q+(r+7)%9 := by unfold len; split <;> omega
  have t0 := right_bound g s (by omega) (show (r+7)%9<9 by omega) e al nxt
  have z := end_table s hr
  unfold len at t0
  omega

/-- The middle block has p samples at oriented positions 5+9i. -/
def mid (Q : Nat) (s : Bool) := pt Q s (3*Q+5) 5

theorem middle (g : Params Q p) (s : Bool) (i : Nat) (hi : i<p) :
    t (mid Q s+i*delta Q s)=(!s) := by
  have := g.eq
  unfold mid
  rw [stay g s _ _ _ (by omega),color g s _ _ (by omega),
      show 3*Q+5+i*9=5+i*9+Q*3 by omega,t_block g.dy (by omega : 5+i*9<Q),
      show t 3=false by decide]
  simp

theorem edge_good (s : Bool) (i : Nat) (hi : i<cap s 3) :
    signBit s (3+i*9)=true := by
  have small := cap_le s 3
  have e : ∀ b : Bool, ∀ k : Fin 3, k.val<cap b 3 → signBit b (3+k.val*9)=true :=
    by decide
  exact e s ⟨i,by omega⟩ hi

theorem tail (g : Params Q p) (s : Bool) (i : Nat) (hi : i<cap s 3) :
    t (mid Q s+(p+i)*delta Q s)=(!s) := by
  have := g.big
  have := g.eq
  have le := cap_le s 3
  have ee : upAt s (3*Q+5+p*9)+i*9=shift s (3+i*9)+Q*4 := by
    cases s <;> simp [upAt,shift] <;> omega
  have l : shift s (3+i*9)<Q := by unfold shift;split <;> omega
  unfold mid
  rw [straddle g _ _ _ p 3 i (by omega) (by decide) (by omega) (by omega),ee,
      t_block g.dy l,show t 4=true by decide]
  have e := edge_good s i hi
  unfold signBit at e
  revert e
  cases t (3+i*9) <;> cases t (shift s (3+i*9)) <;> cases s <;> decide


theorem left_witness (g : Params Q p) (s : Bool) (i : Nat) (hi : i<cap s 3) :
    pt Q s (Q-1-shift s (3+i*9)+Q*2) (Q-1-(3+i*9))+(i+1)*delta Q s =
      mid Q s := by
  have b := g.big
  have t0 := g.eq
  have le := cap_le s 3
  have e : upAt s (Q-1-shift s (3+i*9)+Q*2+(i+1)*9)=3*Q+5 := by
    cases s <;> simp [upAt,shift] <;> omega
  rw [wrap g s _ _ _ 5 (by omega) (by omega) (by omega),e]
  rfl

theorem head (g : Params Q p) (s : Bool) (i : Nat) (hi : i<cap s 3) :
    t (mid Q s-(i+1)*delta Q s)=(!s) := by
  have b := g.big
  have t0 := g.eq
  have le := cap_le s 3
  have L : shift s (3+i*9)<Q := by unfold shift;split <;> omega
  rw [←left_witness g s i hi,Nat.add_sub_cancel,color g s _ _ (by omega),
      t_block g.dy (by omega : Q-1-shift s (3+i*9)<Q),
      complement g.dy _ L, complement g.dy _ (by omega : 3+i*9<Q),
      g.last, show t 2=true by decide]
  have e := edge_good s i hi
  unfold signBit at e
  revert e
  cases t (3+i*9) <;> cases t (shift s (3+i*9)) <;> cases s <;> decide

def start (Q : Nat) (s : Bool) := mid Q s - cap s 3*delta Q s

theorem start_mid (g : Params Q p) (s : Bool) :
    start Q s + cap s 3*delta Q s=mid Q s := by
  have pos : 0<cap s 3 := by cases s <;> decide
  have h := left_witness g s (cap s 3-1) (by omega)
  rw [Nat.sub_add_cancel pos] at h
  unfold start
  omega

theorem construction (g : Params Q p) (s : Bool) (i : Nat) (hi : i<p+extra s) :
    t (start Q s+i*delta Q s)=(!s) := by
  have eq := start_mid g s
  by_cases h : i<cap s 3
  · let j := cap s 3-1-i
    have e : start Q s + i*delta Q s + (j+1)*delta Q s = mid Q s := by
      rw [Nat.add_assoc,←Nat.add_mul,show i+(j+1)=cap s 3 by unfold j;omega,eq]
    have f := head g s j (by unfold j;omega)
    rw [←e,Nat.add_sub_cancel] at f
    exact f
  let k := i-cap s 3
  have ee : start Q s+i*delta Q s=mid Q s+k*delta Q s := by
    rw [show i=cap s 3+k by unfold k;omega,Nat.add_mul,←Nat.add_assoc,eq]
  rw [ee]
  by_cases hk : k<p
  · exact middle g s k hk
  have hc : 2*cap s 3=extra s := by cases s <;> decide
  have ht := tail g s (k-p) (by unfold k at *;omega)
  rw [Nat.add_sub_of_le (by omega : p≤k)] at ht
  exact ht

theorem exact9 (g : Params Q p) (s : Bool) : Exact (delta Q s) (p+extra s) := by
  refine ⟨⟨start Q s,?_⟩,upper g s⟩
  intro i hi
  have f := construction g s 0 (by omega)
  rw [Nat.zero_mul,Nat.add_zero] at f
  exact (construction g s i hi).trans f.symm


theorem mod9 (j : Nat) : 2^(6*j+1)%9=2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 6*(j+1)+1=6*j+1+6 by omega,Nat.pow_add,show (2:Nat)^6=64 by decide]
    omega

theorem params (j : Nat) (hj : 2≤j) : Params (2^(6*j+1)) (2^(6*j+1)/9) := by
  have e := mod9 j
  have b : 8192≤2^(6*j+1) :=
    Nat.pow_le_pow_right (by decide : 0< (2:Nat)) (show 13≤6*j+1 by omega)
  refine ⟨⟨6*j+1,rfl⟩,by omega,by omega,?_,?_⟩
  · rw [show 6*j+1=6+(6*j-5) by omega,Nat.pow_add,show (2:Nat)^6=64 by decide]
    omega
  · rw [endcolor,show (6*j+1)%2=1 by omega]
    rfl

/-- Exact lengths at both sides of the spike construction. -/
theorem spike_sides (j : Nat) (hj : 2≤j) :
    let Q := 2^(6*j+1)
    Exact (9*(Q+1)) (Q/9+4) ∧ Exact (9*(Q-1)) (Q/9+6) :=
  ⟨exact9 (params j hj) true,exact9 (params j hj) false⟩

theorem at_915 : Exact 73737 914 ∧ Exact 73719 916 := spike_sides 2 (by decide)

#print axioms spike_sides
#print axioms at_915

end TM.Spikes
