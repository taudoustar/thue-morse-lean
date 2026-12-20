import TmLocal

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
