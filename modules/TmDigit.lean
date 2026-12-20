import TmPair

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
