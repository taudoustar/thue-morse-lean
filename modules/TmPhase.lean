import TmFill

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
