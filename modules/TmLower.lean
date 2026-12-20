import TmFrame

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
