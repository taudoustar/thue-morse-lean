import TmClose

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
