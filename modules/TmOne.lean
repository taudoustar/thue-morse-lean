import TmLower
import TmHigh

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
