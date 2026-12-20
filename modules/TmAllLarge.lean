import TmCommon
import TmIsolated
import TmScale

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
