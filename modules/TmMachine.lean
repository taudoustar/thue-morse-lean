import TmData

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
