import Conjectures.Erdos.P114.M0958
namespace EHP.Certificates.QuinticDisk
open QuinticHalf (Witness bandCheck poly)
open QuinticPaired (quarter)
structure Box where
  yl : ℕ
  yu : ℕ
  s : IntSpan
  k : IntSpan
def root : Box := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩
def arc (l u : ℕ) : IntSpan :=
  ⟨max 0 (quarter l-2), min 65536 (quarter u+2)⟩
def radial (i : ℕ) : IntSpan := arc (8*i) (8*(i+1))
def outside (b : Box) : Bool :=
  decide (169*65536^2 < 81*(b.s.square.lo+b.k.square.lo))
def checkWitness (R : IntSpan) (q : ℕ) (b : Box) (v : Witness) : Bool :=
  let y := arc b.yl b.yu
  let x := arc (256-b.yu) (256-b.yl)
  decide (b.yl≤b.yu ∧ b.yu≤128 ∧ q≤v.units) &&
    bandCheck (poly y x b.s b.k R) 0 v.firstPos &&
    bandCheck (poly y x b.s b.k R.neg) 0 v.firstNeg &&
    bandCheck (poly x y b.s b.k.neg R) 0 v.secondPos &&
    bandCheck (poly x y b.s b.k.neg R.neg) 0 v.secondNeg
inductive Axis where
  | angle | imagPart | realPart
def half (a : IntSpan) (right : Bool) : IntSpan :=
  let m := (a.lo+a.hi)/2
  if right then ⟨m,a.hi⟩ else ⟨a.lo,m⟩
def child (b : Box) : Axis → Bool → Box
  | .angle, right =>
    let m := (b.yl+b.yu)/2
    if right then {b with yl := m} else {b with yu := m}
  | .imagPart, right => {b with s := half b.s right}
  | .realPart, right => {b with k := half b.k right}
inductive Tree where
  | leaf (bands : Witness)
  | outside
  | angle (l r : Tree)
  | imagPart (l r : Tree)
  | realPart (l r : Tree)
def unpackBands : ℕ → ℕ → List QuinticPaired.Band
  | 0, _ => []
  | k+1, u =>
    if u=0 then [] else ⟨u % 2048, (u/2048) % 2048⟩ :: unpackBands k (u/4194304)
def Tree.packed (fp fn sp sn : ℕ) : Tree :=
  .leaf ⟨unpackBands 12 fp,unpackBands 12 fn,unpackBands 12 sp,unpackBands 12 sn⟩
def Tree.check (R : IntSpan) (q : ℕ) (b : Box) : Tree → Bool
  | .outside => QuinticDisk.outside b
  | .leaf v => checkWitness R q b v
  | .angle l r => l.check R q (child b .angle false) && r.check R q (child b .angle true)
  | .imagPart l r => l.check R q (child b .imagPart false) && r.check R q (child b .imagPart true)
  | .realPart l r => l.check R q (child b .realPart false) && r.check R q (child b .realPart true)
def Covered (i q : ℕ) (b : Box) : Prop :=
  ∃ t : Tree, t.check (radial i) q b = true
theorem covered_split {i q : ℕ} {b : Box} (a : Axis)
    (hl : Covered i q (child b a false)) (hr : Covered i q (child b a true)) : Covered i q b := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  cases a with
  | angle => exact ⟨.angle l r, Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩
  | imagPart => exact ⟨.imagPart l r, Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩
  | realPart => exact ⟨.realPart l r, Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩
end EHP.Certificates.QuinticDisk
