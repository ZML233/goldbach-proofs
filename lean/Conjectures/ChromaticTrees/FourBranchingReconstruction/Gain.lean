import Conjectures.ChromaticTrees.FourBranchingReconstruction.Mapping
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Step
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Normalize

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

variable {R : Type} [CommRing R] {a b c d e l p t : R} {k : ℕ}
variable {f q h r : Bool → R[X]}

structure Gain (k : ℕ) (f q : Bool → R[X]) (a b c : R) : Prop where
  off : Step k (f false) (q false) 0 b
  onState : Step k (f true) (q true) a c

lemma Gain.attach_pair (p t : R) (g : ℕ)
    (hf : Gain k f q a b c) (hr : Gain k h r d e l) :
    Gain k (attach (C p) (C t) g f h) (attach (C p) (C t) g q r)
      (a*((p+t^g)*d)) (b*((p*(1-t^g))*d))
      (c*((p+t^g)*d)+a*(p*(1-t^g)*e+(p+t^g)*l)) := by
  have aux (i : Bool) : Step k
      (wire (C p) (C t) g h i) (wire (C p) (C t) g r i)
      (ker p t g i true * d)
      (ker p t g i false * e + ker p t g i true * l) := by
    have h0 := (Step.const k (ker p t g i false)).mul hr.off
    have h1 := (Step.const k (ker p t g i true)).mul hr.onState
    have map (i j : Bool) : C (ker p t g i j) = ker (C p) (C t) g i j := by
      cases i <;> cases j <;> simp [ker]
    simpa only [wire,map,mul_zero,zero_mul,zero_add] using h0.add h1
  exact ⟨by simpa only [attach,ker,zero_mul,add_zero] using hf.off.mul (aux false),
    hf.onState.mul (aux true)⟩

lemma Gain.read (s : Gain k f q a b c) :
    (sumEnds f - sumEnds q).coeff k = b+c := (s.off.add s.onState).inc_eq

def gated (p v t : R) (a : ℕ) (L : Multiset ℕ) (keep : Bool) (i : Bool) :=
  if i || keep then center p v t a L i else 0

def present (k w : ℕ) (keep : Bool) (x : R) : R :=
  if keep then 0 else if w=k then x else 0

def hit (p t : R) (L : Multiset ℕ) := cone p 0 t L false

lemma gain_one (p t : R) (a : ℕ) (L : Multiset ℕ) (s : Bool)
    (pos : 3 ≤ L.card+a) (free : s = false → k ≤ L.card+a-2) :
    Gain k (center (C p) X (C t) a L) (gated (C p) X (C t) a L s)
      (p*decay t L) (present k (L.card+a-2) s (hit p t L)) 0 := by
  have norm (i : Bool) : eval 0 (center (C p) X (C t) a L i) = center p 0 t a L i := by
    simpa using center_map (evalRingHom (0:R)) (C p) X (C t) a L i
  constructor
  · cases s
    · have eq : eval 0 (cone (C p) X (C t) L false) = hit p t L := by
        simpa [hit] using cone_map (evalRingHom (0:R)) (C p) X (C t) L false
      exact Step.of_power k (L.card+a-2) (by omega) (free rfl) _ _ eq
    · exact Step.same k _ ((norm _).trans (center_hi p t pos))
  · exact Step.same k _ ((norm _).trans (center_lo p t a L))

end FourHub
