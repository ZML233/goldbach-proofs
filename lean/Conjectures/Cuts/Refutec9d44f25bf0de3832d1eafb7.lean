import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartAbel
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartAverage
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartBad
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartCaps
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartChoose
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartClose
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartCompress
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartCong
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartDev
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartDiag
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartDivisor
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartEnergy
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartException
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartExpand
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartGeom
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartGraph
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartHarm
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartIdentity
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartLegal
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartLight
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartMajor
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartMerge
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartMinor
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartNear
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartOff
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartParse
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartParseBox
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartParseUniq
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartPeriod
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartPrimes
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartRepeat
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartScale
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartSlice
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartToCaps
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartWalkSum
import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.PartWbound

theorem Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7 : ¬ (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let mass := fun e : (ℕ × ℕ) × (ℕ × ℕ) => Real.log e.2.1 * Real.log e.2.2
∃ u v : ℕ → ℝ,
 (∑ e ∈ E, mass e * |c e.1.1 * c e.1.2 - u e.2.1 - v e.2.2|) ≤ ε*n) := by
  exact Mx.closeProof Mx.scales
    (Mx.sliceLB Mx.sizeEdges Mx.wBound Mx.xBound Mx.graph Mx.compress Mx.light
      (Mx.walkSum Mx.repeated Mx.divisorLimit Mx.factorTotal
        (Mx.toCaps Mx.identity4) (Mx.capBound Mx.harmonic Mx.exceptional Mx.possibleBound))
      (Mx.corr Mx.many (@Mx.diag) (@Mx.offDiag) (@Mx.expandCore))
      (Mx.deviations Mx.xBound
        (Mx.energy Mx.parse Mx.majorCard Mx.parseBox Mx.parseUniq
          (Mx.minor Mx.fewHits Mx.geom) (Mx.majorArc Mx.periodic Mx.abel))))
    (Mx.merge Mx.scales Mx.disjointSlice Mx.legal Mx.sizeEdges) Mx.chooseUpper
