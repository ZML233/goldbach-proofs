import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.QPhase
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.QMoment
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchOrbit

/- Adapted for prime-power fields from PrimeGap186Kloosterman2Correlation
   (BirchEuler), based on gfhdhytghd's
   FriedlanderIwaniec1985Tau3Ap58over115 at f4c721348ad9eaa771f94ca31ca511989fca50c4.
   The underlying Dwork theory is from yanshaokai's verified Kl3 formalization
   at 63445203fd0c05cb0e0198d20674c852ec5d0b94. Portions derive from
   Google DeepMind formal-papers, Apache-2.0.
   https://github.com/google-deepmind/formal-papers/tree/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/
open Dwork Dwork.Birch
noncomputable section
namespace Kl3Mill.Moments

open scoped Classical
open Function

section Map
variable {K L : Type*} [Field K] [Field L] {k : ℕ}

private def mapRaw (i : K →+* L) : Raw K → Raw L :=
  Prod.map (uMap i) (Prod.map (uMap i) (Prod.map (uMap i) (Prod.map (uMap i) (uMap i))))

private def mapAtom (i : K →+* L) : Atom K → Atom L :=
  Sum.map (mapRaw i) (Sum.map id (Sum.map i (Prod.map i i)))

private def mapPt (i : K →+* L) : Pt K k → Pt L k :=
  Prod.map (uMap i) (fun f j => mapAtom i (f j))

private theorem FixedRange.pt {i : K →+* L} {σ : L →+* L}
    (hi : FixedRange i σ) : FixedRange (mapPt (k := k) i) (mapPt σ) := by
  have hu := hi.units
  have hraw : FixedRange (mapRaw i) (mapRaw σ) :=
    hu.prod (hu.prod (hu.prod (hu.prod hu)))
  have hid : FixedRange (@id Unit) id := ⟨injective_id, fun x => ⟨fun _ => ⟨x,rfl⟩, fun _ => rfl⟩⟩
  have hatom : FixedRange (mapAtom i) (mapAtom σ) :=
    hraw.sum (hid.sum (hi.sum (hi.prod hi)))
  exact hu.prod (hatom.pi _)

private theorem phaseQ_map (r s : ℕ) (i : K →+* L) (a b : Kˣ) (x : Pt K k) :
    phaseQ r s (uMap i a) (uMap i b) (mapPt i x) = i (phaseQ r s a b x) := by
  unfold phaseQ
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change phase (uMap i a * uMap i x.1 ^ r) (uMap i b * uMap i x.1 ^ s) (mapAtom i (x.2 j)) = _
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
  cases x.2 j with
  | inl y =>
    obtain ⟨r,s,t,u,v⟩ := y
    simp only [mapAtom, Sum.map_inl, phase, mapRaw, Prod.map_apply, rawPhase,
      ← map_inv, ← map_mul, map_add]
    rfl
  | inr y => simp only [mapAtom, Sum.map_inr, phase, map_zero]

private theorem mapPt_id (x : Pt K k) : mapPt (RingHom.id K) x = x := by
  apply Prod.ext
  · exact Units.ext rfl
  · funext i
    change mapAtom (RingHom.id K) (x.2 i) = x.2 i
    rcases x.2 i with y | y | y | y <;> rfl

private theorem mapPt_comp {M : Type*} [Field M] (j : L →+* M) (i : K →+* L)
    (x : Pt K k) : mapPt (j.comp i) x = mapPt j (mapPt i x) := by
  apply Prod.ext
  · exact Units.ext rfl
  · funext t
    change mapAtom (j.comp i) (x.2 t) = mapAtom j (mapAtom i (x.2 t))
    rcases x.2 t with y | y | y | y <;> rfl

end Map

section Frobenius
variable {p d k m : ℕ} [Fact p.Prime]

private def act (p d k : ℕ) [Fact p.Prime] : Pt (Bar p) k → Pt (Bar p) k :=
  mapPt (iterateFrobenius (Bar p) p d)

private def incl (p d k m : ℕ) [Fact p.Prime] : Pt (FqSubfield p d m) k → Pt (Bar p) k :=
  mapPt (FqSubfield p d m).subtype

private theorem act_iter (p d k m : ℕ) [Fact p.Prime] :
    (act p d k)^[m] = mapPt (iterateFrobenius (Bar p) p (d * m)) := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, iterateFrobenius_zero]
    exact funext fun x => (mapPt_id x).symm
  | succ m ih =>
    ext1 x
    rw [iterate_succ_apply, ih, Nat.mul_succ, iterateFrobenius_add, mapPt_comp]
    rfl

private theorem incl_fixed (hd : 1 ≤ d) (hm : 1 ≤ m) :
    FixedRange (incl p d k m) ((act p d k)^[m]) := by
  rw [act_iter]
  apply FixedRange.pt
  exact fixedField_range p hd hm

private theorem frob_phase (hd : 1 ≤ d) (r s : ℕ) (a b : (FqSubfield p d 1)ˣ)
    (x : Pt (Bar p) k) :
    phaseQ r s (baseUnit a) (baseUnit b) (act p d k x) =
      phaseQ r s (baseUnit a) (baseUnit b) x ^ (p ^ d) := by
  have h := phaseQ_map r s (iterateFrobenius (Bar p) p d) (baseUnit a) (baseUnit b) x
  rw [base_fixed hd, base_fixed hd] at h
  exact h

/-- The weight assigned to one q-step is a full block of d p-steps. -/
private def orbitPhase (r s : ℕ) (a b : (FqSubfield p d 1)ˣ) (x : Pt (Bar p) k) : Bar p :=
  ∑ i ∈ Finset.range d, phaseQ r s (baseUnit a) (baseUnit b) x ^ (p ^ i)

private theorem trace_eq (hd : 1 ≤ d) (hm : 1 ≤ m) (r s : ℕ) (a b : (FqSubfield p d 1)ˣ)
    (x : Pt (FqSubfield p d m) k) :
    (∑ j ∈ Finset.range m, orbitPhase r s a b ((act p d k)^[j] (incl p d k m x))) =
    algebraMap (ZMod p) (Bar p)
      (fqTrace p d m (phaseQ r s (extendU p d m a) (extendU p d m b) x)) := by
  have h := phaseQ_map r s (FqSubfield p d m).subtype (extendU p d m a) (extendU p d m b) x
  have hu (c : (FqSubfield p d 1)ˣ) :
      uMap (FqSubfield p d m).subtype (extendU p d m c) = baseUnit c := by
    apply Units.ext
    rfl
  rw [hu, hu] at h
  exact phase_trace hd hm (act p d k) _ (frob_phase hd r s a b) (incl p d k m x) _ h

private theorem weight_eq (hd : 1 ≤ d) (hm : 1 ≤ m) (r s : ℕ) (a b : (FqSubfield p d 1)ˣ)
    (x : Pt (FqSubfield p d m) k) :
    Orbit.weight p (act p d k) (orbitPhase r s a b) m (incl p d k m x) =
      traceValue (fqTrace p d m (phaseQ r s (extendU p d m a) (extendU p d m b) x)) := by
  have hfix := ((incl_fixed (p := p) (k := k) hd hm).fix (incl p d k m x)).mpr ⟨x, rfl⟩
  simp only [Orbit.weight, ite_eq_left hfix, trace_eq hd hm, Orbit.contribution,
    traceValue, map_eq_zero]

end Frobenius

theorem euler_approx (p d u v : ℕ) [Fact p.Prime] (hd : 1 ≤ d)
    (a b : (FqSubfield p d 1)ˣ)
    (k N : ℕ) :
    ∃ G : PowerSeries ℤ, PowerSeries.constantCoeff G = 1 ∧
      ∀ m ∈ Finset.Icc 1 N,
        PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative G) =
          PowerSeries.coeff m (PowerSeries.mk
            (fun j => if j = 0 then 0 else momentQ p d u v a b k j) * G) := by
  let A := (Finset.Icc 1 N).biUnion (fun r => Finset.univ.image (incl p d k r))
  have hA (x : Pt (Bar p) k) :
      x ∈ A ↔ ∃ r ∈ Finset.Icc 1 N, (act p d k)^[r] x = x := by
    simp only [A, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun r =>
      and_congr_right fun h => ((incl_fixed hd (Finset.mem_Icc.mp h).1).fix x).symm
  have hp : ∀ x ∈ A, x ∈ periodicPts (act p d k) := by
    intro x hx
    obtain ⟨r, hr, h⟩ := (hA x).mp hx
    exact mk_mem_periodicPts (Finset.mem_Icc.mp hr).1 h
  have hi : ∀ x ∈ A, ∀ n, (act p d k)^[n] x ∈ A := by
    intro x hx n
    obtain ⟨r, hr, h⟩ := (hA x).mp hx
    exact (hA _).mpr ⟨r, hr, (IsPeriodicPt.apply_iterate h n).eq⟩
  let g : Pt (Bar p) k → Bar p := orbitPhase u v a b
  have hweight (r : ℕ) (hr : r ∈ Finset.Icc 1 N) :
      (∑ x ∈ A, Orbit.weight p (act p d k) g r x) = momentQ p d u v a b k r := by
    have hpos := (Finset.mem_Icc.mp hr).1
    have hfix := incl_fixed (p := p) (k := k) hd hpos
    have heq : (A.filter fun x => (act p d k)^[r] x = x) =
        Finset.univ.image (incl p d k r) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, ← hfix.fix]
      exact ⟨And.right, fun h => ⟨(hA x).mpr ⟨r,hr,h⟩,h⟩⟩
    rw [← Finset.sum_subset (Finset.filter_subset (fun x => (act p d k)^[r] x = x) A) ?_,
      heq, Finset.sum_image hfix.inj.injOn, momentQ, ite_eq_right (by omega : r ≠ 0)]
    · exact Finset.sum_congr rfl fun x _ => weight_eq hd hpos u v a b x
    · intro x hx h
      have hn : (act p d k)^[r] x ≠ x := fun he => h (Finset.mem_filter.mpr ⟨hx,he⟩)
      exact ite_eq_right hn
  obtain ⟨G,hG,hder⟩ := Orbit.euler p (act p d k) g A hp hi
  refine ⟨G,hG,fun m hm => ?_⟩
  rw [hder, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hzero : q.1 = 0
  · simp [hzero]
  have hle := (Finset.mem_Icc.mp hm).2
  have hdiag := Finset.mem_antidiagonal.mp hq
  rw [hweight q.1 (Finset.mem_Icc.mpr (by omega))]

end Kl3Mill.Moments
end
