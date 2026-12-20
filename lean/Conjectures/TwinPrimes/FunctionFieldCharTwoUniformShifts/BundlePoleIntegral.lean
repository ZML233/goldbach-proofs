import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePolarMDS
import Conjectures.Goldbach.TgfqtShort.TraceSeries
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleOrbitChar
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSliceIntPolynomial
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGaleCritical
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleShortDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundlePoleFred
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFrobeniusADefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSpecDDefs
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDaggerOps
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGrDDefs

/- PoleIntegral -/
section
namespace ChowlaAndTwinPrimeOverFqT.Pole
open TgfqtShortProof TgfqtShortProof.Toric Finset Dwork
open scoped Classical Polynomial

noncomputable section


private lemma field_points {m : ℕ} (hm : 1 ≤ m) {x : Bar 2} :
    x ∈ FqSubfield 2 m 1 ↔ x ^ (2 ^ m) = x := by
  simpa using (mem_fqSubfield_of_pos (p := 2) hm (le_refl 1) (x := x))

variable {D K d : ℕ}

private def countPairs (P : (Fin D → Bar 2) → Bar 2 → Prop) (m : ℕ) : ℤ :=
  ∑ x : Fin D → Ext 2 m 1,
    ((univ.filter fun y : Ext 2 m 1 => P (fun i => (x i).val) y.val).card : ℤ)

/-- A Frobenius-stable set in affine space has integral orbit counts. The set
need not be closed, so the excluded poles may be kept in the predicate. -/
private theorem pairs_orbits (hd : 1 ≤ d) (P : (Fin D → Bar 2) → Bar 2 → Prop)
    (hp : ∀ x y, P x y → P (fun i => x i ^ (2^d)) (y ^ (2^d))) :
    integerOrbits (fun s => countPairs P (d*s)) := by
  let X := {z : (Fin D → Bar 2) × Bar 2 // P z.1 z.2}
  let F : X → X := fun z =>
    ⟨((fun i => z.val.1 i ^ (2^d)), z.val.2 ^ (2^d)), hp _ _ z.property⟩
  let W (s : ℕ) : Finset ((Fin D → Ext 2 (d*s) 1) × Ext 2 (d*s) 1) :=
    (univ ×ˢ univ).filter fun z => P (fun i => (z.1 i).val) z.2.val
  let point (s : ℕ) : ↥(W s) → X := fun z =>
    ⟨((fun i => (z.val.1 i).val), z.val.2.val), (mem_filter.mp z.property).2⟩
  let V (s : ℕ) : Finset X := (W s).attach.image (point s)
  have hi (s) : Function.Injective (point s) := by
    intro x y he
    apply Subtype.ext
    refine Prod.ext (funext fun i => Subtype.ext ?_) (Subtype.ext ?_)
    · exact congrArg (fun z : X => z.val.1 i) he
    · exact congrArg (fun z : X => z.val.2) he
  have hi₁ (s : ℕ) (x : X) (i : Fin D) :
      (F^[s] x).val.1 i = (x.val.1 i) ^ (2^(d*s)) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      change ((F^[s] x).val.1 i) ^ (2^d) = _
      rw [ih, ← pow_mul, Nat.mul_succ, pow_add]
  have hi₂ (s : ℕ) (x : X) : (F^[s] x).val.2 = x.val.2 ^ (2^(d*s)) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      change ((F^[s] x).val.2) ^ (2^d) = _
      rw [ih, ← pow_mul, Nat.mul_succ, pow_add]
  apply orbits_of_fixed F V
  · intro s hs x
    have hm : 1 ≤ d*s := Nat.mul_pos hd hs
    change x ∈ (W s).attach.image (point s) ↔ F^[s] x = x
    constructor
    · intro hx
      obtain ⟨z, _, rfl⟩ := mem_image.mp hx
      apply Subtype.ext
      refine Prod.ext (funext fun i => ?_) ?_
      · rw [hi₁]
        exact (field_points hm).mp (z.val.1 i).property
      · rw [hi₂]
        exact (field_points hm).mp z.val.2.property
    · intro he
      let x₁ : Fin D → Ext 2 (d*s) 1 := fun i =>
        ⟨x.val.1 i, (field_points hm).mpr ((hi₁ s x i).symm.trans
          (congrArg (fun z : X => z.val.1 i) he))⟩
      let x₂ : Ext 2 (d*s) 1 :=
        ⟨x.val.2, (field_points hm).mpr ((hi₂ s x).symm.trans
          (congrArg (fun z : X => z.val.2) he))⟩
      have hx : (x₁,x₂) ∈ W s :=
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, x.property⟩
      exact mem_image.mpr ⟨⟨(x₁,x₂),hx⟩, mem_attach _ _, rfl⟩
  · intro s _
    change countPairs P (d*s) = (((W s).attach.image (point s)).card : ℤ)
    rw [card_image_of_injective _ (hi s), card_attach]
    simp only [countPairs, W, card_filter, Finset.sum_product, Nat.cast_sum]

open Polynomial in
private lemma root_pair (z : Bar 2) :
    ∃ y : Bar 2, ∀ t : Bar 2, t^2+t = z ↔ t = y ∨ t = y+1 := by
  let p : (Bar 2)[X] := X^2 + X - C z
  have hn : p.natDegree = 2 := by
    unfold p
    rw [natDegree_sub_C, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    simp
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p (by
    intro he
    have hi : p.natDegree = 0 := natDegree_eq_of_degree_eq_some he
    omega)
  have hroot : y^2 + y = z := by
    simpa [p, IsRoot, sub_eq_zero] using hy
  refine ⟨y, fun t => ?_⟩
  have hs : (t+y)^2 = t^2+y^2 := add_pow_two_pow 1 t y
  have he : t^2+t + (y^2+y) = (t+y)*(t+(y+1)) := by
    rw [← add_assoc t y, mul_add, ← pow_two, hs, mul_one]
    ring
  rw [← hroot, ← CharTwo.add_eq_zero, he, mul_eq_zero,
    CharTwo.add_eq_zero, CharTwo.add_eq_zero]

private lemma count_solutions {m : ℕ} (hm : 1 ≤ m) (z : Bar 2) :
    psi2 m z =
      ((univ.filter (fun y : Ext 2 m 1 => y.val ^ 2 + y.val = z)).card : ℤ) - 1 := by
  obtain ⟨u, hu⟩ := root_pair z
  have hm' (y : Bar 2) (hy : y^2+y = z) :
      y ∈ FqSubfield 2 m 1 ↔ trace2 m z = 0 := by
    rw [field_points hm, ← hy, trace2_telescope, CharTwo.add_eq_zero]
  by_cases h : trace2 m z = 0
  · let a : Ext 2 m 1 := ⟨u, (hm' u ((hu u).mpr (Or.inl rfl))).mpr h⟩
    let b : Ext 2 m 1 := ⟨u+1, (hm' (u+1) ((hu _).mpr (Or.inr rfl))).mpr h⟩
    have hab : a ≠ b := by
      intro he
      have h0 : u = u+1 := congrArg Subtype.val he
      exact one_ne_zero (add_left_cancel (h0.symm.trans (add_zero u).symm))
    have hc : (univ.filter (fun y : Ext 2 m 1 => y.val^2+y.val = z)) = {a, b} := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hu]
      change y.val = a.val ∨ y.val = b.val ↔ y = a ∨ y = b
      exact or_congr Subtype.val_inj Subtype.val_inj
    rw [psi2, ite_eq_left h, hc, card_pair hab]
    norm_num
  · have hc : (univ.filter (fun y : Ext 2 m 1 => y.val^2+y.val = z)) = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      exact h ((hm' y.val (mem_filter.mp hy).2).mp y.property)
    simp [psi2,h,hc]

private lemma permutes_poles {A : Data D K} (hs : Stable A d) (x : Fin D → Bar 2)
    (hx : ∀ j, factor A x j ≠ 0) :
    (∀ j, factor A (fun i => x i ^ (2^d)) j ≠ 0) ∧
      value A (fun i => x i ^ (2^d)) = (value A x) ^ (2^d) := by
  obtain ⟨σ, hσ⟩ := hs
  let φ := iterateFrobenius (Bar 2) 2 d
  have ht (t : Bar 2) : t ^ (2^d) = φ t := by simp [φ, iterateFrobenius_def]
  have hf (j : Fin K) :
      factor A (fun i => x i ^ (2^d)) (σ j) = φ (factor A x j) := by
    unfold factor
    rw [(hσ j).1, (hσ j).2.1, map_add, map_sum]
    simp only [map_mul, map_pow]
    simp only [← ht]
  constructor
  · intro j
    obtain ⟨k,rfl⟩ := σ.surjective j
    rw [hf]
    exact (map_ne_zero φ).mpr (hx k)
  · rw [ht (value A x)]
    unfold value
    rw [map_sum, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hσ j).2.2, hf, map_div₀, ht (A.γ j)]

/-- A trace sign counts points of the Artin-Schreier cover minus points of
its base. Both sets are Frobenius-stable by the given permutation of poles. -/
theorem moment_orbits {A : Data D K} (hd : 1 ≤ d) (hs : Stable A d) :
    ∃ P Q : ℕ → ℤ, integerOrbits P ∧ integerOrbits Q ∧
      ∀ s : ℕ, 1 ≤ s → moment A (d*s) = P s - Q s := by
  let good := fun x : Fin D → Bar 2 => ∀ j, factor A x j ≠ 0
  let cover := fun (x : Fin D → Bar 2) (y : Bar 2) => good x ∧ y^2+y = value A x
  let base := fun (x : Fin D → Bar 2) (y : Bar 2) => good x ∧ y = 0
  have hc := pairs_orbits hd cover (by
    intro x y hy
    obtain ⟨hg,hv⟩ := permutes_poles hs x hy.1
    refine ⟨hg, ?_⟩
    rw [hv, ← hy.2, add_pow_two_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (2^d)])
  have hb := pairs_orbits hd base (by
    intro x y hy
    exact ⟨(permutes_poles hs x hy.1).1, by rw [hy.2, zero_pow (by positivity)]⟩)
  refine ⟨_,_,hc,hb,fun s hs' => ?_⟩
  rw [moment, Finset.sum_filter, countPairs, countPairs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  let z := fun i => (x i).val
  split
  · rename_i hg
    change good z at hg
    rw [count_solutions (Nat.mul_pos hd hs')]
    simp only [cover, base, show good (fun i => (x i).val) from hg, true_and]
    simp
    symm
    have hzero : (univ.filter (fun y : Ext 2 (d*s) 1 => y = 0)) = {0} := by
      ext y
      simp
    rw [hzero, card_singleton, Nat.cast_one]
  · rename_i hg
    change ¬good z at hg
    simp [cover, base, show ¬good (fun i => (x i).val) from hg]

theorem moment_integral {A : Data D K} (hd : 1 ≤ d) (hs : Stable A d) :
    IntegralTrace (fun s => moment A (d*s)) := by
  obtain ⟨P,Q,hP,hQ,he⟩ := moment_orbits hd hs
  have hp : IntegralTrace P := integral_zeta hP
  have hq : IntegralTrace Q := integral_zeta hQ
  exact (hp.sub hq).congr he

end
end ChowlaAndTwinPrimeOverFqT.Pole
end

/- PoleDescent -/
section
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

noncomputable section

namespace Pole
open TgfqtShortProof TgfqtShortProof.Toric Finset Dwork

variable {D K d : ℕ}
def rankBudget (D K : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (D + 1), (2 : ℝ) ^ r * (Nat.choose K r : ℝ)

def RankBound : Prop :=
  ∀ (D K : ℕ), 2 ≤ D → ∀ (d : ℕ), 19 ≤ d →
    ∀ A : Data D K, Stable A d → Active A →
      expansion (fun s => (moment A (d*s) : ℝ)) (rankBudget D K)

theorem Stable.iterate {A : Data D K} (h : Stable A d) (s : ℕ) : Stable A (d*s) := by
  obtain ⟨σ,hσ⟩ := h
  refine ⟨σ^s, ?_⟩
  intro j
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨h1,h2,h3⟩ := hσ ((σ^s) j)
    rw [h1, h2, h3, ih.1, ih.2.1, ih.2.2, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.mul_succ, pow_add]
    exact ⟨rfl,rfl,rfl⟩

theorem descend (hweak : Weak) (hrank : RankBound) (hD : 1 ≤ D)
    (hd : 19 ≤ d) {A : Data D K} (hs : Stable A d) (ha : Active A) :
    |(moment A d : ℝ)| ≤ rankBudget D K *
        ((2^d:ℕ):ℝ) ^ (((D:ℝ)+1)/2) := by
  have applyLarge (hlarge : 2 ≤ D) : |(moment A d : ℝ)| ≤ rankBudget D K *
        ((2^d:ℕ):ℝ) ^ (((D:ℝ)+1)/2) := by
    have h := hrank D K hlarge d hd A hs ha
    obtain ⟨C,hC,hg⟩ := hweak D K hD
    let q := ((2^d:ℕ):ℝ)
    have hq : 0 < q := by unfold q; positivity
    have he : q ^ (((D:ℝ)+1)/2) = (Real.sqrt q)^(D+1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hq.le]
      congr 1
      push_cast
      ring
    rw [he]
    have hb (s : ℕ) (hs' : 1 ≤ s) : |(moment A (d*s) : ℝ)| ≤ C * ((Real.sqrt q)^(D+1))^s := by
      have ht := hg (d*s) (Nat.mul_pos (by omega) hs') A (hs.iterate s) ha
      have he' : Real.sqrt ((2^(d*s):ℕ):ℝ) = (Real.sqrt q)^s := by
        rw [pow_mul, Nat.cast_pow]
        change Real.sqrt (q^s) = _
        rw [show q^s = ((Real.sqrt q)^s)^2 by
          rw [← pow_mul,Nat.mul_comm, pow_mul,Real.sq_sqrt hq.le]]
        exact Real.sqrt_sq (by positivity)
      rw [he', ← pow_mul, Nat.mul_comm s, pow_mul] at ht
      exact ht
    simpa only [Nat.mul_one] using h.apply_poles hC.le (by positivity) hb
  by_cases hbig : 2 ≤ D
  · exact applyLarge hbig
  have h1 : D = 1 := by omega
  subst D
  have hg : 1 ≤ rankBudget 1 K := by
    rw [rankBudget]
    have hl := single_le_sum (s:=range (1+1)) (f:=fun r => (2:ℝ)^r * (K.choose r : ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (by decide : 0 < 1+1))
    simpa using hl
  rw [show (((1:ℕ):ℝ)+1)/2 = 1 by norm_num,Real.rpow_one]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hg)
  rw [moment,Int.cast_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans (sum_le_card_nsmul _ _ 1 (fun x _ => ?_)) ?_
  · unfold psi2
    split <;> norm_num
  rw [nsmul_eq_mul,mul_one,Nat.cast_le]
  refine (card_le_univ _).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,card_fqSubfield 2 _ _ (by omega) le_rfl,mul_one,pow_one]

private lemma toField {F : Type} [Field F] [Fintype F] {L : Type} [Field L]
    (φ : F →+* L) (e : L →+* Bar 2) (hd : 1 ≤ d) (hcard : Fintype.card F = 2^d) :
    ∃ E : F ≃ Ext 2 d 1, ∀ x : F, (E x).val = e (φ x) := by
  let f : F → Ext 2 d 1 := fun x =>
    ⟨e (φ x), by
      rw [mem_fqSubfield_of_pos hd le_rfl, Nat.mul_one, ← map_pow, ← map_pow, ← hcard]
      rw [FiniteField.pow_card]⟩
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ h => φ.injective (e.injective (congrArg Subtype.val h)),
      by rw [hcard, card_fqSubfield 2 d 1 hd le_rfl, Nat.mul_one]⟩
  exact ⟨Equiv.ofBijective f hbij, fun _ => rfl⟩

private lemma active_map {L : Type} [Field L] (e : L →+* Bar 2)
    (β u γ : Fin K → L)
    (ha : D - 1 ≤ ((Finset.univ.image β).filter (fun b =>
      ∃ c : L, (∑ j ∈ Finset.univ.filter (fun j => β j = b ∧ u j = c), γ j) ≠ 0)).card) :
    Active (D := D) ⟨e ∘ β, e ∘ u, e ∘ γ⟩ := by
  refine ha.trans (Finset.card_le_card_of_injOn e ?_ e.injective.injOn)
  intro b hb
  obtain ⟨hb, c, hc⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨?_, e c, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨j,hj,rfl⟩
  · simp only [Function.comp_apply, e.injective.eq_iff]
    rw [← map_sum]
    exact (map_ne_zero e).mpr hc

set_option maxHeartbeats 1100000 in
private lemma raw_transfer {F L : Type} [Field F] [Fintype F] [Field L]
    (φ : F →+* L) (e : L →+* Bar 2) (hd : 1 ≤ d) (hcard : Fintype.card F = 2^d)
    (β u γ : Fin K → L) (phaseF : (Fin D → F) → F)
    (hphase : ∀ v : Fin D → F,
        (∀ j : Fin K, (∑ i : Fin D, φ (v i) * β j ^ (i : ℕ)) + u j ≠ 0) →
        φ (phaseF v) = ∑ j : Fin K, γ j / ((∑ i : Fin D, φ (v i) * β j ^ (i : ℕ)) + u j)) :
    (∑ v ∈ univ.filter (fun v : Fin D → F =>
      ∀ j : Fin K, (∑ i : Fin D, φ (v i) * β j ^ (i : ℕ)) + u j ≠ 0),
      (psi2 d (phaseF v) : ℝ)) =
    (moment (D := D) ⟨e ∘ β, e ∘ u, e ∘ γ⟩ d : ℝ) := by
  obtain ⟨E,hE⟩ := toField φ e hd hcard
  let ρ : (Fin D → F) ≃ (Fin D → Ext 2 d 1) := Equiv.piCongrRight fun _ => E
  let A : Data D K := ⟨e ∘ β, e ∘ u, e ∘ γ⟩
  have hf (v : Fin D → F) (j : Fin K) :
      factor A (fun i => (ρ v i).val) j = e ((∑ i : Fin D, φ (v i) * β j ^ (i : ℕ)) + u j) := by
    simp only [factor, A, Function.comp_apply, map_add, map_sum, map_mul, map_pow]
    change (∑ i : Fin D, (E (v i)).val * e (β j) ^ (i : ℕ)) + _ = _
    simp only [hE]
  rw [moment, Int.cast_sum]
  refine Finset.sum_equiv ρ (fun v => ?_) (fun v hv => ?_)
  · change _ ↔ ρ v ∈ univ.filter (fun x : Fin D → Ext 2 d 1 => ∀ j, factor A (fun i => (x i).val) j ≠ 0)
    simp only [mem_filter, mem_univ, true_and, hf, ne_eq, map_eq_zero]
  · have he : value A (fun i => (ρ v i).val) = e (φ (phaseF v)) := by
      rw [hphase v (mem_filter.mp hv).2, map_sum, value]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf, map_div₀]
      rfl
    change _ = (psi2 d (value A (fun i => (ρ v i).val)) : ℝ)
    rw [he]
    simp only [psi2, trace2_map, map_eq_zero]

set_option maxHeartbeats 850000 in
theorem vandermonde (hweak : Weak) (hrank : RankBound) (hd : 19 ≤ d) :
    VandermondeASBound d := by
  let F := GaloisField 2 d
  let _ : Fintype F := Fintype.ofFinite F
  let L := AlgebraicClosure F
  let φ : F →+* L := algebraMap F L
  let ψ : F →ₐ[ZMod 2] Bar 2 := IsAlgClosed.lift
  let _ : Algebra F (Bar 2) := ψ.toRingHom.toAlgebra
  let e : L →+* Bar 2 := (IsAlgClosed.lift (R:=F) (S:=L) (M:=Bar 2)).toRingHom
  have hcard : Fintype.card F = 2^d := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 d (by omega)
  intro D K hD β u γ hs ha phaseF hp
  rw [raw_transfer φ e (by omega : 1 ≤ d) hcard β u γ phaseF hp]
  refine descend hweak hrank hD hd ?_ (active_map e β u γ ha)
  obtain ⟨σ,hσ⟩ := hs
  refine ⟨σ, fun j => ?_⟩
  obtain ⟨h1,h2,h3⟩ := hσ j
  simp only [Function.comp_apply, h1,h2,h3, map_pow, and_self]

end Pole

end

end ChowlaAndTwinPrimeOverFqT
end

/- PoleWeak -/
section
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

noncomputable section

namespace Pole
open TgfqtShortProof TgfqtShortProof.Toric Finset Dwork

variable {D K d : ℕ}

/-- The extension estimate uses a constant depending only on dimension and pole count. -/
theorem extension_bound : Weak :=
  weak_of_generic (genericWeak_of_forcedWeak (forcedWeak_of_simpleWeak
    (Gale.simple_weak (Gale.sliced_bound Gale.goal))))

theorem pole_estimate_of_rank (h : RankBound) (hd : 19 ≤ d) : VandermondeASBound d :=
  vandermonde extension_bound h hd
end Pole

end

end ChowlaAndTwinPrimeOverFqT
end

/- PoleRanks -/
section
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

noncomputable section

namespace Pole
open Dwork TgfqtShortProof TgfqtShortProof.Toric UniformCharTwo.Germ Finset
variable {I E : Type} [Fintype I] [DecidableEq E] {w : E → PosReal}
abbrev Endo (w : E → PosReal) := WeightedC0 2 E w →L[ℂ_[2]] WeightedC0 2 E w

def multiplicity (A : Endo w) (z : ℂ_[2]) : ℕ :=
  Module.finrank ℂ_[2] ↥(⨆ n : ℕ, genEigenspace A z n)

private lemma det_order (A : Endo w) (ha : IsNuclear A) {z : ℂ_[2]} (hz : z ≠ 0) :
    HasOrder (fredholmDet A) z (multiplicity A z) := by
  obtain ⟨m,f,hf,_,hn,he⟩ := exists_vanishingOrder
    ha.isPadicEntire_fredholmCoeff (fredholmCoeff_zero A) hz
  have ht : fredholmDet A = oneSubInvX z ^ m * PowerSeries.mk f := he
  obtain ⟨_,hfin,hstab⟩ := finrank_genEigenspace_eq_vanishingOrder ha hz hf hn ht
  have hmul : (⨆ n : ℕ, genEigenspace A z n) = genEigenspace A z m := by
    refine le_antisymm (iSup_le fun n => ?_) (le_iSup (fun n => genEigenspace A z n) m)
    rcases le_total n m with h|h
    · exact genEigenspace_mono A z h
    · exact le_of_eq (hstab n h)
  rw [multiplicity,hmul,hfin]
  exact ⟨PowerSeries.mk f, by simpa only [Ent,PowerSeries.coeff_mk] using hf,
    by simpa only [UniformCharTwo.Germ.value,PowerSeries.coeff_mk] using hn, ht⟩

private def pos (I : Type) [Fintype I] : Finset (Finset I) :=
  univ.filter (fun S : Finset I => Even S.card)

private def neg (I : Type) [Fintype I] : Finset (Finset I) :=
  univ.filter (fun S : Finset I => ¬Even S.card)

private lemma split_sign {R : Type} [CommRing R] (f : Finset I → R) :
    ∑ S : Finset I, (-1:R)^S.card * f S =
      (∑ S : ↥(pos I), f S.val) - ∑ S : ↥(neg I), f S.val := by
  rw [sum_coe_sort (pos I) f, sum_coe_sort (neg I) f,pos,neg,sum_filter,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  rcases Nat.even_or_odd S.card with h|h
  · simp [h,h.neg_one_pow]
  · simp only [Nat.not_even_iff_odd.mpr h,h.neg_one_pow,not_false_eq_true,ite_true,ite_false,neg_one_mul,zero_sub]

private def restrict (A : Finset I → Endo w) (T : Finset (Finset I)) :
    FredFamily (I:=fun _ : ↥T => E) (fun _ => w) := fun S => A S.val

omit [Fintype I] in
private lemma prod_order (A : Finset I → Endo w) (ha : ∀ S, IsNuclear (A S))
    (T : Finset (Finset I)) {z : ℂ_[2]} (hz : z ≠ 0) :
    orderAt (fdProduct (restrict A T)) z = ∑ S : ↥T, multiplicity (A S.val) z := by
  exact (fd_order_prod univ (fun S : ↥T => fredholmDet (A S.val)) z
    (fun S => multiplicity (A S.val) z) (fun S => det_order (A S.val) (ha _) hz)).order_eq hz

def altMultiplicity (A : Finset I → Endo w) (z : ℂ_[2]) : ℤ :=
  ∑ S : Finset I, (-1:ℤ)^S.card * (multiplicity (A S) z : ℤ)

private lemma mass (A : Finset I → Endo w) (ha : ∀ S, IsNuclear (A S))
    {z : ℂ_[2]} (hz : z ≠ 0) :
    weight (fdProduct (restrict A (neg I))) (fdProduct (restrict A (pos I))) z =
      altMultiplicity A z := by
  rw [UniformCharTwo.Germ.weight,prod_order A ha _ hz,prod_order A ha _ hz,altMultiplicity,split_sign,
      Nat.cast_sum,Nat.cast_sum]

/-- A bound for the signed dimensions of finitely many generalized eigenspaces
gives a power-sum expansion, with the same bound on its total mass. -/
theorem expansion_of_nuclear (A : Finset I → Endo w) (ha : ∀ S, IsNuclear (A S))
    (T : ℕ → ℤ) {q : ℕ} (hq : 0 < q) {B : ℝ} (hB : 1 ≤ B)
    (hT : ∀ n, 0 < n → |(T n : ℝ)| ≤ B ^ n)
    (ht : ∀ n : ℕ, 0 < n → (q:ℂ_[2])^n * (T n:ℂ_[2]) =
      ∑ S, (-1:ℂ_[2])^S.card * nuclearTrace ((A S)^n))
    {N : ℕ} (hr : ∀ Z : Finset ℂ_[2], (∀ z ∈ Z, z ≠ 0) →
      (∑ z ∈ Z, |altMultiplicity A z|) ≤ (N:ℤ)) :
    expansion (fun n => (T n : ℝ)) N := by
  let U := restrict A (neg I)
  let V := restrict A (pos I)
  have hu : ∀ i, IsNuclear (U i) := fun i => ha _
  have hv : ∀ i, IsNuclear (V i) := fun i => ha _
  let s : ℕ → ℤ := fun n => if n = 0 then 0 else (q:ℤ)^n * T n
  have hs : s 0 = 0 := ite_eq_left rfl
  have hb : 1 ≤ (q:ℝ) * B := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) hB
  have hg (n : ℕ) : |(s n:ℝ)| ≤ ((q:ℝ)*B)^n := by
    rcases Nat.eq_zero_or_pos n with h|h
    · rw [h,hs]; simp
    · simp only [s,ite_eq_right h.ne',Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,
        abs_of_pos (by positivity : 0 < (q:ℝ)^n),mul_pow]
      exact mul_le_mul_of_nonneg_left (hT n h) (by positivity)
  have he : (fun n => if n = 0 then 0 else fdTrace V n - fdTrace U n) =
      fun n => (s n:ℂ_[2]) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h,hs]
    · simp only [s,ite_eq_right h.ne',Int.cast_mul,Int.cast_pow,Int.cast_natCast,ht n h]
      exact (split_sign (fun S => nuclearTrace ((A S)^n))).symm
  have hl := fd_logDiff U V hu hv
  rw [he] at hl
  obtain ⟨Z,hZ,hpow⟩ := UniformCharTwo.Germ.signed_expansion (fdProduct_zero U)
    (fdProduct_zero V) (fd_ent U hu) (fd_ent V hv) s hs hb hg hl
  obtain ⟨e⟩ := PhasePath.cp_equiv 2
  have hn : ∀ z ∈ Z, z ≠ 0 := fun z h => ((hZ z).mp h).1
  refine ⟨ℂ_[2], Z, (fun z => e (z⁻¹) / q), (fun z => (altMultiplicity A z:ℂ)), ?_, ?_⟩
  · simp only [Complex.norm_intCast]
    exact_mod_cast hr Z hn
  intro n hn'
  have hm := congrArg e (hpow n hn')
  simp only [s,ite_eq_right (Nat.ne_of_gt hn'),map_mul,map_pow,map_intCast,Int.cast_mul,
    Int.cast_natCast,Int.cast_pow,map_natCast,map_sum] at hm
  apply mul_left_cancel₀ (pow_ne_zero n (by exact_mod_cast hq.ne' : (q:ℂ) ≠ 0))
  rw [Complex.ofReal_intCast,hm,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  change ((_ : ℤ) : ℂ) * e (z⁻¹) ^ n = (q:ℂ)^n * ((altMultiplicity A z : ℂ) * (e (z⁻¹) / q)^n)
  rw [show UniformCharTwo.Germ.weight (fdProduct U) (fdProduct V) z = _ from mass A ha (hn z hz),
      div_pow,mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero n (by exact_mod_cast hq.ne' : (q:ℂ) ≠ 0))]

end Pole

end

end ChowlaAndTwinPrimeOverFqT
end

/- PoleReduced -/
section
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

noncomputable section

namespace Pole
open TgfqtShortProof TgfqtShortProof.Toric Finset Dwork

variable {D K d : ℕ}

open Grouping

def Reduced (A : Data D K) : Prop :=
  Function.Injective (label A) ∧
    D-1 ≤ ((univ.filter (fun j => A.γ j ≠ 0)).image A.β).card

private theorem active_exists {A : Data D K} {b c : Bar 2}
    (hc : ∑ j ∈ univ.filter (fun j => A.β j = b ∧ A.u j = c), A.γ j ≠ 0) :
    (b,c) ∈ labels A ∧ residue A (b,c) ≠ 0 := by
  have hr : residue A (b,c) ≠ 0 := by
    simpa only [residue,label,Prod.mk.injEq] using hc
  refine ⟨?_,hr⟩
  by_contra hn
  apply hr
  refine sum_eq_zero fun j hj => ?_
  exact False.elim (hn (mem_image.mpr ⟨j,mem_univ _,(mem_filter.mp hj).2⟩))

theorem reduce (A : Data D K) (hs : Stable A d) (ha : Active A) :
    ∃ L ≤ K, ∃ B : Data D L, Stable B d ∧ Reduced B ∧ ∀ t : ℕ, moment A t = moment B t := by
  let L := (labels A).card
  let e : Fin L ≃ ↥(labels A) := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let B : Data D L := ⟨fun i => (e i).val.1,fun i => (e i).val.2,fun i => residue A (e i).val⟩
  have hf (x : Fin D → Bar 2) (i : Fin L) : factor B x i = line x (e i).val := rfl
  refine ⟨L,count_labels A,B,?_,⟨?_,?_⟩,?_⟩
  · let τ := perm (stable_labels A hs)
    refine ⟨(e.trans τ).trans e.symm,fun j => ?_⟩
    simp only [Equiv.trans_apply,B,Equiv.apply_symm_apply]
    exact ⟨rfl,rfl,stable_residue A hs (e j).val⟩
  · exact fun i j hij => e.injective (Subtype.ext hij)
  · refine le_trans ha (card_le_card fun b hb => ?_)
    obtain ⟨_,c,hc⟩ := mem_filter.mp hb
    have h := active_exists (A:=A) hc
    obtain ⟨i,hi⟩ := e.surjective ⟨(b,c),h.1⟩
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simpa only [B,hi] using h.2
    · simp only [B,hi]
  intro t
  have hv (x : Fin D → Bar 2) : value A x = value B x := by
    have hm : ((univ : Finset (Fin K)) : Set (Fin K)).MapsTo (label A) (labels A) :=
      fun j _ => mem_image_of_mem _ (mem_univ _)
    rw [value,← sum_fiberwise_of_maps_to hm]
    calc
      _ = ∑ p ∈ labels A, residue A p / line x p := by
        refine sum_congr rfl fun p _ => ?_
        rw [residue,sum_div]
        refine sum_congr rfl fun j hj => ?_
        rw [← (mem_filter.mp hj).2,line_label]
      _ = _ := by
        rw [← sum_coe_sort,← e.sum_comp]
        rfl
  have hh (x : Fin D → Bar 2) : (∀ j, factor A x j ≠ 0) ↔ ∀ j, factor B x j ≠ 0 := by
    constructor
    · intro h i
      obtain ⟨j,_,hj⟩ := mem_image.mp (e i).property
      rw [hf,← hj,line_label]
      exact h j
    intro h j
    obtain ⟨i,hi⟩ := e.surjective ⟨label A j,mem_image_of_mem _ (mem_univ _)⟩
    have h' := h i
    rw [hf,hi] at h'
    exact h'
  simp only [moment,hh,hv]

end Pole

end

end ChowlaAndTwinPrimeOverFqT
end

/- PoleGeneric -/
section
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

noncomputable section

namespace Pole
open TgfqtShortProof.Toric Finset Dwork
namespace Lift
open Pole.Top

variable {D K d : ℕ}

abbrev Val := ↥(padicValSubring 2)
abbrev bar := Bar 2
def teich (a : bar) : Val := ⟨teichLift 2 a, norm_teichLift_le_one a⟩
lemma teich_red (a : bar) : padicRed 2 (teich a) = padicResidueLift 2 a :=
  padicRed_teichLift a

private def bad (D : ℕ) (b : Fin K → K2) (S : Finset (Fin K)) :=
  ¬ Set.InjOn b ↑S ∨ D < S.card

private theorem dependence (b : Fin K → K2) {S : Finset (Fin K)} (h : bad D b S) :
    ∃ c : Fin K → K2, (∀ i : Fin D, ∑ j ∈ S, c j * b j ^ i.val = 0) ∧
      ∃ j ∈ S, c j ≠ 0 := by
  let v : ↥S → Fin D → K2 := fun j i => b j.val ^ i.val
  have hl : ¬ LinearIndependent K2 v := by
    intro hv
    rcases h with h|h
    · apply h
      intro i hi j hj he
      have eq : v ⟨i,hi⟩ = v ⟨j,hj⟩ := by
        funext k
        exact congrArg (fun x => x ^ k.val) he
      exact congrArg Subtype.val (hv.injective eq)
    · have hdim := hv.fintype_card_le_finrank
      rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at hdim
      exact (not_le.mpr h) hdim
  obtain ⟨a,ha,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hl
  refine ⟨fun i => if hi : i ∈ S then a ⟨i,hi⟩ else 0,fun i => ?_,
    j.val,j.property,by simpa only [dite_eq_left j.property] using hj⟩
  rw [← sum_coe_sort]
  have hh := congrFun ha i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v] at hh
  simpa only [dite_eq_left (Subtype.property _)] using hh

private lemma combine (b u c : Fin K → K2) (S : Finset (Fin K))
    (hc : ∀ i : Fin D, ∑ j ∈ S, c j * b j ^ i.val = 0) (h : ∑ j ∈ S, c j * u j ≠ 0) :
    ∃ a : Fin K → K2, ∑ j ∈ S, a j • form D b u j = 1 := by
  let z := ∑ j ∈ S, c j * u j
  refine ⟨fun j => z⁻¹ * c j, ?_⟩
  have he : ∑ j ∈ S, c j • form D b u j = MvPolynomial.C z := by
    simp only [form,MvPolynomial.smul_eq_C_mul,mul_add,Finset.mul_sum,← mul_assoc,
      ← map_mul,sum_add_distrib]
    rw [sum_comm (s:=S) (t:=univ), ← map_sum]
    simp only [← sum_mul,← map_sum,hc,map_zero,zero_mul,sum_const_zero,add_zero]
    rfl
  simp only [mul_smul]
  rw [← Finset.smul_sum,he,MvPolynomial.smul_eq_C_mul,← map_mul,
    inv_mul_cancel₀ (show z ≠ 0 from h),map_one]

private def avoidPoly (u : Fin K → Val) (S : Finset (Fin K)) (c : Fin K → K2) :
    Polynomial K2 :=
  (∑ j ∈ S, C (c j * (u j : K2))) + ∑ j ∈ S, C (2 * c j) * X ^ (j.val + 1)

private lemma avoid_ne (u : Fin K → Val) (S : Finset (Fin K)) (c : Fin K → K2)
    (hc : ∃ j ∈ S, c j ≠ 0) : avoidPoly u S c ≠ 0 := by
  obtain ⟨j,hj,h⟩ := hc
  have he : (avoidPoly u S c).coeff (j.val+1) = 2 * c j := by
    simp only [avoidPoly,Polynomial.coeff_add,Polynomial.finsetSum_coeff,Polynomial.coeff_C,
      Nat.add_one_ne_zero,ite_false,sum_const_zero,zero_add,Polynomial.coeff_C_mul_X_pow,
      Nat.succ_inj,Fin.val_inj]
    exact sum_ite_eq S j (fun k => 2 * c k) |>.trans (ite_eq_left hj)
  intro hz
  rw [hz,Polynomial.coeff_zero] at he
  exact mul_ne_zero (by norm_num) h he.symm


/-- A lift perturbing only the offsets suffices to separate every inconsistent
family in characteristic zero, leaving the residue-field data unchanged. -/
theorem choose_offsets (D : ℕ) (b : Fin K → K2) (u : Fin K → Val) :
    ∃ v : Fin K → Val, (∀ j, padicRed 2 (v j) = padicRed 2 (u j)) ∧
      Good D b (fun j => (v j : K2)) := by
  let J := {S : Finset (Fin K) // bad D b S}
  choose c hc hn using fun S : J => dependence b S.property
  let P : J → Polynomial K2 := fun S => avoidPoly u S.val (c S)
  let U : Finset K2 := univ.biUnion (fun S : J => (P S).roots.toFinset)
  have ex : ∃ t : Val, (t:K2) ∉ U := by
    by_contra! he
    have hfin : Set.Finite (Set.univ : Set Val) :=
      U.finite_toSet.preimage (f:=fun t : Val => (t:K2)) Subtype.val_injective.injOn |>.subset
        (fun t _ => he t)
    exact Set.infinite_univ hfin
  obtain ⟨t,ht⟩ := ex
  let v : Fin K → Val := fun j => u j + 2 * t ^ (j.val + 1)
  refine ⟨v,fun j => ?_,fun S hs => ?_⟩
  · have h2 : (2 : PadicResidueField 2) = 0 := by
      simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero (PadicResidueField 2) 2)
    simp only [v,map_add,map_mul,map_ofNat,h2,zero_mul,add_zero]
  let i : J := ⟨S,hs⟩
  apply combine b _ (c i) S (hc i)
  intro hz
  have hp : (P i).eval (t:K2) = 0 := by
    rw [← hz]
    unfold P avoidPoly
    rw [Polynomial.eval_add,Polynomial.eval_finsetSum,Polynomial.eval_finsetSum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have he : ((2:Val) : K2) = 2 := map_ofNat (padicValSubring 2).subtype 2
    simp [v,he]
    ring
  exact ht (mem_biUnion.mpr ⟨i,mem_univ _,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (avoid_ne u S (c i) (hn i))).mpr hp)⟩)

end Lift
end Pole

end

end ChowlaAndTwinPrimeOverFqT
end

/- PoleChart -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Lift
open Finset Dwork TgfqtShortProof.Toric MvPolynomial
open TgfqtLongProof.EvalSum
open scoped Classical

variable {D K d s : ℕ}

section
variable {R S : Type} [CommRing R] [CommRing S] (D : ℕ) (b u g : Fin K → R)

abbrev Poly (D : ℕ) (R : Type) [CommRing R] := MvPolynomial (Top.V D) R

def affine (j : Fin K) : MvPolynomial (Fin D) R :=
  C (u j) + ∑ i : Fin D, C (b j ^ i.val) * X i

def den : MvPolynomial (Fin D) R := ∏ j, affine D b u j

def num : MvPolynomial (Fin D) R :=
  ∑ j, C (g j) * ∏ k ∈ univ.erase j, affine D b u k

def chart : Poly D R :=
  X (some none) * rename (fun i => some (some i)) (num D b u g) +
    X none * (1 - rename (fun i => some (some i)) (den D b u) * X (some none))

lemma chart_map (φ : R →+* S) :
    MvPolynomial.map φ (chart D b u g) = chart D (φ ∘ b) (φ ∘ u) (φ ∘ g) := by
  simp only [chart,map_add,map_mul,map_X,map_one,map_sub,map_rename,num,den,affine,
    map_prod,map_sum,map_C,map_pow,Function.comp_apply]

lemma chart_equiv (σ : Equiv.Perm (Fin K)) :
    chart D (b ∘ σ) (u ∘ σ) (g ∘ σ) = chart D b u g := by
  have hn : num D (b ∘ σ) (u ∘ σ) (g ∘ σ) = num D b u g := by
    unfold num
    rw [← Equiv.sum_comp σ (fun j => C (g j) * ∏ k ∈ univ.erase j, affine D b u k)]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [Function.comp_apply]
    congr 1
    refine prod_bij (fun i _ => σ i) ?_ (fun _ _ _ _ he => σ.injective he) ?_ (fun _ _ => rfl)
    · exact fun _ h => mem_erase.mpr ⟨fun e => (mem_erase.mp h).1 (σ.injective e),mem_univ _⟩
    · intro i hi
      obtain ⟨k,rfl⟩ := σ.surjective i
      exact ⟨k,mem_erase.mpr ⟨fun he => (mem_erase.mp hi).1 (congrArg σ he),mem_univ _⟩,rfl⟩
  have hd : den D (b ∘ σ) (u ∘ σ) = den D b u :=
    Equiv.prod_comp σ (affine D b u)
  rw [chart,hn,hd,chart]

end

lemma chart_top (b u g : Fin K → Top.K2) :
    chart D b u g = Top.graph D b u g := by
  simp only [Top.graph,Top.lift,Top.P,Top.Q,smul_eq_C_mul]
  rfl

lemma chart_fixed {A : Data D K} (hs : Stable A d) (m : Top.V D →₀ ℕ) :
    (chart D A.β A.u A.γ).coeff m ^ (2^d) = (chart D A.β A.u A.γ).coeff m := by
  obtain ⟨σ,hσ⟩ := hs
  have hb : iterateFrobenius bar 2 d ∘ A.β = A.β ∘ σ := funext fun j => (hσ j).1.symm
  have hu : iterateFrobenius bar 2 d ∘ A.u = A.u ∘ σ := funext fun j => (hσ j).2.1.symm
  have hg : iterateFrobenius bar 2 d ∘ A.γ = A.γ ∘ σ := funext fun j => (hσ j).2.2.symm
  rw [← iterateFrobenius_def,← coeff_map,chart_map,hb,hu,hg,chart_equiv]

def entry (hd : 0 < d) {A : Data D K} (hs : Stable A d) (m : Top.V D →₀ ℕ) : FF 2 d 1 :=
  ⟨(chart D A.β A.u A.γ).coeff m, by
    rw [mem_fqSubfield_of_pos hd le_rfl,mul_one]
    exact chart_fixed hs m⟩


structure Lifted (A : Data D K) where
  v : Fin K → Val
  same : ∀ j, padicRed 2 (v j) = padicResidueLift 2 (A.u j)
  good : Top.Good D (teichLift 2 ∘ A.β) (fun j => (v j : Top.K2))

theorem liftable (A : Data D K) : Nonempty (Lifted A) := by
  obtain ⟨v,hv,hg⟩ := choose_offsets D (teichLift 2 ∘ A.β) (teich ∘ A.u)
  exact ⟨⟨v,fun j => (hv j).trans (teich_red _),hg⟩⟩

namespace Lifted

variable {A : Data D K} (a : Lifted A)

def G := chart D (teich ∘ A.β) a.v (teich ∘ A.γ)

def terms := ↥(a.G.support)

instance : Fintype a.terms := inferInstanceAs (Fintype ↥(a.G.support))

def W (j : a.terms) : Index (Top.V D) := fun i => j.val i

def b (j : a.terms) : ℂ_[2] := a.G.coeff j.val

def c (hd : 0 < d) (hs : Stable A d) (j : a.terms) : FF 2 d 1 := entry hd hs j.val

def u (j : Fin K) : Top.K2 := a.v j

lemma red : MvPolynomial.map (padicRed 2) a.G =
    MvPolynomial.map (padicResidueLift 2) (chart D A.β A.u A.γ) := by
  rw [G,chart_map,chart_map]
  congr 1
  · exact funext fun j => teich_red _
  · exact funext a.same
  · exact funext fun j => teich_red _

lemma eqn : MvPolynomial.map (padicValSubring 2).subtype a.G =
    Top.graph D (teichLift 2 ∘ A.β) a.u (teichLift 2 ∘ A.γ) := by
  rw [G,chart_map,chart_top]
  rfl

lemma expansion :
    ∑ j : a.terms, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (a.W j)) (a.b j) =
      Top.graph D (teichLift 2 ∘ A.β) a.u (teichLift 2 ∘ A.γ) := by
  have hw (j : a.terms) : Finsupp.equivFunOnFinite.symm (a.W j) = j.val :=
    Finsupp.equivFunOnFinite.symm_apply_apply j.val
  rw [← a.eqn]
  have he := congrArg (MvPolynomial.map (padicValSubring 2).subtype) a.G.as_sum
  rw [map_sum] at he
  rw [he,← sum_coe_sort a.G.support _]
  refine sum_congr rfl fun j _ => ?_
  rw [hw,map_monomial]
  rfl

lemma coeff_red (m : Top.V D →₀ ℕ) :
    padicRed 2 (a.G.coeff m) = padicResidueLift 2 ((chart D A.β A.u A.γ).coeff m) := by
  rw [← coeff_map,a.red,coeff_map]

lemma close (hd : 0 < d) (hs : Stable A d) (j : a.terms) :
    ‖lift 2 d 1 (a.c hd hs j) - a.b j‖ < 1 := by
  change ‖(teich ((chart D A.β A.u A.γ).coeff j.val) : ℂ_[2]) -
    (a.G.coeff j.val : ℂ_[2])‖ < 1
  rw [← padicRed_eq_iff,teich_red,a.coeff_red]

lemma covered {m : Top.V D →₀ ℕ} (hm : m ∈ (chart D A.β A.u A.γ).support) :
    m ∈ a.G.support := by
  rw [mem_support_iff] at hm ⊢
  intro he
  have h := a.coeff_red m
  rw [he,map_zero] at h
  exact (map_ne_zero (padicResidueLift 2)).mpr hm h.symm

end Lifted

end ChowlaAndTwinPrimeOverFqT.Pole.Lift

end
end

/- PoleGraph -/
section
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Lift
open Finset Dwork TgfqtShortProof.Toric MvPolynomial
open TgfqtLongProof.EvalSum
open scoped Classical

variable {D K d s : ℕ}

namespace Lifted
variable {A : Data D K} (a : Lifted A)

lemma evaluated (hd : 0 < d) (hs : Stable A d) (x : Top.V D → FF 2 d s) :
    (poly (a.c hd hs) a.W x).val =
      eval (fun i => (x i).val) (chart D A.β A.u A.γ) := by
  let F := chart D A.β A.u A.γ
  let r := (FqSubfield 2 d s).subtype
  let y := fun i => (x i).val
  have he : eval y F = ∑ m ∈ a.G.support, F.coeff m * ∏ i, y i ^ m i := by
    have hh := congrArg (eval y) F.as_sum
    rw [map_sum] at hh
    simp only [eval_monomial,Finsupp.prod_pow] at hh
    rw [hh]
    refine sum_subset (fun m hm => a.covered hm) fun m _ hm => ?_
    rw [notMem_support_iff.mp hm,zero_mul]
  change r (poly (a.c hd hs) a.W x) = eval y F
  rw [he,← sum_coe_sort a.G.support _,poly,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,map_prod]
  simp only [map_pow]
  rfl
end Lifted

lemma add_psi (hd : 0 < d) (hs : 0 < s) (x : FF 2 d s) :
    TgfqtLongProof.EvalSum.add 2 d s x = (psi2 (d*s) x.val : ℂ_[2]) := by
  have ht : algebraMap (ZMod 2) bar (fqTrace 2 d s x) = trace2 (d*s) x.val := by
    rw [algebraMap_fqTrace,max_eq_right hd,max_eq_right hs]
    rfl
  have hh : dworkTheta 2 1 = -1 := (sq_eq_one_iff.mp
    (dworkTheta_one_pow_p (p:=2))).resolve_left dworkTheta_one_ne_one
  rw [TgfqtLongProof.EvalSum.add,canonicalAddChar_apply,hh,psi2,← ht]
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (fqTrace 2 d s x) with h|h <;>
    simp [h,ZMod.val_one_eq_one_mod]

lemma sum_phase (hd : 0 < d) (hs : 0 < s) (f : FF 2 d s → FF 2 d s)
    (a b : bar) (hf : ∀ x, (f x).val = a + x.val * b) :
    ∑ x, TgfqtLongProof.EvalSum.add 2 d s (f x) =
      if b = 0 then ((2^(d*s):ℕ):ℂ_[2]) * (psi2 (d*s) a : ℂ_[2]) else 0 := by
  let c := f 1 - f 0
  have h0 : (f 0).val = a := by simp only [hf,ZeroMemClass.coe_zero,zero_mul,add_zero]
  have hc : c.val = b := by simp [c,hf]
  have hc' : c = 0 ↔ b = 0 := by rw [← hc]; exact Subtype.ext_iff
  have he (x : FF 2 d s) : f x = f 0 + x * c := by
    apply Subtype.ext
    change (f x).val = (f 0).val + x.val * c.val
    rw [hf,h0,hc]
  let χ := TgfqtLongProof.EvalSum.add 2 d s
  have horth : (∑ x, χ (x*c)) =
      if c = 0 then ((2^(d*s):ℕ):ℂ_[2]) else 0 := by
    have hh := TgfqtShortProof.char_ortho (p:=2) (d:=d) (s:=s) c
    unfold TgfqtShortProof.FExt at hh
    rw [card_fqSubfield _ _ _ hd hs] at hh
    exact hh
  calc
    _ = χ (f 0) * ∑ x, χ (x*c) := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => (congrArg χ (he x)).trans (AddChar.map_add_eq_mul _ _ _)
    _ = _ := by
      rw [horth,show χ (f 0) = _ from add_psi hd hs (f 0),h0]
      by_cases hb : b = 0 <;> simp [hc',hb,mul_comm]


lemma eval_line (A : Data D K) (x : Fin D → bar) (j : Fin K) :
    eval x (affine D A.β A.u j) = factor A x j := by
  simp only [affine,factor,map_add,eval_C,map_sum,map_mul,eval_X]
  rw [add_comm]
  exact congrArg (· + A.u j) (sum_congr rfl fun _ _ => mul_comm _ _)

lemma eval_den (A : Data D K) (x : Fin D → bar) :
    eval x (den D A.β A.u) = ∏ j, factor A x j := by
  simp only [den,map_prod,eval_line]

lemma eval_ratio (A : Data D K) (x : Fin D → bar) (h : ∀ j, factor A x j ≠ 0) :
    (eval x (den D A.β A.u))⁻¹ * eval x (num D A.β A.u A.γ) = value A x := by
  have hp : ∏ j, factor A x j ≠ 0 := prod_ne_zero_iff.mpr fun j _ => h j
  simp only [eval_den,num,value,map_sum,eval_C,map_mul,map_prod,eval_line,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  apply (eq_div_iff (h j)).mpr
  rw [mul_assoc,mul_assoc,prod_erase_mul _ _ (mem_univ j),mul_left_comm,inv_mul_cancel₀ hp,mul_one]

lemma fixed_den (hd : 0 < d) (hs : 0 < s) {A : Data D K} (ha : Stable A d)
    (x : Fin D → FF 2 d s) :
    eval (fun i => (x i).val) (den D A.β A.u) ∈ FqSubfield 2 d s := by
  obtain ⟨σ,hσ⟩ := ha.iterate s
  rw [eval_den,mem_fqSubfield_of_pos hd hs,← prod_pow]
  refine Eq.trans ?_ (Equiv.prod_comp σ (factor A (fun i => (x i).val)))
  refine prod_congr rfl fun j _ => ?_
  rw [factor,add_pow_char_pow,sum_pow_char_pow,factor,(hσ j).1,(hσ j).2.1]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [mul_pow,(mem_fqSubfield_of_pos hd hs).mp (x i).property,pow_right_comm]

lemma inner (hd : 0 < d) (hs : 0 < s) {A : Data D K} (ha : Stable A d)
    (x : Fin D → FF 2 d s) (f : FF 2 d s → FF 2 d s → FF 2 d s)
    (hf : ∀ y z, (f y z).val = y.val *
      eval (fun i => (x i).val) (num D A.β A.u A.γ) +
      z.val * (1 - eval (fun i => (x i).val) (den D A.β A.u) * y.val)) :
    (∑ y, ∑ z, TgfqtLongProof.EvalSum.add 2 d s (f y z)) =
      if ∀ j, factor A (fun i => (x i).val) j ≠ 0 then
        ((2^(d*s):ℕ):ℂ_[2]) * (psi2 (d*s) (value A (fun i => (x i).val)) : ℂ_[2]) else 0 := by
  let v := fun i => (x i).val
  let H : FF 2 d s := ⟨eval v (den D A.β A.u), fixed_den hd hs ha x⟩
  have hn : H.val ≠ 0 ↔ ∀ j, factor A v j ≠ 0 := by
    change eval v (den D A.β A.u) ≠ 0 ↔ _
    rw [eval_den,prod_ne_zero_iff]
    simp
  let P := eval v (num D A.β A.u A.γ)
  have he (y : FF 2 d s) := sum_phase hd hs (f y) (y.val*P) (1-H.val*y.val) (hf y)
  simp only [he]
  by_cases h : ∀ j, factor A v j ≠ 0
  · rw [ite_eq_left h, sum_eq_single H⁻¹]
    · have h0 : H.val ≠ 0 := hn.mpr h
      have hi : (H⁻¹).val = H.val⁻¹ := rfl
      have hr : H.val⁻¹ * P = value A v := eval_ratio A v h
      simp only [hi,mul_inv_cancel₀ h0,sub_self,ite_true,hr]
      rfl
    · intro y _ hy
      refine ite_eq_right fun hh => hy (Subtype.ext ?_)
      exact (inv_eq_of_mul_eq_one_right (sub_eq_zero.mp hh).symm).symm
    · simp
  · rw [ite_eq_right h]
    have hz : H.val = 0 := not_ne_iff.mp (mt hn.mp h)
    simp [hz]


private def coords {R : Type} (x : Fin D → R) (p z : R) : Top.V D → R
  | none => z
  | some none => p
  | some (some i) => x i

private lemma split_option {R : Type} [Fintype R] [Fintype (Top.V D → R)]
    (f : (Top.V D → R) → ℂ_[2]) :
    ∑ v, f v = ∑ x : Fin D → R, ∑ p, ∑ z, f (coords x p z) := by
  let e : (Top.V D → R) ≃ (Fin D → R) × R × R := {
    toFun := fun v => (fun i => v (some (some i)),v (some none),v none)
    invFun := fun x => coords x.1 x.2.1 x.2.2
    left_inv := by
      intro v
      funext j
      rcases j with _|(_|i) <;> rfl
    right_inv := fun x => rfl }
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => Fintype.sum_prod_type _

private def fieldEq (hd : 0 < d) (hs : 0 < s) :
    FF 2 d s ≃ TgfqtShortProof.Toric.Ext 2 (d*s) 1 where
  toFun x := ⟨x.val, by
    rw [mem_fqSubfield_of_pos (Nat.mul_pos hd hs) le_rfl,mul_one]
    exact (mem_fqSubfield_of_pos hd hs).mp x.property⟩
  invFun x := ⟨x.val, by
    have hx := (mem_fqSubfield_of_pos (Nat.mul_pos hd hs) le_rfl).mp x.property
    rw [mul_one] at hx
    exact (mem_fqSubfield_of_pos hd hs).mpr hx⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 650000 in
theorem Lifted.twisted_eq {A : Data D K} (a : Lifted A)
    (hd : 0 < d) (ha : Stable A d) (hs : 0 < s) :
    twisted (a.c hd ha) a.W ∅ s = ((2^d:ℕ):ℂ_[2])^s * (moment A (d*s):ℂ_[2]) := by
  rw [TgfqtLongProof.EvalSum.twisted]
  simp only [notMem_empty,TgfqtLongProof.EvalSum.sign,ite_false,prod_const_one,one_mul]
  let first : Fintype (Top.V D → FF 2 d s) :=
    @Pi.instFintype (Top.V D) (fun _ => FF 2 d s) (fun a b => Classical.propDecidable (a = b))
      inferInstance (fun _ => inferInstance)
  rw [split_option]
  rw [moment,sum_filter,Int.cast_sum,mul_sum]
  let e := Equiv.arrowCongr (Equiv.refl (Fin D)) (fieldEq hd hs)
  rw [← e.sum_comp]
  refine sum_congr rfl fun x _ => ?_
  have hf (p z : FF 2 d s) :
      (poly (a.c hd ha) a.W (coords x p z)).val =
        p.val * eval (fun i => (x i).val) (num D A.β A.u A.γ) +
        z.val * (1 - eval (fun i => (x i).val) (den D A.β A.u) * p.val) := by
    rw [a.evaluated]
    simp only [chart,map_mul,map_add,map_sub,map_one,eval_X,eval_rename]
    rfl
  rw [inner hd hs ha x (fun p z => poly (a.c hd ha) a.W (coords x p z)) hf]
  rw [Int.cast_ite,Int.cast_zero,mul_ite,mul_zero,pow_mul,Nat.cast_pow]
  rfl

end ChowlaAndTwinPrimeOverFqT.Pole.Lift

end
end

/- PoleGraphRank -/
section
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

noncomputable section

namespace Pole
open TgfqtShortProof TgfqtShortProof.Toric Finset Dwork

variable {D K d : ℕ}

open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine Lift

variable {A : Data D K}

def lowerCount (D K : ℕ) := ∑ r ∈ range D, (2:ℕ)^r * K.choose r

def graphCount (D K : ℕ) := (2:ℕ)^D * K.choose D + lowerCount D K

lemma comparison {L : ℕ} (D : ℕ) (h : L ≤ K) : (graphCount D L : ℝ) ≤ rankBudget D K := by
  have he : graphCount D L = ∑ r ∈ range (D+1), (2:ℕ)^r * L.choose r := by
    rw [graphCount,lowerCount,sum_range_succ,add_comm]
  rw [he,Nat.cast_sum,rankBudget]
  refine sum_le_sum fun r _ => ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.choose_le_choose r h)) (by positivity)

private lemma trivial_estimate (A : Data D K) {s : ℕ} (hd : 0 < d) (hs : 0 < s) :
    |(moment A (d*s) : ℝ)| ≤ (((2^d:ℕ):ℝ)^D)^s := by
  have h := Nat.mul_pos hd hs
  have hh : Fintype.card (Fin D → TgfqtShortProof.Toric.Ext 2 (d*s) 1) = ((2^d)^D)^s := by
    rw [Fintype.card_fun,Fintype.card_fin,card_fqSubfield 2 _ _ h le_rfl,mul_one,pow_mul,
        ← pow_mul,Nat.mul_comm s,pow_mul]
  rw [moment,Int.cast_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans (sum_le_card_nsmul _ _ 1 (fun x _ => ?_)) ?_
  · unfold psi2
    split <;> norm_num
  · rw [nsmul_eq_mul,mul_one,← Nat.cast_pow,← Nat.cast_pow,← hh]
    exact Nat.cast_le.mpr (card_le_univ _)

def GraphRank : Prop :=
  ∀ (D K : ℕ), 2 ≤ D → ∀ (A : Data D K), Reduced A → ∀ (a : Lifted A),
    ∃ c : Finset (Top.V D) → Top.V D → ℂ_[2], ∀ {M : ℕ → ℂ_[2]}
      (T : Tower a.b a.W c M) (Z : Finset ℂ_[2]), (∀ z ∈ Z, z ≠ 0) →
        (∑ z ∈ Z, |altMultiplicity (T.F T.R le_rfl) z|) ≤ (graphCount D K : ℤ)

theorem rank_of_graph (h : GraphRank) : RankBound := by
  intro D K hD d hd A hs ha
  have hd' : 0 < d := by omega
  obtain ⟨L,hL,B,hb,hr,he⟩ := reduce A hs ha
  obtain ⟨a⟩ := liftable B
  obtain ⟨c,hc⟩ := h D L hD B hr a
  obtain ⟨T⟩ := tower hd' (a.c hd' hb) a.W a.b c (a.close hd' hb)
  apply TgfqtShortProof.expansion.mono _ (comparison D hL)
  refine expansion_of_nuclear (T.F T.R le_rfl) (T.nuc T.R le_rfl) (fun s => moment A (d*s))
    (q:=2^d) (by positivity) (B:=((2^d:ℕ):ℝ)^D) (by
      apply one_le_pow₀
      exact_mod_cast Nat.one_le_pow _ _ (by decide)) (fun s h => trivial_estimate A hd' h)
      (fun s h => ?_) (hc T)
  rw [he,← a.twisted_eq hd' hb h,T.trace T.R le_rfl s h]

theorem vandermonde_of_graph (h : GraphRank) (hd : 19 ≤ d) : VandermondeASBound d :=
  pole_estimate_of_rank (rank_of_graph h) hd

end Pole

end

end ChowlaAndTwinPrimeOverFqT
end

/- PoleDimension -/
section
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

noncomputable section

namespace Pole
open TgfqtShortProof TgfqtShortProof.Toric Finset Dwork

variable {D K d : ℕ}

open TgfqtLongProof EvalSum EvalSum.Affine Lift
open scoped GD

def LowEstimate : Prop :=
  ∀ (D K : ℕ), 2 ≤ D → ∀ β u γ : Fin K → ℂ_[2],
    (∀ j, ‖β j‖ ≤ 1) → (∀ j, ‖u j‖ ≤ 1) → (∀ j, γ j ≠ 0 → ‖γ j‖ = 1) →
    (∀ i j, β i ≠ β j → ‖β i - β j‖ = 1) →
    (∀ i j, i ≠ j → β i = β j → ‖u i - u j‖ = 1) →
    D - 1 ≤ ((univ.filter (fun j => γ j ≠ 0)).image β).card →
    CohBound (Polar.Forms.exterior ((GD.regularBase (Top.V D)).twist
      (dworkGamma 2) (Top.graph D β u γ))) (low (Top.V D)) (lowerCount D K)

private lemma apart (x y : Val) (h : padicRed 2 x ≠ padicRed 2 y) :
    ‖(x:ℂ_[2]) - (y:ℂ_[2])‖ = 1 := by
  refine le_antisymm ((norm_sub_le_max_padicComplex _ _).trans (max_le x.property y.property))
    (not_lt.mp ?_)
  exact fun he => h ((padicRed_eq_iff 2 x y).mpr he)

private lemma active_count (A : Data D K) (hr : Reduced A) :
    D - 1 ≤ ((univ.filter (fun j => (teichLift 2 ∘ A.γ) j ≠ 0)).image
      (teichLift 2 ∘ A.β)).card := by
  have hk (x : Bar 2) : teichLift 2 x ≠ 0 ↔ x ≠ 0 := by
    rw [← teichLift_zero (p:=2)]
    exact not_congr teichLift_injective.eq_iff
  simp only [Function.comp_apply,hk,← image_image,
    card_image_of_injective _ (teichLift_injective (p:=2))]
  exact hr.2

lemma graphRank_of_low (hl : LowEstimate) : GraphRank := by
  intro D K hD A hr a
  let b := teichLift 2 ∘ A.β
  let g := teichLift 2 ∘ A.γ
  have hb : ∀ i j, b i ≠ b j → ‖b i - b j‖ = 1 := by
    intro i j h
    apply apart (teich (A.β i)) (teich (A.β j))
    rw [teich_red,teich_red]
    exact fun he => h (congrArg (teichLift 2) ((padicResidueLift 2).injective he))
  have hu : ∀ i j, i ≠ j → b i = b j → ‖a.u i - a.u j‖ = 1 := by
    intro i j hij h
    apply apart (a.v i) (a.v j)
    rw [a.same,a.same]
    intro he
    exact hij (hr.1 (Prod.ext (teichLift_injective h) ((padicResidueLift 2).injective he)))
  have hg : ∀ j, g j ≠ 0 → ‖g j‖ = 1 := by
    intro j h
    apply norm_teichLift_eq_one
    exact fun he => h (by simp only [g,Function.comp_apply,he,teichLift_zero])
  have hh := hl D K hD b a.u g (fun j => norm_teichLift_le_one _) (fun j => (a.v j).property)
    hg hb hu (active_count A hr)
  have ht := Top.goal D K b a.u g (dworkGamma 2) (by omega) a.good (by
    rw [← norm_pos_iff,norm_dworkGamma]; positivity)
  have eq : GD.tagged a.b a.W = Top.graph D b a.u g := a.expansion
  rw [← eq,← GD.dagDiff_eq] at hh
  refine ⟨Polar.sgn 2,fun T Z hZ => ?_⟩
  have h2 : dagDiff a.b a.W (Polar.sgn 2) * dagDiff a.b a.W (Polar.sgn 2) = 0 :=
    LinearMap.ext (fun x => GD.dagDiff_square a.b a.W x)
  exact T.rankBound h2 (GD.top_bound a.b a.W eq ht) hh Z hZ

theorem estimate_of_low (hl : LowEstimate) (hd : 19 ≤ d) : VandermondeASBound d :=
  vandermonde_of_graph (graphRank_of_low hl) hd

end Pole

end

end ChowlaAndTwinPrimeOverFqT
end
