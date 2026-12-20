import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Contact
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Power
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Restart

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints.ContinuousFront.Foundation modules
(Apache-2.0).
-/

namespace Conjectures.BrownianBuriedPoints.FirstFrontAux

open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube ContinuousFrontFoundation

noncomputable section

private lemma escape_delta_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a b C β M δ : ℝ} (hab : a < b) (hM : 2 ≤ M) (hδ : 0 < δ)
    (hest : estimate (P.prod P) C β)
    {σ : Ω → ℝ} {B : Set Ω} (hpast : Past σ B) :
    (P.prod P).real (escaped a b σ B M δ) ≤ C * M ^ (-β) * (P.prod P).real B := by
  have hM0 : 0 < M := by linarith
  refine hpast.cost hB (hpast.escape_meas hab hM0 hδ.le) (fun _ h => h.1) ?_
  intro f _
  let d := heightAt a b σ f + δ
  have hd : 0 < d := add_pos_of_nonneg_of_pos gap_nonneg hδ
  refine (hest d hd M hM).trans (outer_mono ?_)
  filter_upwards [ae_X_zero hB.toIsPreBrownianReal] with g hg hsucc hmem
  obtain ⟨s, hs0, hguard, hstay⟩ := hsucc
  obtain ⟨_, t, hst, hprior, hfar⟩ := hmem
  obtain ⟨hσw, _, htipw, hTw⟩ := hpast.prefix_eq f g
  have hhw : heightAt a b σ (spliceAt σ f g) = heightAt a b σ f := hpast.height_eq f g a b
  rw [hσw] at hst
  rw [hhw, htipw] at hfar
  have hgt : σ f + s < t := by
    by_contra! hle
    have hu0 : 0 ≤ t - σ f := sub_nonneg.mpr hst
    have hle' : t - σ f ≤ s := by linarith
    have hval := hpast.after f hg hu0
    rw [add_sub_cancel] at hval
    have hdist : dist (X (spliceAt σ f g) t) (tip σ f) = ‖X g (t - σ f)‖ := by
      rw [hval, dist_self_add_left]
    rw [hdist] at hfar
    exact hfar.not_ge (hstay (t - σ f) ⟨hu0, hle'⟩)
  have hsubT : T f (σ f) ⊆ T (spliceAt σ f g) (σ f + s) := by
    rw [← hTw, hσw]
    exact image_mono (Icc_subset_Icc_right (le_add_of_nonneg_right hs0))
  have hguard' : guarded (gap a b (T f (σ f)) (tip σ f)) (T g s) := by
    obtain ⟨r, hr, hfence⟩ := hguard
    exact ⟨r, lt_trans (by dsimp [d, heightAt]; linarith) hr, hfence⟩
  have hmaps : MapsTo (fun z => tip σ f + z) (T g s) (T (spliceAt σ f g) (σ f + s)) := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨σ f + u, ⟨add_nonneg (hpast.1 f) hu.1, by linarith [hu.2]⟩, ?_⟩
    exact hpast.after f hg hu.1
  have hact : active a b (spliceAt σ f g) (σ f + s) :=
    activates hab (add_nonneg (hpast.1 f) hs0) hsubT hguard' hmaps
  exact hprior (σ f + s) ⟨add_nonneg (hpast.1 f) hs0, hgt.le⟩ hact

private lemma escape_zero_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a b C β M : ℝ} (hab : a < b) (hM : 2 ≤ M)
    (hest : estimate (P.prod P) C β)
    {σ : Ω → ℝ} {B : Set Ω} (hpast : Past σ B) :
    (P.prod P).real (escaped a b σ B M 0) ≤ C * M ^ (-β) * (P.prod P).real B := by
  let E (n : ℕ) := escaped a b σ B M (1 / ((n : ℝ) + 1))
  have hmono : Monotone E := by
    intro m n hmn f ⟨hfB, t, hst, hpr, hfar⟩
    refine ⟨hfB, t, hst, hpr, lt_of_le_of_lt ?_ hfar⟩
    have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hunion : escaped a b σ B M 0 = ⋃ n : ℕ, E n := by
    ext f
    simp only [mem_iUnion, E, escaped, add_zero]
    constructor
    · rintro ⟨hfB, t, hst, hpr, hfar⟩
      have hpos : 0 < (dist (X f t) (tip σ f) - M * heightAt a b σ f) / M :=
        div_pos (sub_pos.mpr hfar) (by linarith)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine ⟨n, hfB, t, hst, hpr, ?_⟩
      have h1 : M * (1 / ((n : ℝ) + 1)) < dist (X f t) (tip σ f) - M * heightAt a b σ f := by
        rwa [lt_div_iff₀ (by linarith : (0 : ℝ) < M), mul_comm] at hn
      linarith
    · rintro ⟨n, hfB, t, hst, hpr, hfar⟩
      refine ⟨hfB, t, hst, hpr, lt_of_le_of_lt ?_ hfar⟩
      have hdiv : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith [mul_le_mul_of_nonneg_left hdiv (by linarith : (0 : ℝ) ≤ M)]
  rw [hunion]
  have ht := tendsto_measure_iUnion_atTop (μ := P.prod P) hmono
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  exact le_of_tendsto ht' (Eventually.of_forall fun n =>
    escape_delta_bound hB hab hM (by positivity) hest hpast)

private lemma time_tail_bound {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {a b C β M : ℝ} (hab : a < b) (hM : 2 ≤ M)
    (hest : estimate (P.prod P) C β)
    {σ : Ω → ℝ} {B : Set Ω} (hpast : Past σ B)
    (hprior : ∀ᶠ f in ae (P.prod P), f ∈ B → ContinuousFrontFoundation.prior a b f (σ f)) :
    (P.prod P).real {f | f ∈ B ∧ ContinuousFrontFoundation.prior a b f
        (σ f + M ^ 4 * (heightAt a b σ f) ^ 2)} ≤
      (C * M ^ (-β) + 1 / (2 * M ^ 2)) * (P.prod P).real B := by
  have hsub : ∀ᵐ f ∂P.prod P,
      f ∈ {f | f ∈ B ∧ ContinuousFrontFoundation.prior a b f
        (σ f + M ^ 4 * (heightAt a b σ f) ^ 2)} →
      f ∈ escaped a b σ B M 0 ∪ slow a b σ B M := by
    filter_upwards [ae_contact hB hab, hprior] with f hcont hpr ⟨hfB, hpr2⟩
    have hnotA : ¬ active a b f (σ f) := (prior_iff (hpast.1 f)).mp (hpr hfB)
    have hnotZ : σ f ∉ timesZ a b f := fun hz => hnotA (hcont hz).2
    have hnotI : tip σ f ∉ ContinuousFrontFoundation.reach (T f (σ f)) (west a) ∩
        ContinuousFrontFoundation.reach (T f (σ f)) (bank b) :=
      fun hi => hnotZ ⟨hpast.1 f, hi⟩
    have hpos : 0 < heightAt a b σ f := gap_pos.mpr hnotI
    by_cases hle : dist (X f (σ f + M ^ 4 * (heightAt a b σ f) ^ 2)) (tip σ f) ≤
        M * heightAt a b σ f
    · exact Or.inr ⟨hfB, hpos, hle⟩
    · refine Or.inl ⟨hfB, σ f + M ^ 4 * (heightAt a b σ f) ^ 2,
        le_add_of_nonneg_right (by positivity), hpr2, ?_⟩
      simpa only [add_zero] using lt_of_not_ge hle
  calc (P.prod P).real {f | f ∈ B ∧ ContinuousFrontFoundation.prior a b f
        (σ f + M ^ 4 * (heightAt a b σ f) ^ 2)}
      ≤ (P.prod P).real (escaped a b σ B M 0 ∪ slow a b σ B M) := outer_mono hsub
    _ ≤ (P.prod P).real (escaped a b σ B M 0) + (P.prod P).real (slow a b σ B M) :=
        measureReal_union_le _ _
    _ ≤ C * M ^ (-β) * (P.prod P).real B + 1 / (2 * M ^ 2) * (P.prod P).real B := by
        exact add_le_add (escape_zero_bound hB hab hM hest hpast)
          (hpast.slow_bound hB a b (by linarith))
    _ = (C * M ^ (-β) + 1 / (2 * M ^ 2)) * (P.prod P).real B := by ring

theorem first_front_main {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) {a b : ℝ} (hab : a < b) :
    (∀ᶠ f in ae (P.prod P), firstConclusion a b f) ∧
    (0 < (P.prod P) (happens a b) →
      ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ σ : Ω → ℝ, (∀ f, 0 ≤ σ f) →
      ∀ B : Set Ω, MeasurableSet B →
      (∀ t : ℝ, 0 ≤ t → MeasurableSet {f | σ f ≤ t} ∧
        ∀ f g : Ω, Set.EqOn (X f) (X g) (Set.Icc 0 t) → σ f ≤ t → σ g ≤ t ∧ (f ∈ B ↔ g ∈ B)) →
      (∀ᶠ f in ae (P.prod P), f ∈ B → ContinuousFrontFoundation.prior a b f (σ f)) →
      ∀ M : ℝ, 2 ≤ M →
      (P.prod P).real {f | f ∈ B ∧ ∃ t : ℝ, σ f ≤ t ∧ ContinuousFrontFoundation.prior a b f t ∧
        M * heightAt a b σ f < dist (X f t) (tip σ f)} ≤ C * M ^ (-β) * (P.prod P).real B ∧
      (P.prod P).real {f | f ∈ B ∧ ContinuousFrontFoundation.prior a b f
        (σ f + M ^ 4 * (heightAt a b σ f) ^ 2)} ≤
        (C * M ^ (-β) + 1 / (2 * M ^ 2)) * (P.prod P).real B) := by
  constructor
  · filter_upwards [ae_contact hB hab] with f hf
    exact (first_iff hab).mpr hf
  · intro hpos
    obtain ⟨C, β, hC, hβ, hest⟩ := power_law hB hab hpos
    refine ⟨C, β, hC, hβ, fun σ hσ0 B hBm hpast_all hprior M hM => ?_⟩
    have hpast : Past σ B := ⟨hσ0, hBm, hpast_all⟩
    refine ⟨?_, time_tail_bound hB hab hM hest hpast hprior⟩
    have heq : {f | f ∈ B ∧ ∃ t : ℝ, σ f ≤ t ∧ ContinuousFrontFoundation.prior a b f t ∧
        M * heightAt a b σ f < dist (X f t) (tip σ f)} = escaped a b σ B M 0 := by
      ext f
      simp only [escaped, add_zero]
    rw [heq]
    exact escape_zero_bound hB hab hM hest hpast

end
end Conjectures.BrownianBuriedPoints.FirstFrontAux

theorem Conjectures.BrownianBuriedPoints.FirstFront : (by
  classical
  exact
    let F := ContinuousMap NNReal ℝ
    let Ω := F × F
    let X (f : Ω) (t : ℝ) : ℂ := (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I
    let I := Set.Icc (0:ℝ) 1
    let T (f : Ω) (u : ℝ) := X f '' Set.Icc 0 u
    let K (S : Set ℂ) := S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}
    let D (f : Ω) (u : ℝ) := connectedComponentIn (K (T f u))
    let E : Set Ω := {f | ¬IsTotallyDisconnected (K (T f 1))}
    let L := (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    ∀ P : MeasureTheory.Measure F, MeasureTheory.IsProbabilityMeasure P →
    ProbabilityTheory.IsBrownianReal (fun t (x : F) => x t) P →
    let μ := P.prod P
    let arc (S A B : Set ℂ) (n : ℕ) := ∃ γ : Fin n → ℝ → ℂ,
    (∀ i, ContinuousOn (γ i) I ∧ Set.InjOn (γ i) I ∧ Set.MapsTo (γ i) I S ∧ γ i 0 ∈ A ∧ γ i 1 ∈ B) ∧
    (∀ i j, i ≠ j → Disjoint (γ i '' I) (γ j '' I))
    let reach (S A : Set ℂ) := A ∪ {p : ℂ | ∀ r : ℝ, 0 < r → ∀ n : ℕ, arc S A (Metric.closedBall p r) n}
    ∀ a b : ℝ, a < b → (∀ᶠ f in MeasureTheory.ae μ,
    let U := {p : ℂ | p.re ≤ a}
    let V := {p : ℂ | b ≤ p.re}
    let R := {t : ℝ | 0 ≤ t ∧ ∀ n : ℕ, arc (T f t) U V n}
    let Z := {t : ℝ | 0 ≤ t ∧ X f t ∈ (reach (T f t) U ∩ reach (T f t) V)}
    Z ⊆ R ∧ (R.Nonempty → IsLeast R (sInf R) ∧ IsLeast Z (sInf R) ∧
    ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ t < sInf R ∧ arc (T f t) U V n)
    ) ∧
    (let A (f : Ω) (t : ℝ) := ∀ n : ℕ, arc (T f t) {p | p.re ≤ a} {p | b ≤ p.re} n
    let prior (f : Ω) (t : ℝ) := ∀ u ∈ Set.Icc (0:ℝ) t, ¬A f u
    0 < μ {f | ∃ t : ℝ, 0 ≤ t ∧ A f t} →
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ ∀ σ : Ω → ℝ, (∀ f, 0 ≤ σ f) →
    ∀ B : Set Ω, MeasurableSet B →
    (∀ t : ℝ, 0 ≤ t → MeasurableSet {f | σ f ≤ t} ∧
    ∀ f g : Ω, Set.EqOn (X f) (X g) (Set.Icc 0 t) → σ f ≤ t → σ g ≤ t ∧ (f ∈ B ↔ g ∈ B)) →
    (∀ᶠ f in MeasureTheory.ae μ, f ∈ B → prior f (σ f)) →
    let x (f : Ω) := X f (σ f)
    let h (f : Ω) := max (Metric.infDist (x f) (reach (T f (σ f)) {z | z.re ≤ a})) (Metric.infDist (x f) (reach (T f (σ f)) {z | b ≤ z.re}))
    ∀ M : ℝ, 2 ≤ M →
    μ.real {f | f ∈ B ∧ ∃ t : ℝ, σ f ≤ t ∧ prior f t ∧ M*h f < dist (X f t) (x f)} ≤ C*M^(-β)*μ.real B ∧
    μ.real {f | f ∈ B ∧ prior f (σ f + M^4*(h f)^2)} ≤ (C*M^(-β)+1/(2*M^2))*μ.real B)) := by
  dsimp only
  intro P hP hB a b hab
  exact @Conjectures.BrownianBuriedPoints.FirstFrontAux.first_front_main P hP hB a b hab
