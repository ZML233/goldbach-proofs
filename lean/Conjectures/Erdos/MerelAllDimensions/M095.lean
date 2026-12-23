import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M093
import Conjectures.Erdos.MerelAllDimensions.M094

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Elimination.ComplexPoints.SmallBall
section
open Metric MvPolynomial Set ComplexConjugate
variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {σ : GrowthScale} {s : ℕ}
section
variable {k : Type} [CommRing k] [Algebra k ℂ] {h : MvPolynomial ι k} {c z : ι → ℂ}
theorem Size.IsSignedMonomialSum.norm_aeval_le {N d : ℕ}
    (small : IsSignedMonomialSum (C '' ∅ ∪ range X) N d h) {R : ℝ} (one_le : 1 ≤ R)
    (c_le : ‖c‖ ≤ R) : ‖aeval c h‖ ≤ N * R ^ d :=
  have value : IsSignedMonomialSum (range c) N d (aeval c h) :=
    small.map_of_degree_one _ (by simp [of_mem])
  value.seminorm_le_mul_pow (NormedField.toAbsoluteValue ℂ) (by simp) one_le
    (forall_mem_range.2 fun i ↦ (norm_le_pi_norm c i).trans c_le)
theorem Size.exhaustion_le_of_mem_closedBall (small : h ∈ smallPolysOver (σ s) ∅ ι)
    (ne : aeval c h ≠ 0) (le : h.exhaustion c ≤ 2 ^ σ s)
    (hz : z ∈ closedBall c (2 ^ σ (s + 4))⁻¹) : aeval z h ≠ 0 ∧ h.exhaustion z ≤ 2 * 2 ^ σ s := by
  have growth (ζ : ι → ℂ) (ζ_le : ‖ζ‖ ≤ 2 ^ σ s) : ‖aeval ζ h‖ ≤ (2 ^ σ s) ^ (σ s + 1) := by
    simpa [pow_succ'] using small.norm_aeval_le (by bound) ζ_le
  have radius : (2 ^ σ (s + 4) : ℝ)⁻¹ < ((2 ^ σ s) ^ (σ s + 1 + 3))⁻¹ := by
    gcongr
    exact_mod_cast (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_two_pow); (with_reducible apply GrowthScale.pow_le_two_pow); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)) : (2 ^ σ s) ^ (σ s + 1 + 3) + 1 ≤ 2 ^ σ (s + 4))
  exact exhaustion_le_two_mul ne le growth (closedBall_subset_ball radius hz)
end
theorem Size.sum_norm_sq_lt_of_orthogonal {x : ι → 𝕜} (card : Fintype.card ι ≤ σ.dim s)
    (orthogonal : ∀ a ∈ relationTangentSpace (σ (s + 6)) x, ∑ i, inner ℝ (x i) (a i) = 0) :
    ∑ i, ‖x i‖ ^ 2 < 2 ^ σ (s + 21) := by
  let P : MvPolynomial (ι ⊕ ι) 𝕜 := ∑ i, X (.inl i) * X (.inr i)
  suffices root : eval (Sum.elim x (conj ∘ x)) P ∈ smallPolyRoots (σ (s + 19)) ∅ by
    simpa [P, RCLike.mul_conj, sq] using
      (RCLike.re_le_norm _).trans_lt (norm_lt_two_pow_of_mem_smallPolyRoots root)
  refine eval_mem_smallPolyRoots_of_critical (s := s + 5) (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; refine mem_smallPolyValues_of_mem ?_; simp [*]))) fun v tangent => ?_
  let a := v ∘ .inl
  let b := v ∘ .inr
  have hermitian {u} (hu : u ∈ relationTangentSpace (σ (s + 6)) x) : ∑ i, u i * conj (x i) = 0 :=
    RCLike.ext (by simpa [real_inner_eq_re_inner 𝕜] using orthogonal u hu) <| by
      simpa [real_inner_eq_re_inner 𝕜, mul_assoc, RCLike.I_mul_re, -RCLike.mul_re, -RCLike.mul_im]
        using orthogonal _ (Submodule.smul_mem _ RCLike.I hu)
  have a_tangent : a ∈ relationTangentSpace (σ (s + 6)) x :=
    comp_mem_relationTangentSpace tangent .inl
  have b_tangent : conj ∘ b ∈ relationTangentSpace (σ (s + 6)) x :=
    (map_mem_relationTangentSpace (starRingEnd 𝕜) (S := ∅)).1 <| by
      simpa [Function.comp_def, b] using comp_mem_relationTangentSpace tangent .inr
  simpa [P, derivAlong_mul, Finset.sum_add_distrib, a, b, mul_comm] using
    (have eqStep1 := hermitian a_tangent; have eqStep2 := hermitian b_tangent; congr(($eqStep1) + conj ($eqStep2)))
theorem Size.smoothExhaustion_lt_of_critical {h : MvPolynomial ι 𝕜} {ξ : ι → 𝕜}
    (small : h ∈ smallPolysOver (σ s) ∅ ι) (card : Fintype.card ι ≤ σ.dim s) (ne : eval ξ h ≠ 0)
    (critical : HasFDerivAt h.smoothExhaustion (0 : _ →L[ℝ] ℝ) ξ) :
    h.smoothExhaustion ξ < 2 ^ σ (s + 22) := by
  let x (z : ι → 𝕜) (o : Option ι) : 𝕜 := o.elim (eval z h)⁻¹ z
  have length (z) : h.smoothExhaustion z = ∑ o, ‖x z o‖ ^ 2 := by simp [smoothExhaustion, x]
  let P : MvPolynomial (Option ι) 𝕜 := X none * rename some h - 1
  have orthogonal (a) (tangent : a ∈ relationTangentSpace (σ (s + 7)) (x ξ)) :
      ∑ o, inner ℝ (x ξ o) (a o) = 0 := by
    let v := a ∘ some
    have kept : a none * eval ξ h + (eval ξ h)⁻¹ * derivAlong ξ v h = 0 := by
      simpa [P, derivAlong_mul, derivAlong_rename, eval_rename, x, Function.comp_def] using!
        tangent P (by (focus have := (rename_mem_smallPolysOver small some); open Size in ((try unfold smallPolysOver at *); (with_reducible apply sub_mem_smallPolyValues); (with_reducible apply mul_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact one_mem_smallPolyValues))))
          (by simp [P, eval_rename, x, Function.comp_def, ne])
    have slope : a none = -derivAlong ξ v h / eval ξ h ^ 2 := by grind
    have along : HasLineDerivAt ℝ (eval · h) (derivAlong ξ v h) ξ v := by
      simpa using ((h.hasFDerivAt_aeval ξ).restrictScalars ℝ).hasLineDerivAt v
    have velocity : ∀ o, HasLineDerivAt ℝ (x · o) (a o) ξ v
      | none => by simpa [slope, x] using! along.fun_inv (by simpa using ne)
      | some i => (hasFDerivAt_apply (𝕜 := ℝ) i ξ).hasLineDerivAt v
    have derivative : HasLineDerivAt ℝ h.smoothExhaustion (2 * ∑ o, inner ℝ (x ξ o) (a o)) ξ v := by
      simpa [HasLineDerivAt, length, Finset.mul_sum, -Fintype.sum_option] using
        HasDerivAt.fun_sum (u := .univ) fun o _ => (velocity o).norm_sq
    simpa [-Fintype.sum_option] using derivative.unique (critical.hasLineDerivAt v)
  exact (length ξ).trans_lt (sum_norm_sq_lt_of_orthogonal (s := s + 1) (by (focus open Size in ((try unfold smallPolysOver at *); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega)))) orthogonal)
theorem Size.exists_closedBall_subset_connectedComponentIn {h : MvPolynomial ι ℝ}
    (small : h ∈ smallPolysOver (σ s) ∅ ι) (card : Fintype.card ι ≤ σ.dim s) {t : ι → ℝ}
    (ne : eval t h ≠ 0) :
    ∃ x, ‖x‖ ≤ 2 ^ σ (s + 22) ∧
      closedBall x (2 ^ σ (s + 28))⁻¹ ⊆ connectedComponentIn {y | eval y h ≠ 0} t := by
  obtain ⟨x, mem, low : h.smoothExhaustion x ≤ 2 ^ σ (s + 22)⟩ :=
    h.contDiffOn_smoothExhaustion.exists_mem_connectedComponentIn h.isOpen_eval_ne_zero
      (fun _ => smoothExhaustion_lt_of_critical small card)
      h.isCompact_smoothExhaustion_le ne
  obtain ⟨inv_le, norm_le⟩ := norm_le_of_smoothExhaustion_le (by bound) low
  let j (y : ι → ℝ) (i) := Complex.ofRealAm (y i)
  have isometry : Isometry j := Complex.isometry_ofReal.postcomp_pi
  have value (y) : aeval (j y) h = eval y h := (comp_aeval_apply y Complex.ofRealAm h).symm
  have off : aeval (j x) h ≠ 0 := by simpa [value] using connectedComponentIn_subset _ _ mem
  have bounded : h.exhaustion (j x) ≤ 2 ^ σ (s + 24) := by
    grw [exhaustion, value, Complex.norm_real, isometry.norm_map_of_map_zero rfl, inv_le, norm_le]
    exact_mod_cast (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_two_pow); (with_reducible apply GrowthScale.add_le_two_pow); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)))))
  have ball_subset : closedBall x (2 ^ σ (s + 28))⁻¹ ⊆ {y | eval y h ≠ 0} := fun y hy => by
    have off_y : aeval (j y) h ≠ 0 := (exhaustion_le_of_mem_closedBall (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) off bounded
      (isometry.mapsTo_closedBall _ _ hy)).1
    simpa [value] using off_y
  refine ⟨x, norm_le, ?_⟩
  rw [connectedComponentIn_eq mem]
  exact (convex_closedBall _ _).isPreconnected.subset_connectedComponentIn (by simp) ball_subset
end

-- Lib.Elimination.Specialization.Moved
section
open Set Topology Filter MvPolynomial
theorem AnalyticAt.sumElim {E α β : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype α]
    [Fintype β] {f : E → α → ℂ} {f' : E → β → ℂ} {t} (hf : AnalyticAt ℂ f t)
    (hf' : AnalyticAt ℂ f' t) : AnalyticAt ℂ (fun x ↦ Sum.elim (f x) (f' x)) t :=
  .pi (Sum.rec (analyticAt_pi_iff.1 hf) (analyticAt_pi_iff.1 hf'))
section
namespace Size
end Size
open Size
variable {μ ι κ : Type} [Fintype μ] [Fintype ι] [Fintype κ] {τ : GrowthScale} {u g g' : ℕ}
  {S : Set ℂ} {a : μ → ℂ} {x : ι → ℂ} {γ : ℂ → μ → ℂ} {i : μ}
theorem Size.dense_not_hasSmallRelation (finite : S.Finite) (g : ℕ) :
    Dense {x : κ → ℂ | ¬ HasSmallRelation g S x} := by
  obtain ⟨Q, ne, -, vanishes⟩ := exists_common_equation_of_hasSmallRelation (τ := κ) finite le_rfl g
  refine (dense_eval_ne_zero ne).mono ?_
  exact fun x off relation ↦ off (vanishes ℂ x (by simpa))
omit [Fintype μ] [Fintype κ] in
theorem Size.SameSmallRelations.elim_mem_spread {b} (alike : SameSmallRelations g (pairs a b))
    {c : κ → ℂ}
    (free : ¬ HasSmallRelation g (range a) c) (q) : Sum.elim b q ∈ spread g {Sum.elim a c} := by
  intro P ⟨size, root⟩
  let Q : MvPolynomial κ (ℂ × ℂ) := aeval (Sum.elim (fun j ↦ C (a j, b j)) X) P
  have small : Q ∈ smallPolysOver g (pairs a b) κ := by
    simpa [smallPolysOver, pairs, ← range_comp'] using!
      size.aeval_mem (Sum.elim (fun j ↦ C (a j, b j)) X)
  have value (φ : ℂ × ℂ →+* ℂ) (y) :
      eval y (map φ Q) = aeval (Sum.elim (fun j ↦ φ (a j, b j)) y) P := by
    rw [RingHom.map_aeval, RingHom.map_aeval]
    congr 2 with (j | j) <;> simp
  have over_a : map (.fst ℂ ℂ) Q = 0 := by_contra fun ne ↦ free
    ⟨_, by simpa using (image_map_smallPolysOver (.fst ℂ ℂ)).le ⟨Q, small, rfl⟩, ne,
      (value ..).trans (root _ rfl)⟩
  have over_b : map (.snd ℂ ℂ) Q = 0 := (alike.map_eq_zero_iff small).1 over_a
  simpa [over_b] using (value (.snd ℂ ℂ) q).symm
open FunctionField in
theorem FunctionField.Specialization.IsGenericUpTo.exists_sameSmallRelations {K : Type}
    [Field K] {z : Specialization K ℂ} {y : ι → K} {e : μ → ι}
    (tame : z.IsGenericUpTo (τ (u + 22)) (range (y ∘ e))) (card : Fintype.card ι ≤ τ.dim u) :
    ∃ y', y' ∘ e = z ∘ y ∘ e ∧ SameSmallRelations (τ u) (pairs y y') := by
  set B := range (y ∘ e)
  obtain ⟨L, _, -, _, w, family, same⟩ := exists_isSmallFamily_aeval_eq_zero_iff card B y
  have over_B : SameSmallRelations (τ u) (graphOn (algebraMap K L) B ∪ pairs y w) :=
    (sameSmallRelations_image_union_pairs_iff (.id _) _).2 same
  have alike : SameSmallRelations (τ u) (pairs y w) := over_B.mono le_rfl subset_union_right
  have constant (j) : w (e j) = algebraMap K L (y (e j)) :=
    (over_B.eq_iff_eq (.inr ⟨e j, rfl⟩) (.inl ⟨_, ⟨j, rfl⟩, rfl⟩)).1 rfl
  obtain ⟨n, T, free : AlgebraicIndependent K T, -,
    small : range w ⊆ smallPolyRoots (τ (u + 10)) (algebraMap K L '' B ∪ range T)⟩ :=
    family.exists_parameters
  obtain ⟨c, general⟩ : ∃ c, ¬ HasSmallRelation (τ (u + 21)) (algebraMap ℂ ℂ '' (z '' B)) c :=
    (dense_not_hasSmallRelation (κ := Fin n) (toFinite _) _).nonempty
  obtain ⟨π, above : π.LiesOver z, -, on_T : π.IsGenericUpTo _ (algebraMap K L '' B ∪ range T)⟩ :=
    tame.exists_liesOver_of_not_hasSmallRelation free general
  have on_w : π.IsGenericUpTo (τ (u + 10)) (algebraMap K L '' B ∪ range T ∪ range w) :=
    on_T.union (finite_range w) (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible refine (Set.ncard_range_le_card _).trans ?_); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) small
  let y' := π ∘ w
  have values : SameSmallRelations (τ u) (pairs w y') :=
    on_w.sameSmallRelations_pairs subset_union_right
  have extends_z (j) : y' (e j) = z (y (e j)) := calc
    _ = π (algebraMap K L (y (e j))) := congrArg _ (constant j)
    _ = _ := (above _ (tame.subset ⟨j, rfl⟩)).2
  simp only [sameSmallRelations_pairs_iff_aeval_eq_zero] at alike values ⊢
  exact ⟨y', funext extends_z, fun P size ↦ (alike P size).trans (values P size)⟩
variable (g S a γ) in
structure Size.IsArc : Prop where
  analyticAt : AnalyticAt ℂ γ 0
  zero : γ 0 = a
  keeps : ∀ᶠ s in 𝓝 0, SameSmallRelations g (graphOn id S ∪ pairs a (γ s))
namespace Size.IsArc
variable (arc : IsArc g S a γ)
include arc
theorem tendsto : Tendsto γ (𝓝 0) (𝓝 a) := arc.zero ▸ arc.analyticAt.continuousAt
theorem mono (le : g' ≤ g) : IsArc g' S a γ :=
  ⟨arc.analyticAt, arc.zero, arc.keeps.mono fun _ alike ↦ alike.mono le subset_rfl⟩
theorem eventually_sameSmallRelations : ∀ᶠ s in 𝓝 0, SameSmallRelations g (pairs a (γ s)) :=
  arc.keeps.mono fun _ alike ↦ alike.mono le_rfl subset_union_right
theorem tendsto_nhdsWithin_spread : Tendsto γ (𝓝 0) (𝓝[spread g {a}] a) :=
  tendsto_nhdsWithin_iff.2 ⟨arc.tendsto, arc.eventually_sameSmallRelations.mono fun _ alike ↦
    (alike.mem_spread_iff le_rfl).1 (subset_spread rfl)⟩
theorem tendsto_sumElim {c : κ → ℂ} (free : ¬ HasSmallRelation g (range a) c) :
    Tendsto (fun p : ℂ × _ ↦ Sum.elim (γ p.1) p.2) (𝓝 (0, c))
      (𝓝[spread g {Sum.elim a c}] Sum.elim a c) :=
  have analytic := (arc.analyticAt.comp_of_eq analyticAt_fst rfl).sumElim analyticAt_snd
  tendsto_nhdsWithin_iff.2 ⟨arc.zero ▸ analytic.continuousAt,
    (continuousAt_fst.eventually arc.eventually_sameSmallRelations).mono
      fun p alike ↦ alike.elim_mem_spread free p.2⟩
theorem eventually_eq_of_countable {Z : Set ℂ} (countable : Z.Countable)
    (mem : ∀ᶠ s in 𝓝 0, γ s i ∈ Z) : ∀ᶠ s in 𝓝 0, γ s i = a i := by
  obtain rests | opens :=
    (analyticAt_pi_iff.1 arc.analyticAt i).eventually_constant_or_nhds_le_map_nhds
  · rwa [arc.zero] at rests
  · simpa using (countable.dense_compl ℝ).inter_nhds_nonempty (opens mem)
theorem eventually_eq : ∀ᶠ s in 𝓝 0, ∀ i, a i ∈ smallPolyRoots g ∅ → γ s i = a i := by
  refine eventually_all.2 fun i ↦ eventually_imp_distrib_left.2 fun small ↦ ?_
  refine arc.eventually_eq_of_countable (finite_smallPolyRoots (g := g) finite_empty).countable
    (arc.keeps.mono fun s alike ↦ ?_)
  exact alike.mem_smallPolyRoots (.inr ⟨i, rfl⟩) (by simp) small
end Size.IsArc
theorem Size.mem_smallPolyRoots_of_forall_isArc (hS : S.Finite) (card : Fintype.card μ ≤ τ.dim u)
    (rigid : ∀ γ, IsArc (τ u) S a γ → ∀ᶠ s in 𝓝 0, γ s i = a i) :
    a i ∈ smallPolyRoots (τ (u + 8)) S := by
  let k := Subfield.closure (S ∪ range a)
  have : Countable k := Subfield.countable_closure (hS.countable.union (countable_range a))
  let c (j) : k := ⟨a j, Subfield.subset_closure (.inr ⟨j, rfl⟩)⟩
  obtain ⟨T, image⟩ : ∃ T, algebraMap k ℂ '' T = S :=
    subset_range_iff_exists_image_eq.1 fun z hz ↦ ⟨⟨z, Subfield.subset_closure (.inl hz)⟩, rfl⟩
  suffices c i ∈ smallPolyRoots (τ (u + 8)) T by
    rwa [← map_mem_smallPolyRoots_iff (algebraMap k ℂ).injective, image] at this
  refine mem_smallPolyRoots_of_forall_isAlgebraic card fun Ω _ _ w solves below ↦ ?_
  suffices w i = algebraMap k Ω (c i) from this ▸ isAlgebraic_algebraMap (c i)
  by_contra moves
  obtain ⟨γ, analytic, start : γ 0 = a, same⟩ :=
    below.exists_analyticAt (ne_of_apply_ne (· i) moves)
  have keeps (P) (hP : P ∈ smallPolysOver (τ u) S μ) :
      ∀ᶠ s in 𝓝 0, eval a P = 0 ↔ eval (γ s) P = 0 := by
    by_cases root : eval a P = 0
    · rw [← image, ← image_map_smallPolysOver] at hP
      obtain ⟨Q, hQ, rfl⟩ := hP
      have zero : eval c Q = 0 := Subtype.ext ((map_eval (algebraMap k ℂ) c Q).trans root)
      simpa only [root, true_iff, eval_map] using! (same Q).1 (solves Q hQ zero)
    · have limit : Tendsto γ (𝓝 0) (𝓝 a) := start ▸ analytic.continuousAt
      simpa [root] using limit.eventually (P.continuous_eval.continuousAt.eventually_ne root)
  have arc : IsArc (τ u) S a γ := ⟨analytic, start,
    ((finite_smallPolysOver hS).eventually_all.2 keeps).mono
      fun _ ↦ sameSmallRelations_graph_id_union_pairs_iff.2⟩
  have rests : ∀ᶠ s in 𝓝 0, γ s i = algebraMap k ℂ (c i) := rigid γ arc
  simpa [sub_eq_zero, moves, rests] using (same (X i - C (c i)) :)
theorem Size.UnramifiedOver.eventually_mem_smallPolyRoots {C : Set (ι → ℂ)} {e : μ → ι}
    (unramified : UnramifiedOver (τ u) C e x) (card : Fintype.card ι ≤ τ.dim u) :
    ∀ᶠ y in 𝓝 x, y ∈ spread (τ u) C → ∀ i, y i ∈ smallPolyRoots (τ (u + 8)) (range (y ∘ e)) := by
  obtain ⟨N, hN, injOn⟩ := unramified.exists_injOn
  filter_upwards [eventually_mem_nhds_iff.2 hN] with y hN hy i
  refine mem_smallPolyRoots_of_forall_isArc (finite_range _) card fun γ arc ↦ ?_
  filter_upwards
    [arc.tendsto hN, arc.keeps, arc.eventually_sameSmallRelations] with s near keeps alike
  have solves : γ s ∈ spread (τ u) C := (alike.mem_spread_iff le_rfl).1 hy
  have fixed : γ s ∘ e = y ∘ e :=
    funext fun j ↦ (keeps.eq_iff_eq (.inr ⟨e j, rfl⟩) (.inl ⟨_, ⟨j, rfl⟩, rfl⟩)).1 rfl
  rw [injOn ⟨near, solves⟩ ⟨mem_of_mem_nhds hN, hy⟩ fixed]
open Ultrafilter Ultraproduct FunctionField
omit [Fintype μ] in
theorem Size.isGenericUpTo_limit {𝒰 : Ultrafilter (μ → ℂ)} (converges : ↑𝒰 ≤ 𝓝[spread g {a}] a) {c}
    (hc : c = 𝒰.classOf ∘ fun j b ↦ b j) :
    𝒰.limit.toSpecialization ∘ c = a ∧ 𝒰.limit.toSpecialization.IsGenericUpTo g (range c) := by
  obtain ⟨finite, value⟩ : (∀ j, c j ∈ 𝒰.limit.ring) ∧ 𝒰.limit.toSpecialization ∘ c = a :=
    hc ▸ tendsto_pi_iff_limit.1 (converges.trans nhdsWithin_le_nhds)
  refine ⟨value, 𝒰.limit.isGenericUpTo fun _ mem zero ↦ ?_⟩
  obtain ⟨P, size, rfl⟩ := mem_smallPolyValues_range.1 mem
  rw [𝒰.limit.toSpecialization_aeval finite, value] at zero
  rw [hc, ← RingHom.map_aeval, classOf_eq_zero_iff]
  filter_upwards [converges self_mem_nhdsWithin] with b solves
  exact ((Pi.evalRingHom (fun _ ↦ ℂ) b).map_aeval _ P).trans (solves P ⟨size, by simpa⟩)
variable {C : Set (ι → ℂ)} {e : μ → ι} {J : κ → ι} (card : Fintype.card ι ≤ τ.dim u)
include card
variable (e) in
theorem Size.eventually_exists_sameSmallRelations : ∀ᶠ b in 𝓝[spread (τ (u + 22)) {a}] a,
    ∀ z, z ∘ e = b → ∃ w, w ∘ e = a ∧ SameSmallRelations (τ u) (pairs z w) := by
  refine mem_iff_ultrafilter.2 fun 𝒰 converges ↦ eventually_forall_iff_forall_pi_eventually.2
    fun z ↦ eventually_imp.2 fun above : ∀ᶠ b in 𝒰, z b ∘ e = b ↦ ?_
  show ∀ᶠ b in 𝒰, ∃ w, w ∘ e = a ∧ SameSmallRelations (τ u) (pairs (z b) w)
  let y := 𝒰.classOf ∘ fun i b ↦ z b i
  obtain ⟨value, generic⟩ :=
    isGenericUpTo_limit converges (c := y ∘ e) (classOf_comp_eq_iff.2 above)
  obtain ⟨w, lies, alike : SameSmallRelations (τ u) (pairs y w)⟩ :=
    generic.exists_sameSmallRelations card
  filter_upwards
    [sameSmallRelations_classOf_iff.1 alike] with b same using ⟨w, lies.trans value, same⟩
theorem Size.eventually_exists_near_sameSmallRelations
    (root : ∀ i, x i ∈ smallPolyRoots (τ u) (range (x ∘ e)))
    {N} (hN : N ∈ 𝓝 x) : ∀ᶠ b in 𝓝[spread (τ (u + 11)) {x ∘ e}] (x ∘ e),
      ∃ z ∈ N, SameSmallRelations (τ u) (pairs z x) ∧ z ∘ e = b := by
  refine mem_iff_ultrafilter.2 fun 𝒰 converges ↦ ?_
  let π := 𝒰.limit.toSpecialization
  let c := 𝒰.classOf ∘ fun j b ↦ b j
  obtain ⟨base : π ∘ c = x ∘ e, on_base⟩ := isGenericUpTo_limit converges (c := c) rfl
  obtain ⟨z, above : z ∘ e = c, value : π ∘ z = x, small : ∀ i,
      z i ∈ smallPolyRoots (τ u) (range c)⟩ :=
    on_base.exists_point_comp_eq le_rfl base (by rwa [← range_comp, base])
  have generic : π.IsGenericUpTo (τ (u + 1)) (range c ∪ range z) :=
    on_base.union (finite_range z) (by (focus (with_reducible refine (Set.ncard_range_le_card _).trans ?_); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
      (subset_smallPolyRoots_of_le (range_subset_iff.2 small) le_self_add)
  have alike : SameSmallRelations (τ u) (pairs z x) :=
    value ▸ generic.sameSmallRelations_pairs subset_union_right
  obtain ⟨y, rfl : 𝒰.classOf ∘ y = z⟩ := (classOf_surjective 𝒰).comp_left z
  have tends : Tendsto (fun b i ↦ y i b) 𝒰 (𝓝 x) :=
    tendsto_pi_iff_limit.2 ⟨fun _ ↦ generic.subset (by simp), value⟩
  filter_upwards [tends hN, sameSmallRelations_classOf_iff.1 alike, classOf_comp_eq_iff.1 above]
    with b near alike above using ⟨_, near, alike, above⟩
theorem Size.IsArc.exists_analyticAt_mem_spread (arc : IsArc (τ (u + 19)) ∅ a γ)
    (const : ∀ z ∈ C, z ∘ e = a) (hx : x ∈ C) (unramified : UnramifiedOver (τ u) C (Sum.elim e J) x)
    (onto : 𝓝 (x ∘ J) ≤ map (· ∘ J) (𝓝[C] x)) :
    ∃ ψ, AnalyticAt ℂ ψ (0, x ∘ J) ∧ ψ (0, x ∘ J) = x ∧
      ∀ᶠ p in 𝓝 (0, x ∘ J), ψ p ∈ spread (τ u) C ∧ ψ p ∘ e = γ p.1 ∧ ψ p ∘ J = p.2 := by
  let w (p : ℂ × (κ → ℂ)) := Sum.elim (γ p.1) p.2
  have analytic : AnalyticAt ℂ w (0, x ∘ J) :=
    (arc.analyticAt.comp_of_eq analyticAt_fst rfl).sumElim analyticAt_snd
  have general : ∃ᶠ y in 𝓝[C] x, ¬ HasSmallRelation (τ (u + 19)) (range a) (y ∘ J) :=
    (mem_closure_iff_frequently.1 (dense_not_hasSmallRelation (finite_range a) _ _)).filter_mono
      onto
  have often : ∃ᶠ q in 𝓝 ((0, x ∘ J), x),
      SolvableNear (equationMap (τ u) C (Sum.elim e J)) (0, w ·) q.1 q.2 := by
    have limit : Continuous fun y : ι → ℂ ↦ (((0 : ℂ), y ∘ J), y) :=
      (continuous_const.prodMk (Pi.continuous_precomp J)).prodMk continuous_id
    refine (limit.tendsto x).frequently ((frequently_nhdsWithin_iff.1 general).mp ?_)
    filter_upwards [unramified.eventually_mem_smallPolyRoots card] with y small
    rintro ⟨free, hy⟩
    obtain rfl := const y hy
    let b := y ∘ Sum.elim e J
    have follows : Tendsto w (𝓝 (0, y ∘ J)) (𝓝[spread (τ (u + 19)) {b}] b) := by
      simpa only [b, Sum.comp_elim] using arc.tendsto_sumElim free
    refine le_map fun N hN ↦ mem_map.2 ?_
    have moves : ∀ᶠ p in 𝓝 (0, y ∘ J),
        ∃ z ∈ N, SameSmallRelations (τ (u + 8)) (pairs z y) ∧ z ∘ Sum.elim e J = w p :=
      follows (eventually_exists_near_sameSmallRelations (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (small (subset_spread hy)) hN)
    filter_upwards [moves] with p ⟨z, close, alike, above⟩
    have on_Z : z ∈ spread (τ u) C := (alike.mem_spread_iff (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))).2 (subset_spread hy)
    exact ⟨z, close, equationMap_eq.2 ⟨on_Z, above⟩⟩
  have base : equationMap (τ u) C (Sum.elim e J) x = (0, w (0, x ∘ J)) :=
    equationMap_eq.2 ⟨subset_spread hx, by simp [w, arc.zero, Sum.comp_elim, const x hx]⟩
  obtain ⟨ψ, hψ, through, solves⟩ := analyticAt_equationMap.exists_lift unramified.injective_fderiv
    (analyticAt_const.prod analytic) base often
  refine ⟨ψ, hψ, through, solves.mono fun p eq ↦ ?_⟩
  simpa only [w, Sum.comp_elim, Sum.elim_eq_iff] using equationMap_eq.1 eq
end
end

-- Lib.Elimination.ComplexPoints.Discriminant
section
open Set MvPolynomial IntermediateField FunctionField Topology Ramification
open scoped IntermediateField.algebraAdjoinAdjoin
section
namespace Size
end Size
open Size
variable {k σ ι : Type} [Field k] [Algebra k ℂ] {t : σ → ℂ} {h : MvPolynomial σ ℤ} {a : ℂ}
section Discriminant
variable {g : ι → ℂ} {N : ℕ} {A : Set ℂ}
structure Size.IsDiscriminant (t : σ → ℂ) (g : ι → ℂ) (h : MvPolynomial σ ℤ) (N : ℕ) : Prop where
  polySizeLE : PolySizeLE N h
  ne : aeval t h ≠ 0
  mul (i : ι) : IsIntegralOfGrowth N N t (aeval t h * g i)
  mul_inv (i : ι) : IsIntegralOfGrowth N N t (aeval t h * (g i)⁻¹)
  sub (i j : ι) (τ : ℂ ≃+* ℂ) : (∀ a ∈ range t, τ a = a) →
    IsIntegralOfGrowth N N t (aeval t h * (τ (g i) - g j)⁻¹)
theorem Size.IsDiscriminant.pow_mul (disc : IsDiscriminant t g h N) {e n : ℕ}
    (growth : IsIntegralOfGrowth e n g a) :
    IsIntegralOfGrowth (e + n * N) (n * N) t (aeval t h ^ n * a) := by
  set v := aeval t h
  have scaled : IntegrallyDominates e n (fun o : Option ι ↦ v * o.elim 1 g) (v ^ n * a) :=
    growth.pow_mul_map (.id ℂ) v
  have cone : ∀ o : Option ι, IsIntegralOfGrowth N N t (v * o.elim 1 g)
    | none => .of_mem_smallPolyValues
      (mem_smallPolyValues_range.2 ⟨_, disc.polySizeLE, (mul_one v).symm⟩)
    | some i => disc.mul i
  exact scaled.trans cone
theorem Size.exists_isDiscriminant [Fintype ι] {τ : GrowthScale} {r : ℕ} (card_le : Fintype.card ι ≤ τ r)
    (small : ∀ i, g i ∈ smallPolyRoots (τ r) (range t)) :
    ∃ h, IsDiscriminant t g h (τ (r + 20)) := by
  classical
  obtain ⟨P, P_small, P_ne, P_root⟩ := exists_forall_isRoot_of_mem_smallPolyRoots (I := .univ)
    (fun i _ ↦ small i) (GrowthScale.mul_le card_le le_rfl)
  let R := P.roots.toFinset
  have conjugate (i) (ρ : ℂ ≃+* ℂ) (fixes : ∀ a ∈ range t, ρ a = a) : ρ (g i) ∈ R := by
    have invariant : P.map ρ = P := by
      ext n
      simpa using smallPolyValues_subset_subring (B := (ρ : ℂ →+* ℂ).eqLocus (.id ℂ)) fixes
        (polynomial_coeff_mem_smallPolyValues P_small n)
    have root : P.IsRoot (ρ (g i)) := invariant ▸ (P_root i (by simp)).map (f := (ρ : ℂ →+* ℂ))
    simp [R, P_ne, root.eq_zero]
  have R_card : R.card ≤ τ (r + 1) := by
    grw [Multiset.toFinset_card_le, P.card_roots', natDegree_le_of_mem_smallPolyValues P_small]
  have R_small (a : R) : ↑a ∈ smallPolyRoots (τ (r + 1)) (range t) :=
    ⟨P, P_small, Polynomial.mem_roots'.1 (Multiset.mem_toFinset.1 a.2)⟩
  let x : ι ⊕ ι ⊕ R × ι → ℂ
    | .inl i => g i
    | .inr (.inl i) => (g i)⁻¹
    | .inr (.inr (a, j)) => (a - g j)⁻¹
  have roots : ∀ o ∈ Finset.univ, x o ∈ smallPolyRoots (τ (r + 13)) (range t)
    | .inl i, _ => by (focus have := (small i); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    | .inr (.inl i), _ => by (focus have := (inv_mem_smallPolyRoots (small i)); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    | .inr (.inr (a, j)), _ => inv_mem_smallPolyRoots <|
      sub_mem_smallPolyRoots (R_small a) (mem_smallPolyRoots_of_le (small j) r.le_succ)
  obtain ⟨h, h_small, ne, clears⟩ :=
    exists_isIntegralOfGrowth_aeval_mul (d := τ (r + 14)) roots (by (focus (with_reducible apply GrowthScale.mul_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  have growth (o) : IsIntegralOfGrowth (τ (r + 20)) (τ (r + 20)) t (aeval t h * x o) :=
    (clears o (by simp)).mono (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)) (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  exact ⟨h,
    { polySizeLE := h_small.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
      ne
      mul i := growth (.inl i)
      mul_inv i := growth (.inr (.inl i))
      sub i j ρ fixes := growth (.inr (.inr (⟨_, conjugate i ρ fixes⟩, j))) }⟩
variable (disc : IsDiscriminant t g h N) (hA : coordinatesOff t h ⊆ A)
include disc hA
theorem Size.IsDiscriminant.mem_integralOver (growth : IsIntegralOfGrowth N N t (aeval t h * a)) :
    a ∈ integralOver ℤ A := by
  obtain ⟨inv_mem, coords⟩ : (aeval t h)⁻¹ ∈ integralOver ℤ A ∧ range t ⊆ integralOver ℤ A :=
    insert_subset_iff.1 (hA.trans subset_integralOver)
  simpa [disc.ne] using mul_mem inv_mem (integralOver_le coords growth.isIntegral)
theorem Size.IsDiscriminant.isUnramified : IsUnramified A (range g) where
  subset := range_subset_iff.2 fun i ↦ disc.mem_integralOver hA (disc.mul i)
  apply_eq τ fixes U hU close := forall_mem_range.2 fun i ↦ by
    have nonunit : τ (g i) - g i ∈ U.nonunits := close _ ⟨i, rfl⟩
    have inv_mem : (τ (g i) - g i)⁻¹ ∈ U := integralOver_subset hU <|
      disc.mem_integralOver hA (disc.sub i i τ fun b hb ↦ fixes b (hA (.inr hb)))
    simpa [U.mem_nonunits_iff_or, inv_mem, sub_eq_zero] using nonunit
end Discriminant
variable {p : ι → ℂ}
variable (k t h p) in
noncomputable def Size.regularOff : Subalgebra k ℂ := Algebra.adjoin k (coordinatesOff t h ∪ range p)
instance [Finite σ] [Finite ι] : Algebra.FiniteType k (regularOff k t h p) :=
  .adjoin_of_finite (toFinite _)
namespace Size.regularOff
def base (j : σ) : regularOff k t h p := ⟨t j, Algebra.subset_adjoin (.inl (.inr ⟨j, rfl⟩))⟩
def coord (i : ι) : regularOff k t h p := ⟨p i, Algebra.subset_adjoin (.inr ⟨i, rfl⟩)⟩
theorem point_ext (ne : aeval t h ≠ 0) {z z' : ComplexPoint k (regularOff k t h p)}
    (above : z ∘ base = z' ∘ base) (same : z ∘ coord = z' ∘ coord) : z = z' := by
  refine AlgHom.ext_of_eq_adjoin rfl ?_
  rintro _ ((rfl | ⟨j, rfl⟩) | ⟨i, rfl⟩)
  ·
    set u : regularOff k t h p := ⟨_, Algebra.subset_adjoin (.inl (.inl rfl))⟩
    have value (z : ComplexPoint k (regularOff k t h p)) : z (aeval base h) = aeval (z ∘ base) h :=
      z.toRingHom.map_aeval base h
    have inverse : u * aeval base h = 1 :=
      Subtype.ext ((congrArg _ (value (Subalgebra.val _))).trans (inv_mul_cancel₀ ne))
    have image (z : ComplexPoint k (regularOff k t h p)) : z u = (aeval (z ∘ base) h)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← value, ← map_mul, inverse, map_one])
    change z u = z' u
    rw [image, image, above]
  · exact congrFun above j
  · exact congrFun same i
variable [Finite σ] (etale : Algebra.IsEtaleCoordinates k (base : σ → regularOff k t h p))
include etale
theorem mem_of_mem_adjoin_of_mem_integralOver (rational : a ∈ adjoin k (range t ∪ range p))
    (integral : a ∈ integralOver ℤ (coordinatesOff t h)) : a ∈ regularOff k t h p := by
  set B := regularOff k t h p
  have := etale.smooth
  have normal : IsIntegrallyClosed B := .of_formallySmooth k B
  exact normal.mem_adjoin_of_isIntegral
    (adjoin.mono k _ _ (union_subset_union_left _ (subset_insert ..)) rational)
    (isIntegral_of_mem_integralOver (intCast_mem _)
      (subset_union_left.trans Algebra.subset_adjoin) integral)
theorem exists_conjugate_eq_comp_coord {z : ComplexPoint k (regularOff k t h p)}
    (above : z ∘ base = t) : ∃ τ : Gal(ℂ/adjoin ℚ (range t)), τ ∘ p = z ∘ coord := by
  have := etale.smooth
  have basis := etale.isTranscendenceBasis
  have independent : AlgebraicIndependent k (z ∘ base) :=
    above.symm ▸ basis.1.map' (f := Subalgebra.val _) Subtype.val_injective
  obtain ⟨τ, eq : ∀ b : regularOff k t h p, τ b = z b⟩ :=
    ComplexPoint.exists_algEquiv (basis.injective_of_algebraicIndependent_comp independent)
  have fixes (j) : τ (t j) = t j := (eq (base j)).trans (congrFun above j)
  have fixes_field : ∀ c ∈ adjoin ℚ (range t), τ c = c :=
    (forall_mem_adjoin_smul_eq_self_iff ℚ τ).2 (forall_mem_range.2 fixes)
  exact ⟨.ofRingEquiv (f := τ.toRingEquiv) fun c ↦ fixes_field c c.2, funext fun i ↦ eq (coord i)⟩
end Size.regularOff
open MulAction in
theorem Ramification.IsUnramified.finite_and_etale {A : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Algebra A ℂ] [FaithfulSMul A ℂ] {Φ : Set ℂ} [Finite Φ]
    (cover : IsUnramified (range (algebraMap A ℂ)) Φ) :
    Module.Finite A (Algebra.adjoin A Φ) ∧ Algebra.Etale A (Algebra.adjoin A Φ) := by
  let C := integralClosure A ℂ
  have integral (a) (ha : a ∈ Φ) : IsIntegral A a := .of_adjoin_of_forall_isIntegral (R := ℤ)
    (cover.subset ha) (forall_mem_range.2 fun _ ↦ isIntegral_algebraMap)
  let j : Algebra.adjoin A Φ →ₐ[A] C := Subalgebra.inclusion (Algebra.adjoin_le integral)
  let K := FractionRing A
  let := FractionRing.liftAlgebra A ℂ
  have : Algebra.IsInvariant A C Gal(ℂ/K) := .integralClosure K
  let x : Φ → ℂ := (↑)
  have finite : (orbit Gal(ℂ/K) x).Finite :=
    finite_orbit_pi fun a ↦ (integral a a.2).isAlgebraic.finite_orbit _
  have fixed : stabilizer Gal(ℂ/K) x ≤ stabilizer _ ⇑j := fun τ hτ ↦
    have generators : ∀ a ∈ Φ, τ • a = a := fun a ha ↦ congrFun hτ ⟨a, ha⟩
    funext fun b ↦ Subtype.ext
      ((Algebra.forall_mem_adjoin_smul_eq_self_iff Φ τ).2 generators b b.2)
  have free (𝔮 : Ideal C) (_ : 𝔮.IsPrime) (τ : Gal(ℂ/K)) (close : ∀ b, τ • j b - j b ∈ 𝔮) :
      τ • ⇑j = j := by
    have fixes : ∀ a ∈ range (algebraMap A ℂ), τ a = a :=
      forall_mem_range.2 (τ.restrictScalars A).commutes
    have A_subset : range (algebraMap A ℂ) ⊆ range C.val.toRingHom :=
      range_subset_iff.2 fun r ↦ ⟨algebraMap A C r, rfl⟩
    have residues (a) (ha : a ∈ Φ) : τ a - a ∈ C.val.toRingHom '' 𝔮 :=
      ⟨_, close ⟨a, Algebra.subset_adjoin ha⟩, rfl⟩
    exact fixed <| funext fun a ↦ cover.apply_eq_of_isPrime (g := τ) 𝔮 Subtype.val_injective
      A_subset fixes residues a a.2
  exact MulSemiringAction.finite_and_etale (Subalgebra.inclusion_injective _)
    (finite_orbit_of_stabilizer_le fixed finite) free
open regularOff in
theorem Ramification.IsUnramified.finiteEtaleAway [Finite σ] [Finite ι]
    (cover : IsUnramified (Algebra.adjoin k (coordinatesOff t h)) (range p))
    (ne : aeval t h ≠ 0) (independent : AlgebraicIndependent k t) :
    Algebra.FiniteEtaleAway (base : σ → regularOff k t h p) (h.map (Int.castRingHom k)) := by
  let R := MvPolynomial σ k
  let A := Algebra.adjoin k (coordinatesOff t h)
  set B := regularOff k t h p
  set Δ := h.map (Int.castRingHom k)
  let x (j) : A := ⟨t j, Algebra.subset_adjoin (.inr ⟨j, rfl⟩)⟩
  let f : R →ₐ[k] A := aeval x
  have value (P) : (f P : ℂ) = aeval t P := comp_aeval_apply _ A.val P
  have value_Δ : aeval t Δ = aeval t h := aeval_map_algebraMap k t h
  have le : A ≤ B := Algebra.adjoin_mono subset_union_left
  algebraize [f.toRingHom, (Subalgebra.inclusion le).toRingHom, (aeval base : R →ₐ[k] B).toRingHom]
  have localization : IsLocalization.Away Δ A := by
    have injective : Function.Injective f := independent.of_comp (x := x) A.val
    have generated : A = Algebra.adjoin k (insert (aeval t h)⁻¹ (range (aeval (R := k) t))) := by
      rw [← AlgHom.coe_range, ← Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_insert_adjoin]
    exact Subalgebra.isLocalization_away f injective (by rwa [value, value_Δ])
      (by simpa only [value, value_Δ] using generated)
  have etale_A : Algebra.Etale R A := .of_isLocalizationAway Δ
  have normal : IsIntegrallyClosed A := .of_formallySmooth R A
  have B_eq : (Algebra.adjoin A (range p)).restrictScalars k = B :=
    (Algebra.adjoin_union_eq_adjoin_adjoin k _ _).symm
  let e : Algebra.adjoin A (range p) ≃ₐ[A] B :=
    .ofRingEquiv (f := (Subalgebra.equivOfEq _ _ B_eq).toRingEquiv) fun _ ↦ rfl
  have unramified : IsUnramified (range (algebraMap A ℂ)) (range p) := by simpa using! cover
  obtain ⟨finite_adjoin, etale_adjoin⟩ := unramified.finite_and_etale
  have finite_B : Module.Finite A B := .equiv e.toLinearEquiv
  have etale_B : Algebra.Etale A B := .of_equiv e
  have tower : IsScalarTower R A B := .of_algebraMap_eq fun P ↦
    Subtype.ext ((comp_aeval_apply _ B.val P).trans (value P).symm)
  have etale : Algebra.Etale R B := .comp R A B
  have unit : IsUnit (algebraMap R B Δ) := by
    rw [IsScalarTower.algebraMap_apply R A B]
    exact (IsLocalization.Away.algebraMap_isUnit Δ).map _
  have integral (b : B) : ∃ n : ℕ, IsIntegral R (algebraMap R B Δ ^ n * b) := by
    obtain ⟨⟨_, n, rfl⟩, multiple : IsIntegral R (Δ ^ n • b)⟩ :=
      (IsIntegral.of_finite A b).exists_multiple_integral_of_isLocalization (.powers Δ)
    exact ⟨n, by rwa [Algebra.smul_def, map_pow] at multiple⟩
  exact ⟨RingHom.etale_algebraMap.2 etale, unit, integral⟩
end
end

-- Lib.Lie.Subalgebra.Cartan
section
open Matrix Submodule
noncomputable section
namespace LieLattice
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]
structure IsCartanIn (𝔥 𝔰 : Submodule K (Fin n → K)) : Prop where
  inf_centralizer : 𝔥 ⊓ 𝔰.centralizer = 𝔰
  isSemisimple : ∀ s ∈ 𝔰, Module.End.IsSemisimple (L.ad K s).mulVecLin
variable {L} {𝔥 𝔰 𝔨 : Submodule K (Fin n → K)} {g : GL (Fin n) K} {a x : Fin n → K}
theorem IsCartanIn.of_span [PerfectField K] {S : Set (Fin n → K)} (spans : span K S = 𝔰)
    (eq : 𝔥 ⊓ 𝔰.centralizer = 𝔰)
    (semisimple : ∀ x ∈ S, Module.End.IsSemisimple (L.ad K x).mulVecLin) : L.IsCartanIn 𝔥 𝔰 := by
  subst spans
  refine ⟨eq, fun x mem ↦ ?_⟩
  induction mem using span_induction with
  | mem x hx => exact semisimple x hx
  | zero => simp
  | add x y hx hy left right =>
    rw [map_add, mulVecLin_add]
    exact .add_of_commute
      ((commute_ad_of_lie_eq_zero ((eq.ge hx).2 y hy)).map toLinAlgEquiv') left right
  | smul c x _ hx => simpa using Module.End.IsSemisimple_smul c hx
theorem isSemisimple_ad_mulVec (hg : g ∈ L.autGroup K) {s : Fin n → K}
    (hs : Module.End.IsSemisimple (L.ad K s).mulVecLin) :
    Module.End.IsSemisimple (L.ad K (g.1 *ᵥ s)).mulVecLin :=
  isSemisimple_of_mul_eq_mul (mulVec_injective_of_isUnit g⁻¹.isUnit)
    (by simpa [-coe_units_inv] using (inv_mem hg (g.1 *ᵥ s)).symm) hs
theorem isSemisimple_ad_comp [PerfectField K] {E : Type} [Field E] [PerfectField E] (φ : K →+* E)
    (ha : Module.End.IsSemisimple (L.ad K a).mulVecLin) :
    Module.End.IsSemisimple (L.ad E (φ ∘ a)).mulVecLin :=
  L.map_ad a φ ▸ (isSemisimple_map_iff φ).2 ha
theorem centralizer_le_kerAd (ha : a ∈ 𝔥) : 𝔥.centralizer ≤ L.kerAd a :=
  fun _ central ↦ mem_centralizer_iff.1 central a ha
variable (L 𝔥) in
theorem exists_isMaxOn_minpolyDegree : ∃ a ∈ 𝔥, IsMaxOn (minpolyDegree ∘ L.ad K) 𝔥 a :=
  have bounded : BddAbove ((minpolyDegree ∘ L.ad K) '' 𝔥) :=
    ⟨_, Set.forall_mem_image.2 fun _ _ ↦ minpolyDegree_le_card⟩
  have ⟨_, ⟨a, ha, rfl⟩, largest⟩ := bounded.exists_isGreatest_of_nonempty ⟨_, 0, zero_mem _, rfl⟩
  ⟨a, ha, fun b hb ↦ largest ⟨b, hb, rfl⟩⟩
theorem isMaxOn_minpolyDegree_span {E : Type} [Field E] [CharZero E] (φ : K →+* E)
    (largest : IsMaxOn (minpolyDegree ∘ L.ad K) 𝔥 a) :
    IsMaxOn (minpolyDegree ∘ L.ad E) (span E ((φ ∘ ·) '' (𝔥 : Set (Fin n → K)))) (φ ∘ a) := by
  intro b hb
  obtain ⟨t, ht, c, rfl⟩ := (mem_span_image_iff_exists_fun E).1 hb
  obtain ⟨k, -, le⟩ := exists_grid_point_le_minpolyDegree
    (L.ad E ∘ₗ Fintype.linearCombination E fun z : t ↦ φ ∘ z.1) c 0
  have integral : ∑ z, (k z : E) • φ ∘ z.1 = φ ∘ ∑ z, k z • z.1 := by simp [funext_iff]
  calc (L.ad E (∑ z, c z • φ ∘ z.1)).minpolyDegree
    _ ≤ (L.ad E (φ ∘ ∑ z, k z • z.1)).minpolyDegree := by
      simpa only [← integral, Pi.zero_apply, zero_add] using! le
    _ ≤ (L.ad E (φ ∘ a)).minpolyDegree := by
      simpa only [← map_ad, minpolyDegree_map] using!
        largest (sum_mem fun z _ ↦ nsmul_mem (ht z.2) _)
variable (L 𝔥 a) in
structure IsRegularIn : Prop where
  mem : a ∈ 𝔥
  isMaxOn : IsMaxOn (minpolyDegree ∘ L.ad K) 𝔥 a
  isSemisimple : Module.End.IsSemisimple (L.ad K a).mulVecLin
theorem IsRegularIn.ad_mem_adjoin [CharZero K] (ha : L.IsRegularIn 𝔥 a) {b}
    (hb : b ∈ 𝔥 ⊓ L.kerAd a) : L.ad K b ∈ Algebra.adjoin K {L.ad K a} :=
  mem_adjoin_of_minpolyDegree_smul_add_le ha.isSemisimple (commute_ad_of_lie_eq_zero hb.2)
    fun c ↦ by
      simpa only [← map_add, ← map_smul] using! ha.isMaxOn (add_mem (𝔥.smul_mem c ha.mem) hb.1)
theorem IsRegularIn.kerAd_le_centralizer [CharZero K] (ha : L.IsRegularIn 𝔥 a) (le : 𝔨 ≤ 𝔥) :
    L.kerAd a ≤ (𝔨 ⊓ L.kerAd a).centralizer :=
  le_transporter_comm.1 fun _ hb ↦ kerAd_le_of_mem_adjoin (ha.ad_mem_adjoin ⟨le hb.1, hb.2⟩)
theorem IsRegularIn.centralizer_inf_kerAd [CharZero K] (ha : L.IsRegularIn 𝔥 a) :
    (𝔥 ⊓ L.kerAd a).centralizer = L.kerAd a :=
  le_antisymm (centralizer_le_kerAd ⟨ha.mem, lie_self a⟩) (ha.kerAd_le_centralizer le_rfl)
theorem IsCartanIn.le (h𝔰 : L.IsCartanIn 𝔥 𝔰) : 𝔰 ≤ 𝔥 := h𝔰.inf_centralizer.ge.trans inf_le_left
theorem IsCartanIn.le_centralizer (h𝔰 : L.IsCartanIn 𝔥 𝔰) : 𝔰 ≤ 𝔰.centralizer :=
  h𝔰.inf_centralizer.ge.trans inf_le_right
theorem IsCartanIn.lie_eq_zero (h𝔰 : L.IsCartanIn 𝔥 𝔰) {s t : Fin n → K} (hs : s ∈ 𝔰)
    (ht : t ∈ 𝔰) : ⁅s, t⁆ = 0 :=
  h𝔰.le_centralizer hs t ht
theorem IsCartanIn.eq_of_le (h𝔰 : L.IsCartanIn 𝔥 𝔰) {V} (V_le : V ≤ 𝔥)
    (commute : V ≤ V.centralizer) (le : 𝔰 ≤ V) : 𝔰 = V :=
  le.antisymm <| (le_inf V_le (commute.trans (centralizer_antitone le))).trans_eq h𝔰.inf_centralizer
theorem proj_mem_inf_kerAd (normal : a ∈ 𝔨.normalizer) (mem : x ∈ L.kerAd a) :
    L.proj 𝔨 *ᵥ x ∈ 𝔨 ⊓ L.kerAd a :=
  ⟨orthogonalProj_mem x, mem_kerAd.2 <| by
    rw [← orthogonalProj_ad_comm normal, mem_kerAd.1 mem, mulVec_zero]⟩
theorem IsCartanIn.exists_kerAd_eq [CharZero K] (h𝔰 : L.IsCartanIn 𝔥 𝔰) :
    ∃ x ∈ 𝔰, L.kerAd x = 𝔰.centralizer := by
  obtain ⟨x, hx, largest⟩ := L.exists_isMaxOn_minpolyDegree 𝔰
  have regular : L.IsRegularIn 𝔰 x := ⟨hx, largest, h𝔰.isSemisimple x hx⟩
  have commute : 𝔰 ≤ L.kerAd x := fun _ ↦ h𝔰.lie_eq_zero hx
  exact ⟨x, hx, by rw [← regular.centralizer_inf_kerAd, inf_of_le_left commute]⟩
theorem IsCartanIn.piBaseChange [CharZero K] {F : Type} [Field F] [CharZero F] [Algebra F K]
    {U V : Submodule F (Fin n → F)} (h𝔰 : L.IsCartanIn U V) :
    L.IsCartanIn (U.piBaseChange K) (V.piBaseChange K) := by
  refine .of_span rfl ?_
    (Set.forall_mem_image.2 fun x hx ↦ isSemisimple_ad_comp _ (h𝔰.isSemisimple x hx))
  rw [centralizer_piBaseChange, ← Submodule.piBaseChange_inf, h𝔰.inf_centralizer]
end LieLattice
end
end

-- Lib.NumberField.Place.NormOne
section
open NumberField IntermediateField
namespace Complex
variable {K : IntermediateField ℚ ℂ} {φ : ℂ ≃+* ℂ} {z : ℂ}
theorem star_mem_of_mem_cmNumbers (cm : z ∈ cmNumbers) (mem : z ∈ K) : star z ∈ K :=
  K.mem_of_forall_ringEquiv_eq fun φ fixes ↦ (cm φ).trans (have eqStep1 := fixes z mem; congr(star ($eqStep1)))
theorem norm_map_eq_one (cm : z ∈ cmNumbers) (one : ‖z‖ = 1) (φ : ℂ ≃+* ℂ) : ‖φ z‖ = 1 := by
  have unit : z * star z = 1 := by simp [mul_conj', one]
  have product : φ z * star (φ z) = 1 := by rw [← cm φ, ← map_mul, unit, map_one]
  have square : ‖φ z‖ ^ 2 = 1 := by simpa [sq] using congrArg norm product
  simpa [pow_eq_one_iff_of_nonneg] using square
theorem eq_or_eq_star (cm : K ≤ cmNumbers) (fixes : ∀ z ∈ K ⊓ totallyReal, φ z = z) :
    (∀ z ∈ K, φ z = z) ∨ ∀ z ∈ K, φ z = star z := by
  have real {x} (hx : x ∈ K) (eq : star x = x) : φ x = x :=
    fixes x ⟨hx, fun σ ↦ by rw [← cm hx σ, eq]⟩
  have either {z} (hz : z ∈ K) : φ z = z ∨ φ z = star z := by
    have mem := star_mem_of_mem_cmNumbers (cm hz) hz
    have trace : φ (z + star z) = z + star z := real (add_mem hz mem) (by simp [add_comm])
    have norm : φ (z * star z) = z * star z := real (mul_mem hz mem) (by simp [mul_comm])
    grind only [map_add, map_mul]
  by_contra! ⟨⟨a, ha, moves⟩, b, hb, moves'⟩
  grind [either ha, either hb, either (add_mem ha hb)]
end Complex
namespace PadicPlace
variable {l : ℕ} [Fact l.Prime] {K F : IntermediateField ℚ ℂ} {w w' : PadicPlace l} {m n B : ℕ}
  {v : ∀ (l : ℕ) [Fact l.Prime], PadicPlace l} {φ : ℂ ≃+* ℂ} {y z : ℂ}
variable (w φ) in
noncomputable def twist : PadicPlace l := φ.trans w
@[simp] theorem abs_twist (a : ℂ) : (w.twist φ).abs a = w.abs (φ a) := rfl
@[simp] theorem apply_ofPadic_twist (a : ℚ_[l]) : φ ((w.twist φ).ofPadic a) = w.ofPadic a :=
  φ.apply_symm_apply _
theorem twist_surjective : Function.Surjective w.twist :=
  fun w' ↦ ⟨w'.trans w.symm, by ext; simp [twist]⟩
variable (w) in
theorem inv_abs_le_of_dvd (dvd : m ∣ n) (pos : 0 < n) : (w.abs m)⁻¹ ≤ (w.abs n)⁻¹ :=
  inv_anti₀ (w.abs.pos (mod_cast pos.ne')) (IsNonarchimedean.abs_natCast_le_of_dvd Fact.out dvd)
theorem abs_natCast_le_one : w.abs m ≤ 1 := w.abs_le_one_of_isIntegral (isIntegral_natCast m)
theorem abs_eq_one_of_abs_sub_one_le (dvd : l ∣ B) (near : w.abs (z - 1) ≤ w.abs B) :
    w.abs z = 1 := by
  have lt : w.abs (z - 1) < w.abs 1 := by
    grw [near, IsNonarchimedean.abs_natCast_le_of_dvd Fact.out dvd, map_one,
      w.isPadic_abs.apply_prime_lt_one]
  simpa using IsNonarchimedean.add_eq_right_of_lt w.abs.map_neg lt Fact.out
theorem isIntegral_of_forall_abs_le_one [NumberField K] {x : K}
    (le : ∀ (l : ℕ) [Fact l.Prime] (w : PadicPlace l), w.abs x ≤ 1) : IsIntegral ℤ x := by
  refine Place.isIntegral_iff_abs_finite_le_one.2 fun 𝔭 ↦ ?_
  obtain ⟨w, below⟩ := exists_liesOver 𝔭
  simpa [← below.apply] using le _ w
theorem exists_least_denominator [NumberField K] (y : K) : ∃ B > 0, IsIntegral ℤ (B • y) ∧
    ∀ (l : ℕ) [Fact l.Prime], l ∣ B → ∃ w : PadicPlace l, w.abs l < w.abs (B * y) := by
  have integral := Algebra.isIntegral_natDenominator_smul y
  have pos :=
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ℚ y)).natDenominator_ne_zero.bot_lt
  refine ⟨Algebra.natDenominator y, pos, integral, fun l prime ⟨B, eq⟩ ↦ ?_⟩
  by_contra! le
  have smaller : IsIntegral ℤ (B • y) := isIntegral_of_forall_abs_le_one fun r _ w ↦ by
    obtain rfl | ne := eq_or_ne r l
    · simpa [eq, mul_assoc, NeZero.ne r] using le w
    have unit : w.abs l = 1 := w.isPadic_abs.apply_prime_eq_one_of_ne prime.out ne
    simpa [eq, mul_assoc, unit] using w.abs_le_one_of_isIntegral (integral.map K.val.toIntAlgHom)
  have lt : B < Algebra.natDenominator y := by nlinarith [prime.out.two_le]
  exact Nat.not_dvd_of_pos_of_lt (by grind) lt (Algebra.natDenominator_dvd_iff.2 smaller)
structure Carries (K : IntermediateField ℚ ℂ) (w' w : PadicPlace l) (φ : ℂ ≃+* ℂ) : Prop where
  fixes : ∀ z ∈ K, φ z = z
  abs_eq : ∀ z, w.abs (φ z) = w'.abs z
theorem carries_twist (fixes : ∀ z ∈ K, φ z = z) : (w.twist φ).Carries K w φ :=
  ⟨fixes, fun _ ↦ rfl⟩
theorem Carries.eqOn (carries : w'.Carries K w φ) : Set.EqOn w'.abs w.abs K :=
  fun z hz ↦ by rw [← carries.abs_eq, carries.fixes z hz]
theorem exists_carries (same : Set.EqOn w'.abs w.abs K) : ∃ φ, w'.Carries K w φ :=
  have ⟨φ, abs_eq, fixes⟩ :=
    w.exists_isometry_comp_eq (algebraMap K ℂ) (algebraMap K ℂ) fun z ↦ (same z.2).symm
  ⟨φ, Subtype.forall.1 fixes, abs_eq⟩
abbrev IsUnitUpTo (w : PadicPlace l) (m : ℕ) (z : ℂ) : Prop :=
  w.abs z ∈ Set.Icc (w.abs m) (w.abs m)⁻¹
theorem isUnitUpTo_twist : (w.twist φ).IsUnitUpTo m z ↔ w.IsUnitUpTo m (φ z) := by simp [IsUnitUpTo]
theorem IsUnitUpTo.of_dvd {m' : ℕ} (near : w.IsUnitUpTo m z) (dvd : m ∣ m')
    (pos : 0 < m') : w.IsUnitUpTo m' z :=
  ⟨(IsNonarchimedean.abs_natCast_le_of_dvd Fact.out dvd).trans near.1,
    near.2.trans (w.inv_abs_le_of_dvd dvd pos)⟩
theorem IsUnitUpTo.mul (hy : w.IsUnitUpTo m y) (hz : w.IsUnitUpTo n z) :
    w.IsUnitUpTo (m * n) (y * z) := by
  rw [IsUnitUpTo, Nat.cast_mul, map_mul, map_mul, mul_inv]
  exact ⟨by grw [hy.1, hz.1], mul_le_mul hy.2 hz.2 (w.abs.nonneg z) (inv_nonneg.2 (w.abs.nonneg _))⟩
theorem isUnitUpTo_div (pos : 0 < m) (hy : w.abs y ∈ Set.Icc (w.abs m) 1)
    (hz : w.abs z ∈ Set.Icc (w.abs m) 1) : w.IsUnitUpTo m (y / z) := by
  have m_pos : 0 < w.abs m := w.abs.pos (mod_cast pos.ne')
  rw [IsUnitUpTo, map_div₀]
  constructor
  · grw [hy.1, hz.2, div_one]
    exact m_pos.trans_le hz.1
  · grw [hy.2, ← hz.1, one_div]
open Classical in
noncomputable def localPart (K : IntermediateField ℚ ℂ)
    (v : ∀ (l : ℕ) [Fact l.Prime], PadicPlace l) (B : ℕ) (w : PadicPlace l) : ℕ :=
  if Set.EqOn w.abs (v l).abs K then B else 1
theorem localPart_dvd : localPart K v B w ∣ B := by
  unfold localPart
  split_ifs <;> simp
theorem abs_localPart_eq_one (off : l ∣ B → ¬ Set.EqOn w.abs (v l).abs K) :
    w'.abs (localPart K v B w) = 1 :=
  w'.isPadic_abs.apply_natCast_eq_one_iff.2 <| by
    grind [localPart, (Fact.out : l.Prime).not_dvd_one]
open IsDedekindDomain in
theorem exists_integer_of_size [NumberField K] (pos : 0 < B) :
    ∃ m ∈ Set.Ioc 0 (discr K).natAbs, ∃ z ∈ K, z ≠ 0 ∧ ∀ {l} [Fact l.Prime] (w : PadicPlace l),
      w.abs (z / localPart K v B w) ∈ Set.Icc (w.abs m) 1 := by
  let S := {𝔭 : HeightOneSpectrum (𝓞 K) | (v 𝔭.p).abs.LiesOver (Place.finite 𝔭).abs}
  obtain ⟨m, hm, z, ne, order⟩ :=
    exists_ord_sub_mem_Icc (n := S.indicator (·.ord (B : K)))
      ((HeightOneSpectrum.hasFiniteSupport_ord (B : K)).subset fun v =>
        mt fun h => by simp [Set.indicator, h])
  refine ⟨m, hm, z, z.2, by simpa, fun w ↦ ?_⟩
  obtain ⟨𝔭, rfl, liesOver⟩ := w.isPadic_abs.exists_liesOver K
  have below (x : K) : w.abs x = (Place.finite 𝔭).abs x := liesOver.apply x
  have same : Set.EqOn w.abs (v 𝔭.p).abs K ↔ 𝔭 ∈ S := by
    simp [Set.EqOn, S, AbsoluteValue.liesOver_iff, DFunLike.ext_iff, ← below, eq_comm]
  set b := localPart K v B w
  have m_ne : (m : K) ≠ 0 := mod_cast hm.1.ne'
  have b_ne : (b : K) ≠ 0 := mod_cast ne_zero_of_dvd_ne_zero pos.ne' localPart_dvd
  have ord_b : S.indicator (·.ord (B : K)) 𝔭 = 𝔭.ord (b : K) := by
    by_cases mem : 𝔭 ∈ S <;> simp [b, localPart, same.not.2, same.2, mem]
  obtain ⟨nonneg, le⟩ : 𝔭.ord (z / b) ∈ Set.Icc 0 (𝔭.ord (m : K)) := by
    simpa [Valuation.ord_div _ ne b_ne, ord_b] using order 𝔭
  have sizes : (Place.finite 𝔭).abs (z / b) ∈ Set.Icc ((Place.finite 𝔭).abs m) 1 := by
    simpa [Place.abs_finite_le_iff, Place.abs_finite_le_one_iff, 𝔭.valuation_eq_exp_neg_ord, m_ne,
      div_ne_zero ne b_ne, -map_div₀] using ⟨le, nonneg⟩
  simpa [← below] using sizes
end PadicPlace
end

-- Lib.Padic.Place.Liouville
section
open Module NumberField Real
theorem Size.IsIntegralOfGrowth.isAlgebraic_and_absLogHeight₁_le {κ : Type} [Finite κ] {e m : ℕ}
    {y : κ → ℂ} {z : ℂ} (h : IsIntegralOfGrowth e m y z) {k : IntermediateField ℚ ℂ}
    [Algebra.IsAlgebraic ℚ k] (mem : ∀ j, y j ∈ k) :
    IsAlgebraic ℚ z ∧ absLogHeight₁ z ≤ m * affineAbsLogHeight y + e * log 2 := by
  refine NumberField.isAlgebraic_and_absLogHeight₁_le
    (fun j ↦ mem_algebraicClosure_iff.1 (le_algebraicClosure ℚ ℂ k (mem j))) (by positivity)
    (fun O s hs clears ↦ ?finite) fun τ l nonneg le ↦ ?infinite
  case finite =>
    rw [← O.valuation_le_one_iff]
    exact (h.pow_mul_map (.id ℂ) s).valuation_le_one (by simp [Option.forall, -map_mul, hs, clears])
  case infinite =>
    rw [add_comm, exp_add, exp_nat_mul, exp_nat_mul, exp_log two_pos]
    exact h.norm_map_le τ (one_le_exp nonneg) fun j ↦ (le_exp_posLog _).trans (exp_le_exp.2 (le j))
open AbsoluteValue in
theorem PadicPlace.liouville_inequality {p t : ℕ} [Fact p.Prime] (v : PadicPlace p)
    (k : IntermediateField ℚ ℂ) [NumberField k] {z : ℂ} (algebraic : IsAlgebraic ℚ z) (ne : z ≠ 0)
    (mem : ∀ φ : Gal(ℂ/k), φ z / p ^ t ∈ v.ring) : t * log p ≤ finrank ℚ k * absLogHeight₁ z := by
  have large (φ : Gal(ℂ/k)) : t * log p ≤ log⁺ (v.abs (φ z⁻¹)) := by
    have log_eq : log (v.abs (φ z / p ^ t)) = t * log p - log (v.abs (φ z⁻¹)) := by
      simp [log_mul, ne, NeZero.ne, v.isPadic_abs.apply_prime, add_comm]
    exact le_max_of_le_right (by linarith [log_nonpos (v.abs.nonneg _) (mem φ)])
  have degree : arithmeticPlaces.DegreeLE (fun w ↦ log⁺ (w z⁻¹)) (absLogHeight₁ z) := by
    simpa using (hasDegree_posLog algebraic.inv).upper
  exact degree.liouville_inequality k Gal(ℂ/k) (fun _ ↦ posLog_nonneg) (.finite v.isPadic_abs) large
theorem IsIntegral.exists_isIntegral_natCast_div {K : IntermediateField ℚ ℂ} [NumberField K] {ξ : ℂ}
    {R : ℝ} (integral : IsIntegral ℤ ξ) (mem : ξ ∈ K) (ne : ξ ≠ 0)
    (norm_le : ∀ φ : ℂ ≃+* ℂ, ‖φ ξ‖ ≤ R) :
    ∃ N : ℕ, 0 < N ∧ N ≤ R ^ finrank ℚ K ∧ IsIntegral ℤ (N / ξ) := by
  lift ξ to K using mem
  let z : 𝓞 K := ⟨ξ, isIntegral_algebraMap_iff.1 integral⟩
  have house_le : house ξ ≤ R := house_le_iff_forall_embedding.2
    ((Complex.surjective_comp (algebraMap K ℂ)).forall.2 norm_le)
  have z_ne : z ≠ 0 := fun zero ↦ ne congr((($zero : K) : ℂ))
  obtain ⟨N, pos, ⟨c, eq⟩, N_le⟩ := exists_dvd_natCast_le_pow z_ne house_le
  have quotient : N / (ξ : ℂ) = (c : K) :=
    EuclideanDomain.eq_div_of_mul_eq_right ne congr((($eq.symm : K) : ℂ)) |>.symm
  exact ⟨N, pos, N_le, by simpa [quotient] using c.isIntegral_coe.map K.val⟩
end
