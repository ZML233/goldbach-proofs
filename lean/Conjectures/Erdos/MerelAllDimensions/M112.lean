import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M111

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Automorphic.Wronskian.Chart
section
open Matrix Complex Filter Topology
noncomputable section
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ}
def Chart.firstJet (c : D.Chart) (f : (Fin n → ℝ) → ℂ) (y : Fin n → ℝ) : Fin (D.dim + 1) → ℂ :=
  Fin.cons (f y) (c.partialDeriv · f y)
def Chart.wronskian (c : D.Chart) (f : Fin (D.dim + 1) → (Fin n → ℝ) → ℂ) (y : Fin n → ℝ) : ℂ :=
  (of fun i => c.firstJet (f i) y).det
variable (c : D.Chart) {f f' : Fin (D.dim + 1) → (Fin n → ℝ) → ℂ}
theorem Chart.wronskian_eq_wronskianAt (hy : y ∈ D.domain) :
    c.wronskian f y = wronskianAt (f · ∘ c.point) (c.coord y) := by
  unfold wronskianAt firstJetsAt
  simp only [wronskian, firstJet, partialDeriv, Function.comp, c.point_coord hy]
theorem Chart.wronskian_congr (eq : ∀ i, Set.EqOn (f i) (f' i) D.domain) (hy : y ∈ D.domain) :
    c.wronskian f y = c.wronskian f' y := by
  simp only [wronskian, firstJet, eq _ hy, c.partialDeriv_congr (eq _) hy]
theorem Chart.ne_zero_of_wronskian_ne_zero {c : D.Chart} (ne : c.wronskian f y ≠ 0) : (f · y) ≠ 0 :=
  fun zero ↦ ne (det_eq_zero_of_column_eq_zero 0 (congrFun zero))
theorem Chart.wronskian_mul {u} (hu : D.IsHolomorphic u)
    (hf : ∀ i, D.IsHolomorphic (f i)) (hy : y ∈ D.domain) :
    c.wronskian (u * f ·) y = u y ^ (D.dim + 1) * c.wronskian f y := by
  simpa [c.wronskian_eq_wronskianAt hy, c.point_coord hy] using! wronskianAt_mul
    (c.isHolomorphic_iff.1 hu _ (c.coord_mem hy))
    fun i ↦ c.isHolomorphic_iff.1 (hf i) _ (c.coord_mem hy)
variable (D) in
abbrev wronskians {κ : Type} (θ : (Fin n → ℝ) → κ → ℂ) (y : Fin n → ℝ)
    (J : Fin (D.dim + 1) → κ) : ℂ :=
  D.fixedChart.wronskian (fun l x ↦ θ x (J l)) y
abbrev wronskianDegree (D : HermitianDatum n) (k : ℕ) : ℕ := (D.dim + 1) * k + 1
def wronskianPowers (k : ℕ) {κ : Type} (D : HermitianDatum n) (θ : (Fin n → ℝ) → κ → ℂ) (ω : ℂ)
    (y : Fin n → ℝ) (J : Fin (D.dim + 1) → κ) : ℂ :=
  ω * D.wronskians θ y J ^ k
def Chart.homogeneousCoord (l : Fin (D.dim + 1)) (x : Fin n → ℝ) : ℂ :=
  Fin.cons (α := fun _ ↦ ℂ) 1 (c.coord x) l
theorem Chart.homogeneousCoord_mem_growthLE : ∀ l, c.homogeneousCoord l ∈ D.growthLE 0 :=
  Fin.cases (SetLike.one_mem_graded _) c.coord_mem_growthLE
theorem Chart.wronskian_eq_sum {κ : Type} [Fintype κ] {θ : (Fin n → ℝ) → κ → ℂ}
    {a : Fin (D.dim + 1) → κ → ℂ} (hθ : ∀ j, D.IsHolomorphic (θ · j))
    (eq : ∀ l, ∀ y ∈ D.domain, f l y = ∑ j, a l j * θ y j) (hy : y ∈ D.domain) : c.wronskian f y =
      ∑ J : Fin (D.dim + 1) → κ, (∏ l, a l (J l)) * c.wronskian (fun l x ↦ θ x (J l)) y := by
  have jets (l) : c.firstJet (f l) y = ∑ j, a l j • c.firstJet (θ · j) y := by
    have derivative := HasFDerivAt.fun_sum (u := .univ) fun j _ ↦
      ((hθ j).differentiableAt_comp_point c hy).hasFDerivAt.const_mul (a l j)
    have partials (p) : c.partialDeriv p (f l) y = ∑ j, a l j * c.partialDeriv p (θ · j) y :=
      (c.partialDeriv_congr (eq l) hy p).trans
        (by simpa using! congr($derivative.fderiv (Pi.single p 1)))
    ext p
    cases p using Fin.cases <;> simp [firstJet, eq l y hy, partials]
  change detRowAlternating.toMultilinearMap (fun l ↦ c.firstJet (f l) y) = _
  simp only [jets, MultilinearMap.map_sum, MultilinearMap.map_smul_univ]
  rfl
end HermitianDatum
end
end

-- Lib.Automorphic.Form
section
open Matrix Complex Filter Asymptotics
noncomputable section
namespace HermitianDatum
variable {n : ℕ} (D : HermitianDatum n)
def automorphicForms (Γ : Subgroup D.aut) (k : ℕ) : Submodule ℂ ((Fin n → ℝ) → ℂ) where
  carrier := {f | f ∈ D.moderateGrowth ∧ D.HasWeight Γ k f}; add_mem' := fun ⟨hf, weight⟩ ⟨hf', weight'⟩ => ⟨add_mem hf hf', weight.add weight'⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ _ => zero_div _⟩
  smul_mem' := fun a _ ⟨hf, weight⟩ => ⟨D.moderateGrowth.smul_mem hf a, weight.smul a⟩
variable {D} in
theorem isPolyBounded_of_mem_bounded {S k} {f : (Fin n → ℝ) → ℂ} (subset : S ⊆ D.domain)
    (hf : f ∈ ChartedSet.bounded S D.harishChandraCoord D.kernelMetric k) :
    IsPolyBounded (𝓟 S) f id :=
  have ⟨C, (le_C : ∀ y ∈ S, D.peterssonNorm k f y ≤ C)⟩ := hf.2
  ⟨_, isBigO_of_peterssonNorm_le (a := 0) subset (by simpa)⟩
def boundedForms (Γ : Subgroup D.aut) (k : ℕ) : Submodule ℂ ((Fin n → ℝ) → ℂ) :=
  .copy (D.automorphicForms Γ k ⊓ ChartedSet.bounded D.domain D.harishChandraCoord D.kernelMetric k)
    {f | D.IsHolomorphic f ∧ D.HasWeight Γ k f ∧
      ∃ C, ∀ y ∈ D.domain, D.peterssonNorm k f y ≤ C} <|
    Set.ext fun f => ⟨fun ⟨hf, weight, C, bound⟩ =>
      have moderate : f ∈ D.moderateGrowth :=
        ⟨hf, isPolyBounded_of_mem_bounded subset_rfl ⟨hf, C, bound⟩⟩
      ⟨⟨moderate, weight⟩, hf, C, bound⟩,
    fun ⟨⟨_, weight⟩, hf, bounded⟩ => ⟨hf, weight, bounded⟩⟩
def restrict : ((Fin n → ℝ) → ℂ) →ₐ[ℂ] D.domain → ℂ :=
  AlgHom.pi fun y => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1
variable {D} {Γ Λ : Subgroup D.aut} {k l : ℕ} {f f' : (Fin n → ℝ) → ℂ}
  {g : Matrix (Fin n) (Fin n) ℝ} {γ : D.aut} {y : Fin n → ℝ}
theorem isHolomorphic_of_mem_automorphicForms (hf : f ∈ D.automorphicForms Γ k) :
    D.IsHolomorphic f :=
  hf.1.1
theorem boundedForms_le_automorphicForms : D.boundedForms Γ k ≤ D.automorphicForms Γ k :=
  (Submodule.copy_eq ..).le.trans inf_le_left
theorem automorphicForms_anti (le : Λ ≤ Γ) : D.automorphicForms Γ k ≤ D.automorphicForms Λ k :=
  fun _ ⟨moderate, weight⟩ => ⟨moderate, fun γ hγ => weight γ (le hγ)⟩
theorem boundedForms_anti (le : Λ ≤ Γ) : D.boundedForms Γ k ≤ D.boundedForms Λ k :=
  fun _ ⟨holomorphic, weight, bounded⟩ => ⟨holomorphic, fun γ hγ => weight γ (le hγ), bounded⟩
theorem mem_boundedForms_of_eqOn (hf : f ∈ D.boundedForms Γ k)
    (eq : Set.EqOn f f' D.domain) : f' ∈ D.boundedForms Γ k :=
  have ⟨holomorphic, weight, C, bound⟩ := hf
  ⟨holomorphic.congr eq, weight.congr eq, C, fun y hy => by
    simpa only [peterssonNorm, eq hy] using bound y hy⟩
theorem IsRealAut.slash_mem_automorphicForms_conjInto {α : GL _ ℚ} (hα : D.IsRealAut (α.1.map (↑)))
    (hf : f ∈ D.automorphicForms Λ k) :
    D.slash k (α.1.map (↑)) f ∈ D.automorphicForms (conjInto α Λ) k := by
  refine ⟨slash_mem_moderateGrowth hf.1 hα, fun δ hδ y hy => ?_⟩
  obtain ⟨γ, hγ, conj⟩ := mem_conjInto.1 hδ
  have eq : α.1.map ((↑) : ℚ → ℝ) * δ.1.1.map (↑) = γ.1.1.map (↑) * α.1.map (↑) := by
    simpa [map_mul_ratCast, Function.comp_def] using congr(($conj).1.map ((↑) : ℚ → ℝ)).symm
  rw [slash_slash (isRealAut_coe δ) hy, eq, hf.2.slash_mul hγ hα hy]
theorem IsRealAut.slash_mem_boundedForms_conjInto {α : GL _ ℚ} (hα : D.IsRealAut (α.1.map (↑)))
    (hf : f ∈ D.boundedForms Λ k) :
    D.slash k (α.1.map (↑)) f ∈ D.boundedForms (conjInto α Λ) k :=
  have ⟨C, bound⟩ := hf.2.2
  ⟨hf.1.slash hα, (hα.slash_mem_automorphicForms_conjInto (boundedForms_le_automorphicForms hf)).2,
    C, fun _ hy => (peterssonNorm_slash hα hy).trans_le (bound _ (hα.mapsTo hy))⟩
theorem slash_mem_boundedForms [Λ.Normal] (hf : f ∈ D.boundedForms Λ k) (γ : D.aut) :
    D.slash k (D.realMatrix γ) f ∈ D.boundedForms Λ k :=
  have real : D.IsRealAut (γ.1.toRat.1.map (↑)) := toRat_mem_rationalGroup_iff.2 γ.2
  boundedForms_anti (le_conjInto_toRat γ) (real.slash_mem_boundedForms_conjInto hf)
theorem one_mem_automorphicForms : 1 ∈ D.automorphicForms Γ 0 :=
  ⟨one_mem _, fun _ _ _ _ => div_one _⟩
theorem mul_mem_automorphicForms (hf : f ∈ D.automorphicForms Γ k)
    (hf' : f' ∈ D.automorphicForms Γ l) :
    f * f' ∈ D.automorphicForms Γ (k + l) :=
  ⟨mul_mem hf.1 hf'.1, hf.2.mul hf'.2⟩
theorem mul_mem_boundedForms (hf : f ∈ D.boundedForms Γ k) (hf' : f' ∈ D.boundedForms Γ l) :
    f * f' ∈ D.boundedForms Γ (k + l) := by
  rw [boundedForms, Submodule.copy_eq] at *
  exact ⟨mul_mem_automorphicForms hf.1 hf'.1, SetLike.mul_mem_graded hf.2 hf'.2⟩
instance gradedMonoid_automorphicForms : SetLike.GradedMonoid (D.automorphicForms Γ) where
  one_mem := one_mem_automorphicForms
  mul_mem _ _ _ _ := mul_mem_automorphicForms
instance gradedMonoid_boundedForms : SetLike.GradedMonoid (D.boundedForms Γ) where
  one_mem := ⟨D.moderateGrowth.one_mem.1, one_mem_automorphicForms.2, 1, by simp [peterssonNorm]⟩
  mul_mem _ _ _ _ := mul_mem_boundedForms
theorem pow_mem_boundedForms (hf : f ∈ D.boundedForms Γ k) (m : ℕ) :
    f ^ m ∈ D.boundedForms Γ (k * m) :=
  mul_comm m k ▸ SetLike.pow_mem_graded m hf
theorem eval_mem_automorphicForms {κ : Type*} {θ : (Fin n → ℝ) → κ → ℂ}
    (hθ : ∀ i, (θ · i) ∈ D.automorphicForms Γ k)
    {P : MvPolynomial κ ℂ} {j : ℕ} (hP : P.IsHomogeneous j) :
    (fun y => MvPolynomial.eval (θ y) P) ∈ D.automorphicForms Γ (k * j) :=
  mul_comm j k ▸ hP.eval_mem_graded hθ
section Transversal
variable {T : Finset Γ} (hT : Subgroup.IsComplement (Λ.subgroupOf Γ : Set Γ) T)
  (hf : f ∈ D.automorphicForms Λ k)
include hT hf
theorem esymm_slash_mem_automorphicForms (i : ℕ) :
    (T.val.map fun t : Γ => D.slash k (D.realMatrix t) f).esymm i ∈ D.automorphicForms Γ
      (k * i) := by
  let F (t : T) := D.slash k (D.realMatrix t.1) f
  rw [← Multiset.attach_map_val']
  change (Finset.univ.val.map F).esymm i ∈ _
  rw [Finset.esymm_map_val]
  refine ⟨sum_mem fun S _ => prod_mem fun t _ =>
    slash_mem_moderateGrowth hf.1 (isRealAut_coe t.1.1),
    fun γ hγ y hy => ?_⟩
  obtain ⟨τ, coset⟩ := hT.exists_perm ⟨γ, hγ⟩
  have permute (t : T) : D.slash k (D.realMatrix γ) (F t) y = F (τ t) y := by
    simp only [F, slash_slash (isRealAut_coe γ) hy,
      ← hf.2.slash_mul (coset t) (isRealAut_coe (τ t).1.1) hy, ← map_mul_intCast]
    simp [-coe_units_inv]
  have product (S : Finset T) (hS : S.card = i) :
      D.slash (k * i) (D.realMatrix γ) (∏ t ∈ S, F t) y = ∏ t ∈ S, F (τ t) y := by
    simp [← permute, slash.eq_1 D _ (γ.1.1.map _), hS, pow_mul]
  simp only [slash.eq_1 D (k * i), Finset.sum_apply, Finset.sum_div]
  refine Finset.sum_equiv τ.finsetCongr (by simp [-Finset.univ_eq_attach]) fun S hS => ?_
  exact (product S (Finset.mem_powersetCard_univ.1 hS)).trans (by simp)
theorem sum_slash_mem_automorphicForms :
    ∑ t ∈ T, D.slash k (D.realMatrix t) f ∈ D.automorphicForms Γ k := by
  simpa [Finset.esymm_map_val, Finset.powersetCard_one] using
    esymm_slash_mem_automorphicForms hT hf 1
end Transversal
theorem isBigO_one_of_mem_boundedForms (hf : f ∈ D.boundedForms Γ k) :
    D.peterssonNorm k f =O[𝓟 D.domain] fun _ => (1 : ℝ) :=
  isBigO_principal.2 <| hf.2.2.imp fun C le y hy => by
    simpa [abs_of_nonneg peterssonNorm_nonneg] using le y hy
theorem mul_isBigO_norm_pow {E : Type} [NormedAddCommGroup E] {θ : _ → E} {r l' : ℕ}
    (fast : D.peterssonNorm l f =O[𝓟 D.domain] (D.peterssonNorm k θ · ^ r))
    (hf' : f' ∈ D.boundedForms Γ l') (weight : l + l' = k * r) :
    (f * f') =O[𝓟 D.domain] (‖θ ·‖ ^ r) := by
  let K (y) : ℝ := D.kernelMetric y ^ (k * r)
  have ne {y} (hy : y ∈ D.domain) : K y ≠ 0 := by positivity [kernelMetric_pos hy]
  refine .of_norm_left ?_
  calc _ =ᶠ[𝓟 D.domain] fun y ↦ D.peterssonNorm l f y * D.peterssonNorm l' f' y * (K y)⁻¹ :=
        fun y hy ↦ by simp [← peterssonNorm_mul, weight, peterssonNorm.eq_1 D (k * r), K, ne hy]
    _ =O[𝓟 D.domain] fun y ↦ D.peterssonNorm k θ y ^ r * 1 * (K y)⁻¹ :=
        (fast.mul (isBigO_one_of_mem_boundedForms hf')).mul (isBigO_refl _ _)
    _ =ᶠ[𝓟 D.domain] (‖θ ·‖ ^ r) := fun y hy ↦ by simp [peterssonNorm, mul_pow, ← pow_mul, K, ne hy]
end HermitianDatum
end
end

-- Lib.Automorphic.Series.Poincare
section
open Matrix Filter Topology
noncomputable section
variable {n : ℕ}
namespace HermitianDatum
variable {D : HermitianDatum n} {Γ : Subgroup D.aut} {p y : Fin n → ℝ} {k q r : ℕ}
  {f h : (Fin n → ℝ) → ℂ} {ι : Type*} {F : ι → (Fin n → ℝ) → ℂ} {σ : GrowthScale} {s : ℕ}
  {G : (Fin (n + n) → ℝ) → ℂ}
theorem tsum_mem_growthLE (hF : ∀ i, D.IsHolomorphic (F i)) {C : ℝ}
    (le : ∀ y ∈ D.domain, ∀ S : Finset ι, ∑ i ∈ S, ‖F i y‖ ≤ C * (1 + ‖y‖) ^ q) :
    (fun y => ∑' i, F i y) ∈ D.growthLE q :=
  mem_growthLE_of_le (ChartedSet.isHolomorphic_tsum hF (by fun_prop) le).1 C fun y hy => by
    simpa using norm_tsum_sub_sum_le ∅ fun S _ => le y hy S
theorem IsShortBasis.sum_inv_pow_le {P} (hP : D.IsShortBasis P p (σ s)) (dim_le : n ≤ σ.dim s)
    {w : Γ → ℝ} (near : ∀ γ, D.HodgeNormsComparable (σ s * w γ) p (γ.1 • y))
    (S : Finset Γ) :
    ∑ γ ∈ S, (w γ)⁻¹ ^ (4 * n ^ 2) ≤ σ (s + 12) := by
  obtain ⟨δ, least⟩ : ∃ δ, ∀ γ ∈ S, w δ ≤ w γ := Set.exists_lower_bound_image _ w S.finite_toSet
  let v (γ : Γ) (i : Fin n × Fin n) := (P⁻¹ * (γ * δ⁻¹).1 * P).1 i.1 i.2
  have injective : v.Injective := fun γ γ' eq => by
    simpa using Units.ext (Matrix.ext fun i j => congrFun eq (i, j))
  have entries_le (γ) (hγ : γ ∈ S) : ‖v γ‖ ≤ σ s * (σ s * w γ) ^ 2 := by
    have moved : D.HodgeNormsComparable ((σ s * w γ) ^ 2) p ((γ.1 * δ.1⁻¹) • p) :=
      (near γ).mul_inv_smul ((near δ).mono (by grw [least γ hγ]))
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun (i, j) =>
      hP.abs_apply_le_of_hodgeNormsComparable _ moved i j
  set C : ℝ := (1 + σ s) * σ s ^ 2 with hC
  have size_le (γ) (hγ : γ ∈ S) : 1 + ‖v γ‖ ≤ w γ ^ 2 * C := by
    nlinarith [entries_le γ hγ, (near γ).one_le]
  calc _ ≤ ∑ γ ∈ S, (C * (1 + ‖v γ‖)⁻¹) ^ (2 * (n * n)) := by
        simp only [show 4 * n ^ 2 = 2 * (2 * (n * n)) by ring, pow_mul _ 2 (2 * _)]
        gcongr with γ hγ
        rw [le_mul_inv_iff₀ (by positivity), inv_pow]
        exact inv_mul_le_of_le_mul₀ (by positivity) (by positivity) (size_le γ hγ)
    _ ≤ C ^ (2 * (n * n)) * 3 ^ (n * n) := by
        simp only [mul_pow, ← Finset.mul_sum]
        gcongr
        simpa using sum_inv_one_add_norm_pow_le (S.map ⟨v, injective⟩)
    _ ≤ _ := by
        simp only [hC, pow_mul]
        (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible exact Nat.cast_nonneg _); positivity; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; positivity)
theorem sum_inv_pow_le (size : D.toLieLattice.SizeIn σ s) (base : ‖D.base‖ ≤ σ s)
    (hy : y ∈ D.domain) (S : Finset Γ) :
    ∑ γ ∈ S, (1 + ‖γ.1 • y‖)⁻¹ ^ (4 * n ^ 2) ≤ σ (s + 26) :=
  ((isShortBasis_one size base_mem_domain).mono (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; positivity))).sum_inv_pow_le
    (by (focus have := (size.rank_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
    (fun γ => hodgeNormsComparable_base size base (act_mem_domain γ.1 hy)) S
theorem exists_sum_inv_pow_le (Γ : Subgroup D.aut) : ∃ B : ℝ, ∀ y ∈ D.domain, ∀ S : Finset Γ,
    ∑ γ ∈ S, (1 + ‖γ.1 • y‖)⁻¹ ^ (4 * n ^ 2) ≤ B :=
  have ⟨_, _, size, base⟩ := D.exists_sizeIn_and_norm_base_le
  ⟨_, fun _ => sum_inv_pow_le size base⟩
theorem sum_peterssonNorm_le_of_norm_le {E : Type} [NormedAddCommGroup E] {f : _ → E} {C : ℝ}
    (size : D.toLieLattice.SizeIn σ s) (base : ‖D.base‖ ≤ σ s) (hk : q + 4 * n ^ 2 ≤ k)
    (growth : ∀ x ∈ D.domain, ‖f x‖ ≤ C * (1 + ‖x‖) ^ q) (hy : y ∈ D.domain) (S : Finset Γ) :
    ∑ γ ∈ S, D.peterssonNorm k f (γ.1 • y) ≤ C * σ (s + 20) ^ k * σ (s + 26) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (growth y hy)) (by positivity)
  have term {x} (hx : x ∈ D.domain) :
      D.peterssonNorm k f x ≤ C * σ (s + 20) ^ k * (1 + ‖x‖)⁻¹ ^ (4 * n ^ 2) := by
    grw [peterssonNorm, growth x hx, ← kernelMetric_mul_le size base hx, inv_pow, mul_pow,
      ← pow_le_pow_right₀ (a := 1 + _) (by simp) hk, pow_add]
    exact le_of_eq (by field)
  grw [← sum_inv_pow_le size base hy S, Finset.mul_sum]
  exact Finset.sum_le_sum fun γ _ => term (act_mem_domain γ.1 hy)
theorem growthLE_le_bounded {S} (subset : S ⊆ D.domain) :
    D.growthLE q ≤ ChartedSet.bounded S D.harishChandraCoord D.kernelMetric q := fun f hf => by
  obtain ⟨C, hC, growth⟩ := exists_nonneg_norm_le_of_mem_growthLE hf
  obtain ⟨b, kernel⟩ := D.exists_kernelMetric_mul_le
  have bound {y} (hy : y ∈ D.domain) : D.peterssonNorm q f y ≤ C * b ^ q := by
    grw [peterssonNorm, growth y hy, ← kernel y hy, mul_assoc, ← mul_pow, mul_comm (1 + _)]
  exact ⟨hf.1.mono subset, _, fun y hy => bound (subset hy)⟩
variable (D) in
def poincareSeries (Γ : Subgroup D.aut) (k : ℕ) (f : (Fin n → ℝ) → ℂ) (y : Fin n → ℝ) :
    ℂ :=
  ∑' γ : Γ, D.slash k (D.realMatrix γ) f y
theorem hasWeight_poincareSeries : D.HasWeight Γ k (D.poincareSeries Γ k f) := by
  refine fun δ hδ y hy => .trans ?_ ((Equiv.mulRight ⟨δ, hδ⟩).tsum_eq _)
  refine tsum_div_const.symm.trans (tsum_congr fun γ => (slash_slash (isRealAut_coe δ) hy).trans ?_)
  simp [realMatrix, Matrix.map_mul_intCast]
theorem HasWeight.poincareSeries_mul (hf : D.HasWeight Γ r f) (hy : y ∈ D.domain) :
    D.poincareSeries Γ (k + r) (h * f) y = D.poincareSeries Γ k h y * f y := by
  simp [poincareSeries, slash_mul_slash, hf _ (Subtype.prop _) hy, tsum_mul_right]
theorem sum_norm_slash_le (hy : y ∈ D.domain) {S : Finset Γ} {C : ℝ}
    (sum_le : ∑ γ ∈ S, D.peterssonNorm k f (γ.1 • y) ≤ C) :
    ∑ γ ∈ S, ‖D.slash k (D.realMatrix γ) f y‖ ≤ C / D.kernelMetric y ^ k := by
  grw [le_div_iff₀ (by positivity [kernelMetric_pos hy]), Finset.sum_mul, ← sum_le]
  exact Finset.sum_le_sum fun γ _ => (peterssonNorm_slash (isRealAut_coe γ.1) hy).le
theorem peterssonNorm_poincareSeries_sub_sum_le (hy : y ∈ D.domain) (A : Finset Γ) {C : ℝ}
    (sum_le : ∀ S : Finset Γ, (∀ γ ∈ S, γ ∉ A) → ∑ γ ∈ S, D.peterssonNorm k f (γ.1 • y) ≤ C) :
    D.peterssonNorm k (D.poincareSeries Γ k f - ∑ δ ∈ A, D.slash k (D.realMatrix δ) f) y ≤ C := by
  refine (le_div_iff₀ (by positivity [kernelMetric_pos hy])).1 ?_
  simpa [poincareSeries] using
    norm_tsum_sub_sum_le A fun S hS => sum_norm_slash_le hy (sum_le S hS)
variable (hk : q + 4 * n ^ 2 ≤ k)
include hk
theorem exists_sum_peterssonNorm_le (hf : f ∈ D.growthLE q) :
    ∃ C : ℝ, ∀ y ∈ D.domain, ∀ S : Finset Γ, ∑ γ ∈ S, D.peterssonNorm k f (γ.1 • y) ≤ C :=
  have ⟨_, _, growth⟩ := exists_nonneg_norm_le_of_mem_growthLE hf
  have ⟨_, _, size, base⟩ := D.exists_sizeIn_and_norm_base_le
  ⟨_, fun _ => sum_peterssonNorm_le_of_norm_le size base hk growth⟩
theorem isHolomorphic_poincareSeries (hf : f ∈ D.growthLE q) :
    D.IsHolomorphic (D.poincareSeries Γ k f) ∧ ∀ (c : D.Chart) p, ∀ y ∈ D.domain,
      HasSum (fun γ : Γ => c.partialDeriv p (D.slash k (D.realMatrix γ) f) y)
        (c.partialDeriv p (D.poincareSeries Γ k f) y) := by
  obtain ⟨C, sum_le⟩ := exists_sum_peterssonNorm_le hk hf
  have continuous : ContinuousOn (fun y => C / D.kernelMetric y ^ k) D.domain :=
    continuousOn_const.div (continuousOn_kernelMetric.pow k) fun _ hy =>
      pow_ne_zero k (NNReal.coe_pos.2 (kernelMetric_pos hy)).ne'
  obtain ⟨holomorphic, termwise⟩ := ChartedSet.isHolomorphic_tsum
    (fun γ : Γ => hf.1.slash (isRealAut_coe γ.1)) continuous fun y hy S =>
      sum_norm_slash_le hy (sum_le y hy S)
  exact ⟨holomorphic, fun c p y hy => termwise c.toChart _ (c.coord_mem hy) _⟩
theorem poincareSeries_mem_boundedForms (hf : f ∈ D.growthLE q) :
    D.poincareSeries Γ k f ∈ D.boundedForms Γ k := by
  obtain ⟨C, sum_le⟩ := exists_sum_peterssonNorm_le hk hf
  refine ⟨(isHolomorphic_poincareSeries hk hf).1, hasWeight_poincareSeries, C, fun y hy => ?_⟩
  simpa using peterssonNorm_poincareSeries_sub_sum_le hy ∅ fun S _ => sum_le y hy S
theorem poincareSeries_apply_mem_growthLE (hG : G ∈ (D.prod D).growthLE q) (hp : p ∈ D.domain) :
    (fun y => D.poincareSeries Γ k (G ∘ Fin.append y) p) ∈ D.growthLE q := by
  obtain ⟨C, growth⟩ := exists_norm_comp_append_le hG
  obtain ⟨σ, s, size, base⟩ := D.exists_sizeIn_and_norm_base_le
  have holomorphic {x} (hx : x ∈ D.domain) : D.IsHolomorphic fun y => G (Fin.append y x) :=
    ⟨fun hβ => hG.1.analyticOnNhd_comp (.append hβ (isHolomorphicMap_const hx))⟩
  refine tsum_mem_growthLE (C := C * σ (s + 20) ^ k * σ (s + 26) / D.kernelMetric p ^ k)
    (fun γ => ?_) fun y hy S => ?_
  · exact (holomorphic (act_mem_domain γ.1 hp)).mul (ChartedSet.isHolomorphic_const _)
  · have sum_le := sum_peterssonNorm_le_of_norm_le size base hk (growth y hy) hp S
    exact (sum_norm_slash_le hp sum_le).trans_eq (by ring)
theorem poincareSeries_eq_sum [Fintype ι] {t : ι → (Fin n → ℝ) → ℂ}
    (ht : ∀ i, D.HasWeight Γ r (t i)) (hF : ∀ i, F i ∈ D.growthLE q)
    (eq : ∀ y ∈ D.domain, h y = ∑ i, F i y * t i y) (hy : y ∈ D.domain) :
    D.poincareSeries Γ (k + r) h y = ∑ i, D.poincareSeries Γ k (F i) y * t i y := by
  have term (γ : Γ) := calc D.slash (k + r) (D.realMatrix γ) h y
    _ = ∑ i, D.slash (k + r) (D.realMatrix γ) (F i * t i) y := by
        simpa [slash, ← Finset.sum_div] using! (have eqStep1 := eq _ (act_mem_domain γ.1 hy); congr(($eqStep1) / _))
    _ = ∑ i, D.slash k (D.realMatrix γ) (F i) y * t i y := by simp [slash_mul_slash, ht _ γ γ.2 hy]
  simp only [poincareSeries, ← tsum_mul_right, term]
  refine Summable.tsum_finsetSum fun i _ => .mul_right _ (.of_norm ?_)
  obtain ⟨_, sum_le⟩ := exists_sum_peterssonNorm_le hk (hF i)
  exact summable_of_sum_le (fun _ => norm_nonneg _) fun S => sum_norm_slash_le hy (sum_le y hy S)
theorem poincareSeries_sum_smul [Fintype ι] (hF : ∀ i, F i ∈ D.growthLE q) (b : ι → ℂ)
    (hy : y ∈ D.domain) :
    D.poincareSeries Γ k (∑ i, b i • F i) y = ∑ i, b i * D.poincareSeries Γ k (F i) y := by
  simpa [mul_comm] using poincareSeries_eq_sum hk (one_mem_automorphicForms.2.smul <| b ·) hF
    (h := ∑ i, b i • F i) (by simp [mul_comm]) hy
end HermitianDatum
end
end

-- Lib.Automorphic.Holomorphic.Ring
section
open Matrix Filter Topology
noncomputable section
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {f : (Fin n → ℝ) → ℂ} {y : Fin n → ℝ}
namespace Chart
variable (c : D.Chart)
def riemannDomain : RiemannDomain D.domain (Fin D.dim → ℂ) :=
  ⟨fun y => c.coord y, c.isOpenEmbedding_coord.isLocalHomeomorph⟩
theorem sheet_eventuallyEq (y : D.domain) :
    Subtype.val ∘ c.riemannDomain.sheet y =ᶠ[𝓝 (c.coord y)] c.point := by
  filter_upwards [c.riemannDomain.eventually_apply_sheet y] with v coord_eq
  exact (c.point_coord (Subtype.prop _)).symm.trans (congrArg _ coord_eq)
theorem restrict_mem_holomorphic_iff :
    D.restrict f ∈ c.riemannDomain.holomorphic ↔ D.IsHolomorphic f := by
  have sheet (y : D.domain) : AnalyticAt ℂ (D.restrict f ∘ c.riemannDomain.sheet y) (c.coord y) ↔
      AnalyticAt ℂ (f ∘ c.point) (c.coord y) :=
    analyticAt_congr ((c.sheet_eventuallyEq y).fun_comp f)
  rw [IsHolomorphic, c.isHolomorphic_iff]
  refine ⟨fun hf v hv => ?_, fun hf y => (sheet y).2 (hf _ (c.coord_mem y.2))⟩
  simpa only [c.coord_point hv] using (sheet ⟨_, c.point_mem hv⟩).1 (hf _)
end Chart
theorem restrict_surjective : Function.Surjective D.restrict :=
  Subtype.val_injective.surjective_comp_right
variable (D) in
def riemannDomain : RiemannDomain D.domain (Fin D.dim → ℂ) := D.fixedChart.riemannDomain
abbrev holomorphic : Subalgebra ℂ (D.domain → ℂ) := D.riemannDomain.holomorphic
theorem restrict_mem_holomorphic : D.restrict f ∈ D.holomorphic ↔ D.IsHolomorphic f :=
  D.fixedChart.restrict_mem_holomorphic_iff
variable (D) in
open scoped Classical in
def toHolomorphic (f : (Fin n → ℝ) → ℂ) : D.holomorphic :=
  if hf : D.restrict f ∈ D.holomorphic then ⟨_, hf⟩ else 0
abbrev evalAtPoint (y : D.domain) : D.holomorphic →ₐ[ℂ] ℂ := D.holomorphic.eval y
theorem toHolomorphic_eq_of_forall_apply_eq {F : D.holomorphic} (eq : ∀ y : D.domain, F.1 y = f y) :
    D.toHolomorphic f = F := by
  obtain ⟨F, hF⟩ := F
  obtain rfl : F = D.restrict f := funext eq
  exact dite_eq_left hF
theorem val_toHolomorphic (hf : D.IsHolomorphic f) : (D.toHolomorphic f).1 = D.restrict f :=
  congrArg Subtype.val (dite_eq_left (restrict_mem_holomorphic.2 hf))
theorem toHolomorphic_apply (hf : D.IsHolomorphic f) (y : D.domain) :
    (D.toHolomorphic f).1 y = f y :=
  congrFun (val_toHolomorphic hf) y
theorem exists_isHolomorphic_apply_eq (F : D.holomorphic) :
    ∃ f, D.IsHolomorphic f ∧ ∀ y : D.domain, F.1 y = f y :=
  have ⟨f, eq⟩ := restrict_surjective F.1
  ⟨f, restrict_mem_holomorphic.1 (eq ▸ F.2), congrFun eq.symm⟩
variable {Γ : Subgroup D.aut} {w : ℕ} {κ : Type} {θ : (Fin n → ℝ) → κ → ℂ}
variable (D Γ w) in
def formSpace : Submodule ℂ D.holomorphic :=
  (((D.automorphicForms Γ w).map D.restrict.toLinearMap).comap D.holomorphic.val.toLinearMap).copy
    {F | ∃ f ∈ D.automorphicForms Γ w, D.restrict f = F} rfl
instance : SetLike.GradedMonoid (D.formSpace Γ) where
  one_mem := ⟨1, one_mem_automorphicForms, rfl⟩
  mul_mem _ _ _ _ :=
    fun ⟨f, hf, eq⟩ ⟨g, hg, eq'⟩ => ⟨f * g, mul_mem_automorphicForms hf hg, congr($eq * $eq')⟩
variable (D θ) in
def holomorphicComponent (i : κ) : D.holomorphic := D.toHolomorphic (θ · i)
theorem toHolomorphic_mem_formSpace (hf : f ∈ D.automorphicForms Γ w) :
    D.toHolomorphic f ∈ D.formSpace Γ w :=
  ⟨f, hf, (val_toHolomorphic hf.1.1).symm⟩
theorem evalAtPoint_comp_holomorphicComponent (hθ : ∀ i, D.IsHolomorphic (θ · i)) (x : D.domain) :
    evalAtPoint x ∘ D.holomorphicComponent θ = θ x :=
  funext fun j ↦ toHolomorphic_apply (hθ j) x
theorem aeval_holomorphicComponent_apply (hθ : ∀ i, D.IsHolomorphic (θ · i))
    (P : MvPolynomial _ ℂ) (x : D.domain) :
    (P.aeval (D.holomorphicComponent θ)).1 x = P.eval (θ x) :=
  evalAtPoint_comp_holomorphicComponent hθ x ▸ P.comp_aeval_apply _ (evalAtPoint x)
theorem aeval_holomorphicComponent_mem_formSpace (hθ : ∀ i, (θ · i) ∈ D.automorphicForms Γ w) {j}
    {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous j) :
    P.aeval (D.holomorphicComponent θ) ∈ D.formSpace Γ (w * j) :=
  ⟨_, eval_mem_automorphicForms hθ hP, .symm <| funext <|
    aeval_holomorphicComponent_apply (isHolomorphic_of_mem_automorphicForms <| hθ ·) P⟩
namespace Chart
variable (c : D.Chart)
theorem holomorphic_eq : D.holomorphic = c.riemannDomain.holomorphic := by
  ext F
  obtain ⟨f, rfl⟩ := restrict_surjective F
  rw [c.restrict_mem_holomorphic_iff, restrict_mem_holomorphic]
def derivation (p : Fin D.dim) : Derivation ℂ D.holomorphic D.holomorphic :=
  let e := Subalgebra.equivOfEq _ _ c.holomorphic_eq
  let δ := c.riemannDomain.derivation (Pi.single p 1)
  .mk' (e.symm.toLinearMap ∘ₗ δ ∘ₗ e.toLinearMap) (by simp)
theorem isCommuting_derivation : Derivation.IsCommuting c.derivation :=
  fun _ _ F ↦ Subtype.ext (funext fun _ ↦ (c.holomorphic_eq.le F.2).fderiv_fderiv_comm ..)
theorem derivation_apply_eq_partialDeriv {F : D.holomorphic}
    (eq : ∀ y : D.domain, F.1 y = f y) (q : Fin D.dim) (y : D.domain) :
    (c.derivation q F).1 y = c.partialDeriv q f y := by
  obtain ⟨F, hF⟩ := F
  obtain rfl : F = D.restrict f := funext eq
  exact (have eqStep1 := ((c.sheet_eventuallyEq y).fun_comp f).fderiv_eq; congr(($eqStep1) _))
end Chart
end HermitianDatum
end
end

-- Lib.Lie.TorusNorm.Denominator
section
open Matrix NumberField
namespace HermitianDatum
variable {n N : ℕ} {D : HermitianDatum n} {F : Type} [Field F] [NumberField F] {h : Fin n → F}
  {u : Fˣ}
theorem IsTorusAt.isHecke_torusNorm {𝔷 x} (torus : D.IsTorusAt 𝔷 x) (mem : h ∈ 𝔷.piBaseChange F)
    (graded : D.IsBoundedGrading 1 h) (N_pos : 0 < N) (hu : IsIntegral ℤ (N * u.1))
    (hu' : IsIntegral ℤ (N * u.1⁻¹)) :
    letI q := (2 * (n + 1)).factorial * (D.killing ℤ).det.natAbs * D.den 𝔷.centralizer
    D.IsHecke ((q ^ 4 * N) ^ Module.finrank ℚ F) (D.torusNorm h u) := by
  set q := (2 * (n + 1)).factorial * (D.killing ℤ).det.natAbs * D.den 𝔷.centralizer
  have hh := graded.mem_cocharacters mem
  have q_pos : 0 < q := by
    positivity [D.isKilling.det_ne_zero, (D.proj 𝔷.centralizer).den_pos]
  refine ⟨by positivity, (torus.torusNorm_fixes hh u).2, fun l _ ↦ ?_⟩
  obtain ⟨v⟩ : Nonempty (PadicPlace l) := inferInstance
  have good : D.HasGoodReductionUpTo v.abs (n + 1) (v.abs q)⁻¹ :=
    .of_factorial_mul_det_killing_dvd (by omega) q_pos (dvd_mul_right ..)
  let b := (v.abs q)⁻¹ ^ 4 * (v.abs N)⁻¹ ^ 1
  have factor (φ : F →+* ℂ) :
      v.abs.IsBoundedWithInverse b (D.gradingCocharacter (φ ∘ h) (u.map φ)) := by
    have h_le : v.abs.supNorm (φ ∘ h) ≤ (v.abs q)⁻¹ :=
      (torus.supNorm_le_inv_abs_of_mem_cocharacters v ((comp_mem_cocharacters_iff φ).2 hh)).trans
        (v.inv_abs_le_of_dvd (by simp [q, mul_assoc]) q_pos)
    have le_inv {x : F} (hx : IsIntegral ℤ (N * x)) : v.abs (φ x) ≤ (v.abs N)⁻¹ :=
      v.abs_le_inv_of_isIntegral N_pos (by simpa using map_isIntegral_int φ hx)
    exact good.isBoundedWithInverse_gradingCocharacter h_le (graded.comp φ) le_add_self
      (le_inv hu) (by simpa using le_inv hu')
  have product : v.abs.IsBoundedWithInverse (∏ _ : F →+* ℂ, b)
      ((D.torusNorm h u).map (Rat.castHom ℂ)) :=
    torus.torusNorm_induction hh u (r := fun g b ↦ v.abs.IsBoundedWithInverse b g)
      ⟨v.abs.matrixNorm_one_le, v.abs.matrixNorm_one_le⟩ fun φ _ _ ↦ (factor φ).mul
  have extends_abs : ((D.torusNorm h u).toPadic l).map v.ofPadic =
      (D.torusNorm h u).map (Rat.castHom ℂ) := Units.ext (by ext; simp)
  rw [← extends_abs, v.isBoundedWithInverse_map_ofPadic] at product
  exact product.mono (by simp [b, Embeddings.card, ← v.abs_ofPadic, mul_pow, mul_comm])
end HermitianDatum
end

-- Lib.Lie.Automorphism.Centralizer
section
open Matrix Complex NumberField ComplexEmbedding
open scoped Real
variable {n s : ℕ} {τ : GrowthScale}
namespace HermitianDatum
variable {D : HermitianDatum n} {y : Fin n → ℝ}
namespace IsTorusAt
variable {𝔷} (torus : D.IsTorusAt 𝔷 y) (hτ : τ.DimAbsorbs (2 ^ ·)) (disc : D.DiscrLE τ s)
  (den : D.den 𝔷.centralizer ≤ τ s) (y_mem : y ∈ 𝔷.realSpan)
include torus hτ disc den
theorem torusNorm_mem_autDenLE_of_house_le {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K ≤ τ.dim (s + 25)) {h} (mem : h ∈ 𝔷.piBaseChange K)
    (graded : D.IsBoundedGrading 1 h) {u : Kˣ} (integral : IsIntegral ℤ u.1)
    (u_le : house u.1 ≤ τ (s + 55)) : D.torusNorm h u ∈ D.autDenLE (τ (s + 95)) := by
  obtain ⟨N, pos, ⟨v, eq⟩, N_le⟩ := exists_dvd_natCast_le_pow (z := ⟨u.1, integral⟩)
    (RingOfIntegers.coe_ne_zero_iff.1 u.ne_zero) u_le
  replace N_le : N ≤ τ (s + 56) := Nat.cast_le.1 (N_le.trans (by (focus have := (hK); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact Nat.cast_nonneg _)))))
  have inverse : IsIntegral ℤ (N * u.1⁻¹) := by
    simpa [show (N : K) = u * v from congr(($eq : K)), mul_right_comm _ (v : K)]
      using v.isIntegral_coe
  let q := (2 * (n + 1)).factorial * (D.killing ℤ).det.natAbs * D.den 𝔷.centralizer
  have le : (q ^ 4 * N) ^ Module.finrank ℚ K ≤ τ (s + 95) := by
    unfold q
    (focus have := (hK); have := (N_le); have := (den); have := (disc.dim_le); have := (disc.natAbs_det_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.factorial_le); (with_reducible apply GrowthScale.DimAbsorbs.mul_le_dim_add_two ‹_›); exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  exact (torus.isHecke_torusNorm mem graded pos (.mul (isIntegral_natCast N) integral)
    inverse).mem_autDenLE le
include y_mem
theorem exists_isHecke_eq_innerAut_mul_cartanInvolution : ∃ α ∈ D.autDenLE (τ (s + 95)), ∃ c,
    α.1.map (↑) = D.innerAut ℝ c * D.cartanInvolution y ∧ D.hodgeNormSq y c ≤ (τ s : ℝ)⁻¹ ^ 2 := by
  classical
  obtain ⟨K, hK, h, mem, graded, h_eq⟩ := torus.exists_isSmallNumberField hτ disc den
    (hodgeCocharacter_mem_complexSpan_iff.2 y_mem) (isBoundedGrading_hodgeCocharacter torus.mem)
    (by (focus exact GrowthScale.le_dim_of_le_add_two (by omega)))
  have := hK.numberField
  have hh := graded.mem_cocharacters mem
  let ι := algebraMap K ℂ
  let ψ : (K →+* ℂ) → ℝ := Pi.single ι (π / 2) - Pi.single (conjugate ι) (π / 2)
  have odd (φ) : ψ (conjugate φ) = -ψ φ := by
    simp [ψ, Pi.single_apply, (involutive_conjugate K).eq_iff]
  have axis : rotationAxis h ψ = π • y := by
    ext
    simp [ψ, ι, rotationAxis, torus.conjugate_comp hh, h_eq, hodgeCocharacter_apply, ← add_mul]
  obtain ⟨u, integral, u_le, θ, polar, near : ‖θ - ψ‖ ≤ (τ (s + 40) : ℝ)⁻¹⟩ :=
    (hK.mono (t := s + 40) (by omega)).exists_polar_norm_sub_le odd
  have below : D.torusNorm h u ∈ D.autDenLE (τ (s + 95)) :=
    torus.torusNorm_mem_autDenLE_of_house_le hτ disc den hK.finrank_le mem graded integral u_le
  let c := rotationAxis h (θ - ψ)
  have commute : ⁅c, y⁆ = 0 := lie_eq_zero_comm.1 (torus.lie_rotationAxis hh _)
  refine ⟨D.torusNorm h u, below, c, ?_, ?_⟩
  · calc _ = D.innerAut ℝ (c + π • y) := by
          simp [torus.map_torusNorm_eq_innerAut hh polar, c, axis]
      _ = _ := by
          rw [D.innerAut_add_of_commute (by simp [commute]),
            D.innerAut_pi_smul (mem_periodPoints torus.mem).1]
  · calc _ ≤ (n * Module.finrank ℚ K * (τ (s + 40) : ℝ)⁻¹) ^ 2 := by
          grw [torus.hodgeNormSq_rotationAxis_le hh graded, near]
      _ ≤ _ := by grw [GrowthScale.mul_inv_le_inv (s := s) (by (focus have := (hK.finrank_le); have := (disc.dim_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))))]
end IsTorusAt
theorem exists_mem_rationalGroup_ad_mem_adjoin {a} (hy : y ∈ D.domain) (mem : a ∈ D.stabilizer y) :
    ∃ α ∈ D.rationalGroup, α • y = y ∧ D.ad ℚ a ∈ Algebra.adjoin ℚ {α.1} := by
  have line := isTorusAt_span hy mem
  have torus := line.centralizer_centralizer
  let τ := Size.𝒮
  obtain ⟨s, disc, den⟩ :=
    ((D.eventually_discrLE τ).and (τ.eventually_le (D.den (ℚ ∙ a).centralizer))).exists
  obtain ⟨K, hK, h, h_mem, graded,
      generates : (ℚ ∙ a).complexSpan ≤ D.polynomialsIn (D.ad ℂ (algebraMap K ℂ ∘ h))⟩ :=
    line.exists_isSmallNumberField_le_polynomialsIn Size.absorbs_ack.dimAbsorbs.two_pow_of_ack disc
      (mod_cast den)
  have := hK.numberField
  obtain ⟨u, -, -, independent⟩ := hK.exists_independent
  let α := D.torusNorm h u
  have hh := graded.mem_cocharacters h_mem
  obtain ⟨fixes : α • y = y, rational : α ∈ D.rationalGroup⟩ := torus.torusNorm_fixes hh u
  have complex : D.ad ℂ (algebraMap ℚ ℂ ∘ a) ∈ Algebra.adjoin ℂ {α.1.map ((↑) : ℚ → ℂ)} :=
    Algebra.adjoin_singleton_le (torus.ad_mem_adjoin_torusNorm hh independent _)
      (generates (Submodule.algebraMap_comp_mem_piBaseChange_iff.2 (by simp)))
  exact ⟨α, rational, fixes,
    mem_adjoin_of_map_mem ℂ (by rwa [D.map_ad, Set.image_singleton])⟩
end HermitianDatum
end

-- Lib.Hermitian.Automorphism.RealApproximation
section
open Matrix Real
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {s : ℕ} {x y : Fin n → ℝ}
variable (size : D.SizeIn σ s) (hσ : σ.DimAbsorbs (2 ^ ·)) (hy : y ∈ D.domainNormLE (σ s))
include size hσ hy
theorem exists_isHecke_near_cartanInvolution : ∃ α ∈ D.autDenLE (σ (s + 175)),
    ∃ a b, α.1.map (↑) = D.innerAut ℝ a * D.innerAut ℝ b * D.cartanInvolution y ∧
      D.hodgeNormSq y a ≤ (σ s : ℝ)⁻¹ ^ 2 ∧ D.hodgeNormSq y b ≤ (σ s : ℝ)⁻¹ ^ 2 := by
  let r := (σ (s + 5) : ℝ)⁻¹
  obtain ⟨p, -, near, C, torus : D.IsTorusAt C p, cartan : D.IsCartanIn ⊤ C,
      small : C.SpanSizeLE (σ (s + 61))⟩ :=
    (isNormalisedSubalgebra_top hy.1).exists_isTorusAt (size.mono (s.le_add_right 5))
      Submodule.spanSizeLE_top
  replace near : D.HodgeNormsComparable (1 + r) y p := (near (by (focus have := (hy.2); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))).symm
  have p_mem : p ∈ C.realSpan := torus.mem_realSpan cartan (by simp)
  have den : D.den C.centralizer ≤ σ (s + 80) := (size.mono le_self_add).den_centralizer_le small
  obtain ⟨α, hα, c, eq, short : D.hodgeNormSq p c ≤ (σ (s + 80) : ℝ)⁻¹ ^ 2⟩ :=
    torus.exists_isHecke_eq_innerAut_mul_cartanInvolution hσ ((size.discrLE hσ).mono (by omega))
      den p_mem
  obtain ⟨H, hH, p_eq, H_le⟩ := near.exists_eq_innerAut_mulVec
  refine ⟨α, hα, c, (2 : ℝ) • H, ?product, ?first, ?second⟩
  case product =>
    rw [eq, p_eq, D.cartanInvolution_innerAut_mulVec (mem_periodPoints hy.1) hH, mul_assoc]
  case first =>
    calc _ ≤ ((1 + 1) * (σ (s + 80) : ℝ)⁻¹) ^ 2 := by
          grw [near.le, short, mul_pow, show r ≤ 1 from σ.inv_le_one _]
      _ ≤ _ := by grw [σ.mul_inv_le_inv (s := s) (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))]
  case second =>
    calc _ ≤ (2 * n * r) ^ 2 := by
          grw [hodgeNormSq_smul_eq, H_le, add_sub_cancel_left, mul_pow, mul_pow, mul_assoc,
            ← Nat.cast_pow, ← Nat.le_self_pow two_ne_zero]
      _ ≤ _ := by grw [σ.mul_inv_le_inv (s := s) (by (focus have := (size.rank_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))))]
theorem exists_isHecke_mulVec_near (hx : x ∈ D.domainNormLE (σ s)) :
    ∃ α ∈ D.autDenLE (σ (s + 190)), D.HodgeNormsComparable (1 + (σ s : ℝ)⁻¹) (α • x) y := by
  obtain ⟨m, hm, rfl⟩ := exists_midpoint hy.1 hx.1
  have far : D.HodgeNormsComparable (σ (s + 12)) y (D.cartanInvolution m *ᵥ y) :=
    (hodgeNormsComparable_mul_one_add_norm size hy.1 hx.1).mono (by (focus have := (hx.2); have := (hy.2); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity)))
  have half : D.HodgeNormsComparable (σ (s + 12)) y m :=
    (far.half hm rfl).mono (sqrt_le_self_iff.2 (.inr far.one_le))
  have m_le : ‖m‖ ≤ σ (s + 15) :=
    (half.norm_right_le_mul_one_add_norm_left size).trans (by (focus have := (hy.2); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))))
  obtain ⟨α, hα, a, b, eq, a_le, b_le⟩ :=
    exists_isHecke_near_cartanInvolution (size.mono le_self_add) hσ ⟨hm, m_le⟩
  let ε := σ (s + 12) * (σ (s + 15) : ℝ)⁻¹
  have moves {v} (le : D.hodgeNormSq m v ≤ (σ (s + 15) : ℝ)⁻¹ ^ 2) :
      D.HodgeNormsComparable ε.exp y (D.innerAut ℝ v *ᵥ y) :=
    hodgeNormsComparable_innerAut_of_hodgeNormSq_le hy.1 (by positivity)
      (by grw [half.le, le, mul_pow])
  have both : D.HodgeNormsComparable (ε.exp * ε.exp) y (D.innerAut ℝ a *ᵥ D.innerAut ℝ b *ᵥ y) :=
    (moves a_le).trans ((moves b_le).mulVec (isRealAut_innerAut a))
  have tiny : 2 * |ε + ε| ≤ (σ s : ℝ)⁻¹ := by
    grw [abs_of_nonneg (by positivity), ← add_mul, ← mul_assoc,
      σ.mul_inv_le_inv (s := s) (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))]
  have exp_le : |(ε + ε).exp - 1| ≤ 2 * |ε + ε| :=
    abs_exp_sub_one_le (by linarith [σ.inv_le_one s, abs_nonneg (ε + ε)])
  refine ⟨α, hα, ?_⟩
  rw [rat_smul_def, eq, ← mulVec_mulVec, ← mulVec_mulVec,
    D.cartanInvolution_mulVec_mulVec (mem_periodPoints hm)]
  exact both.symm.mono (by linarith [le_of_abs_le exp_le, exp_add ε ε])
omit size hσ hy in
open Filter Topology in
theorem denseRange_ratAct (y : D.domain) :
    DenseRange fun g : D.rationalGroup ↦ (⟨g.1 • y, g.2.mapsTo y.2⟩ : D.domain) := by
  obtain ⟨y, hy⟩ := y
  refine Subtype.dense_iff.2 fun x hx ↦ ?_
  have limit : Tendsto (D.innerAut ℝ · *ᵥ x) (𝓝 0) (𝓝 x) :=
    (D.continuous_innerAut.matrix_mulVec continuous_const).tendsto' _ _ (by simp [D.innerAut_zero])
  refine mem_closure_of_frequently_of_tendsto
    (Metric.nhds_basis_closedBall.frequently_iff.2 fun ε pos ↦ ?_) limit
  let σ := Size.𝒮
  obtain ⟨s, ⟨size, inv_le : ε⁻¹ ≤ σ s⟩, x_le : ‖x‖ ≤ σ s, y_le : ‖y‖ ≤ σ s⟩ :=
    (((D.eventually_sizeLE σ).and (σ.eventually_le _)).and
      ((σ.eventually_le _).and (σ.eventually_le _))).exists
  obtain ⟨g, ⟨rational, -⟩, near : D.HodgeNormsComparable (1 + (σ (s + 12) : ℝ)⁻¹) (g • y) x⟩ :=
    exists_isHecke_mulVec_near (size.sizeIn.mono le_self_add)
      Size.absorbs_ack.dimAbsorbs.two_pow_of_ack ⟨hx, x_le.trans (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))⟩
      ⟨hy, y_le.trans (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))⟩
  obtain ⟨H, -, eq, H_le⟩ := near.symm.exists_eq_innerAut_mulVec
  refine ⟨H, mem_closedBall_zero_iff.2 ?_, _, ⟨⟨g, rational⟩, rfl⟩, eq⟩
  calc ‖H‖ ≤ σ (s + 9) * (1 + ‖x‖) * (σ (s + 12) : ℝ)⁻¹ :=
        norm_le_of_hodgeNormSq_le size.sizeIn hx (by positivity) (by simpa using H_le)
    _ ≤ (σ s : ℝ)⁻¹ := σ.mul_inv_le_inv (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
    _ ≤ ε := inv_le_of_inv_le₀ pos inv_le
end HermitianDatum
end

-- Lib.Automorphic.Cusp.Growth
section
open Matrix Complex Filter Topology SeveralVariables
open scoped Matrix.Norms.Operator
noncomputable section
namespace HermitianDatum
variable {n k : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {x y : Fin n → ℝ}
  {f : (Fin n → ℝ) → ℂ}
namespace Cusp
variable (a : D.Cusp) {z : Fin a.m → ℂ}
theorem isPolyBounded_translation {l : Filter (Fin a.m → ℂ)} :
    IsPolyBounded l a.translation id :=
  have linear : IsPolyBounded l (fun z => D.ad ℂ (a.combination z)) id :=
    ((D.ad ℂ ∘ₗ a.combination).restrictScalars ℝ).isPolyBounded
  ((linear.norm.add (isPolyBounded_const 1)).pow 2).of_le (.of_forall a.norm_translation_le)
theorem isPolyBounded_automorphyFactor {l : Filter (Fin a.m → ℂ)} :
    IsPolyBounded l (fun z => D.automorphyFactor (a.translation z) x) id := by
  have entry (i j) : IsPolyBounded l (a.translation · i j) id :=
    a.isPolyBounded_translation.norm.of_le (.of_forall fun _ => norm_apply_le_linfty_opNorm ..)
  have linear (p : _ × _) :
      IsPolyBounded l (fun z => (D.coframe * (a.translation z * D.hodgeFrame x)) p.1 p.2) id := by
    simp only [Matrix.mul_apply]
    refine IsPolyBounded.sum fun j _ => IsPolyBounded.const_mul ?_ _
    refine IsPolyBounded.sum fun k _ => (entry j k).mul (isPolyBounded_const _)
  simpa [eval_det_mvPolynomialX] using!
    (IsPolyBounded.pi linear).aeval_mvPolynomial (mvPolynomialX _ _ ℂ).det
variable {a}
theorem isTranslate_translate (hx : x ∈ D.domain) (hz : ∀ j, 0 ≤ (z j).im) :
    D.IsTranslate (a.translation z) x (D.translate (a.translation z) x) :=
  have ⟨_, hy⟩ := a.exists_isTranslate z hz x hx
  hy.translate_eq ▸ hy
section Family
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {β : E → Fin n → ℝ} {e : E}
  {ζ : E → Fin a.m → ℂ} (hβ : D.IsHolomorphicMap β {e}) (hζ : AnalyticAt ℂ ζ e)
include hβ hζ
theorem isHolomorphicMap_translate (hy : D.IsTranslate (a.translation (ζ e)) (β e) y) :
    D.IsHolomorphicMap (fun e => D.translate (a.translation (ζ e)) (β e)) {e} :=
  let B (e) i j := (a.translation (ζ e) * D.hodgeFrame (β e)) i j
  have frame : AnalyticAt ℂ B e := analyticAt_matrix_iff_pi.1
    (((a.analyticAt_translation _).comp hζ).matrix_mul (hβ.analyticAt_hodgeFrame rfl))
  have point : D.IsHolomorphicMap (fun B => D.framePoint (of B)) {B e} :=
    (framePoint_eq_and_isHolomorphicMap hy.isFrame).2
  point.comp (forall_eq.2 frame) (Set.mapsTo_singleton.2 rfl)
variable (a) in
theorem analyticAt_automorphyFactor :
    AnalyticAt ℂ (fun e => D.automorphyFactor (a.translation (ζ e)) (β e)) e :=
  hβ.analyticOnNhd_automorphyFactor (fun i j => forall_eq.2 <|
    analyticAt_matrix_iff.1 ((a.analyticAt_translation _).comp hζ) i j) e rfl
end Family
theorem isPolyBounded_translate (hx : x ∈ D.domain) :
    IsPolyBounded (𝓟 {z | ∀ j, 0 ≤ (z j).im}) (fun z => D.translate (a.translation z) x) id := by
  obtain ⟨b, kernel⟩ := D.exists_kernelMetric_mul_le
  let J (z) := ‖D.automorphyFactor (a.translation z) x‖
  have factor :
      IsPolyBounded (𝓟 {z | ∀ j, 0 ≤ (z j).im}) J id := a.isPolyBounded_automorphyFactor.norm
  refine (factor.const_mul (b / D.kernelMetric x)).of_le (eventually_principal.2 fun z hz => ?_)
  set y := D.translate (a.translation z) x
  have hy : D.IsTranslate (a.translation z) x y := isTranslate_translate hx hz
  rw [div_mul_eq_mul_div, le_div_iff₀ (mod_cast kernelMetric_pos hx)]
  calc ‖y‖ * D.kernelMetric x ≤ (1 + ‖y‖) * (D.kernelMetric y * J z) := by
        grw [a.kernelMetric_le_mul_norm_automorphyFactor hz hy, ← zero_le_one, zero_add]
    _ ≤ b * J z := by grw [← mul_assoc, mul_comm (1 + _), kernel y hy.1]
variable (a) in
def slashValue (k : ℕ) (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (z : Fin a.m → ℂ) : ℂ :=
  f (D.translate (a.translation z) x) *
    (D.kernelMetric x / D.automorphyFactor (a.translation z) x) ^ k
theorem peterssonNorm_eq_norm_slashValue_mul {t} {P : D.Polydisc x} {l}
    (eq : a.combination t = P.combination l) (pos : ∀ j, 0 < 1 + l j)
    (hy : D.IsTranslate (a.translation z) x y) (ht : ∀ j, (z j).im = t j) :
    D.peterssonNorm k f y = ‖a.slashValue k f x z‖ * P.volumeFactor (1 + l ·) ^ k := by
  have metric : D.kernelMetric y = D.kernelMetric x * P.volumeFactor (1 + l ·) /
      ‖D.automorphyFactor (a.translation z) x‖ :=
    eq_div_of_mul_eq (norm_ne_zero_iff.2 hy.automorphyFactor_ne_zero)
      (kernelMetric_mul_norm_automorphyFactor eq pos hy ht)
  simp [peterssonNorm, slashValue, hy.translate_eq, metric, mul_pow, div_pow, field]
theorem norm_slashValue_le_peterssonNorm (hz : ∀ j, 0 ≤ (z j).im)
    (hy : D.IsTranslate (a.translation z) x y) :
    ‖a.slashValue k f x z‖ ≤ D.peterssonNorm k f y := by
  have metric : D.kernelMetric x / ‖D.automorphyFactor (a.translation z) x‖ ≤ D.kernelMetric y :=
    div_le_of_le_mul₀ (norm_nonneg _) (by positivity)
      (a.kernelMetric_le_mul_norm_automorphyFactor hz hy)
  grw [peterssonNorm, ← metric]
  simp [slashValue, hy.translate_eq]
theorem analyticAt_slashValue {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {e : E}
    {ζ : E → Fin a.m → ℂ} (hx : x ∈ D.domain) (hζ : AnalyticAt ℂ ζ e) (upper : ∀ j, 0 ≤ (ζ e j).im)
    (value : AnalyticAt ℂ (fun e => f (D.translate (a.translation (ζ e)) x)) e) :
    AnalyticAt ℂ (fun e => a.slashValue k f x (ζ e)) e :=
  value.mul <| .pow (analyticAt_const.div
    (a.analyticAt_automorphyFactor (isHolomorphicMap_const hx) hζ)
    (isTranslate_translate hx upper).automorphyFactor_ne_zero) k
theorem differentiableAt_slashValue (hf : D.IsHolomorphic f) (hx : x ∈ D.domain)
    (hz : ∀ j, 0 ≤ (z j).im) : DifferentiableAt ℂ (a.slashValue k f x) z :=
  have orbit := isHolomorphicMap_translate (isHolomorphicMap_const hx) analyticAt_id
    (isTranslate_translate (a := a) hx hz)
  (analyticAt_slashValue hx analyticAt_id hz (hf.analyticOnNhd_comp orbit z rfl)).differentiableAt
variable [Γ.FiniteIndex] {e : Fin a.m → ℕ}
variable (a e) in
theorem exists_slashValue_add_eq (hf : D.HasWeight Γ k f) (hx : x ∈ D.domain) :
    ∃ i ∈ Set.Ioc 0 Γ.index, ∀ ζ : ℂ, 0 ≤ ζ.im →
      a.slashValue k f x (fun j => (ζ + (2 * i : ℝ)) * e j) = a.slashValue k f x (ζ * e ·) := by
  obtain ⟨γ, -, eq⟩ := a.exists_mem_congruenceSubgroup_eq_translation 1 (e ·)
  obtain ⟨i, pos, le, mem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero Γ.index_ne_zero γ
  refine ⟨i, ⟨pos, le⟩, fun ζ hζ => ?_⟩
  have shift : (a.translation fun j => (ζ + (2 * i : ℝ)) * e j) =
      (γ ^ i).1.1.map (↑) * a.translation (ζ * e ·) := by
    rw [show (γ ^ i).1.1.map ((↑) : ℤ → ℂ) = γ.1.1.map (↑) ^ i from
      γ.1.1.map_pow (Int.castRingHom ℂ) i, eq, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
    congr 1 with j
    simp
    ring
  obtain ⟨y, hy⟩ := a.exists_isTranslate (ζ * e ·) (fun j => by simpa using by positivity) x hx
  have moved := isTranslate_act (γ ^ i) hy.1
  let J := D.automorphyFactor ((γ ^ i).1.1.map (↑)) y
  have ne : J ≠ 0 := moved.automorphyFactor_ne_zero
  calc _ = J ^ k * f y *
        (D.kernelMetric x / (J * D.automorphyFactor (a.translation (ζ * e ·)) x)) ^ k := by
        rw [slashValue, shift, (hy.trans moved).translate_eq, hf.apply_act mem hy.1,
          hy.automorphyFactor_mul]
    _ = _ := by simp [slashValue, hy.translate_eq, div_pow, mul_pow, field]
theorem peterssonNorm_le_exp (hk : 0 < k) (hf : f ∈ D.boundedForms Γ k) {M : ℝ}
    (bound : ∀ y ∈ D.domain, D.peterssonNorm k f y ≤ M) (hx : x ∈ D.domain) (he : e ≠ 0) {t : ℝ}
    (ht : 0 < t) : D.peterssonNorm k f (D.translate (a.translation (I * t * e ·)) x) ≤
      2 ^ (n * k) * M * Real.exp (-(t / Γ.index)) := by
  obtain ⟨P, l, eq, hl⟩ := a.exists_polydisc hx (t := (e ·)) (by simp)
  let z (ζ : ℂ) (j) := ζ * e j
  let F (ζ) := a.slashValue k f x (z ζ)
  let V (s : ℝ) := P.volumeFactor (1 + s * l ·)
  have upper {ζ : ℂ} (hζ : 0 ≤ ζ.im) (j) : 0 ≤ (z ζ j).im := by simpa [z] using by positivity
  have pos {s : ℝ} (hs : 0 ≤ s) (j) : 0 < 1 + s * l j := by positivity [hl j]
  have V_pos {s : ℝ} (hs : 0 ≤ s) : 0 < V s ^ k := pow_pos (P.volumeFactor_pos (pos hs)) k
  have norm_eq {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
      D.peterssonNorm k f (D.translate (a.translation (z ζ)) x) = ‖F ζ‖ * V ζ.im ^ k :=
    peterssonNorm_eq_norm_slashValue_mul (t := ζ.im • fun j => (e j : ℝ)) (l := ζ.im • l)
      (by simp [eq]) (pos hζ) (isTranslate_translate hx (upper hζ)) (by simp [z])
  have le_M {ζ : ℂ} (hζ : 0 ≤ ζ.im) : ‖F ζ‖ ≤ M / V ζ.im ^ k :=
    (le_div_iff₀ (V_pos hζ)).2 (norm_eq hζ ▸ bound _ (isTranslate_translate hx (upper hζ)).1)
  have far : Tendsto V atTop atTop :=
    tendsto_volumeFactor_smul eq hl (by simpa [funext_iff] using he)
  have tendsto : Tendsto F (comap im atTop) (𝓝 0) :=
    squeeze_zero_norm' ((tendsto_comap.eventually_ge_atTop 0).mono fun _ => le_M) <|
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk.ne').comp (far.comp tendsto_comap))
  have hM : 0 ≤ M := peterssonNorm_nonneg.trans (bound x hx)
  have nonneg {ζ : ℂ} (hζ : t / 2 < ζ.im) : 0 ≤ ζ.im := by linarith
  have bounded (ζ : ℂ) (hζ : t / 2 < ζ.im) : ‖F ζ‖ ≤ 2 ^ (n * k) * M / V t ^ k := by
    have doubling : V t ≤ 2 ^ n * V ζ.im := P.volumeFactor_le_pow_mul one_le_two fun j =>
      ⟨pos ht.le j, by nlinarith [hl j]⟩
    have := P.volumeFactor_pos (pos ht.le)
    grw [le_M (nonneg hζ), doubling, mul_pow, pow_mul, mul_div_mul_left _ _ (by positivity)]
  obtain ⟨i, ⟨i_pos, le⟩, period⟩ := a.exists_slashValue_add_eq e hf.2.1 hx
  have schwarz : ‖F (I * t)‖ ≤
      2 ^ (n * k) * M / V t ^ k * Real.exp (-2 * Real.pi * ((I * t).im - t / 2) / (2 * i)) :=
    norm_le_mul_exp_of_periodic (by positivity)
      (fun ζ hζ => (differentiableAt_slashValue hf.1 hx (upper (nonneg hζ))).comp ζ (by fun_prop))
      (fun ζ hζ => period ζ (nonneg hζ)) bounded tendsto (by simpa)
  have exponent : -2 * Real.pi * ((I * t).im - t / 2) / (2 * i) ≤ -(t / Γ.index) :=
    calc _ = -(Real.pi / 2 * t / i) := by simp [field]; ring
      _ ≤ _ := by grw [← Real.two_le_pi, ← le, div_self two_ne_zero, one_mul]
  have := V_pos ht.le
  calc _ = ‖F (I * t)‖ * V t ^ k := by simpa using norm_eq (ζ := I * t) (by simpa using ht.le)
    _ ≤ _ := by grw [schwarz, exponent, div_mul_eq_mul_div, div_mul_cancel₀ _ this.ne']
end Cusp
end HermitianDatum
end
end

-- Lib.Hermitian.Thick.Schwarz
section
open Matrix Complex Filter Topology Asymptotics SeveralVariables
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {x y : Fin n → ℝ} {κ r : ℝ}
  {U : Submodule ℚ (Fin n → ℚ)}
theorem IsThick.of_hodgeNormsComparable {Z Z' : ℝ} (hx : D.IsThick Z x)
    (h : D.HodgeNormsComparable κ x y) (mul_le : Z * κ ^ 2 ≤ Z') : D.IsThick Z' y := by
  refine .mono ⟨h.mem_right, one_le_mul_of_one_le_of_one_le hx.one_le (one_le_pow₀ h.one_le),
    fun a ha => (hx.le a ha).trans ?_⟩ mul_le
  grw [h.le, mul_assoc]
  exact hx.pos.le
theorem HodgeNormsComparable.exists_disc (near : D.HodgeNormsComparable κ y x)
    (hU : D.IsNormalisedSubalgebra U y) (hx : x ∈ D.slice U y) {κ' : ℝ} (pos : 0 < r)
    (one_le : 1 ≤ κ') (le : (κ - 1) / (κ + 1) ≤ r * ((κ' - 1) / (κ' + 1))) :
    ∃ β, ChartedSet.IsHolomorphicMap (D.slice U y) D.harishChandraCoord β (Metric.ball (0 : ℂ) 1) ∧
      β 0 = y ∧ β r = x ∧ ∀ w ∈ Metric.ball (0 : ℂ) 1, D.HodgeNormsComparable κ' y (β w) := by
  rw [← slice_periodDomain] at hx ⊢
  obtain ⟨β, holomorphic, centre, through, inside⟩ :=
    (isNormalisedSubalgebra_periodDomain_iff.2 hU).exists_disc hx pos (by bound) <|
      ((hodgeNormsComparable_iff_spectralNorm_le hx.1 hU.mem near.one_le).1 near).trans le
  exact ⟨β, holomorphic, centre, through, fun w hw => (hodgeNormsComparable_iff_spectralNorm_le
    (holomorphic.mapsTo hw).1 hU.mem one_le).2 (inside w hw).2⟩
variable {f : (Fin n → ℝ) → ℂ} {k : ℕ}
theorem exists_norm_mem_Icc_kernelMetric (hy : y ∈ D.domain) :
    ∃ e, D.IsHolomorphic e ∧ ∀ {κ x}, D.HodgeNormsComparable κ y x →
      ‖e x‖ ∈ Set.Icc (D.kernelMetric x : ℝ) (κ ^ n * D.kernelMetric x) := by
  obtain ⟨g, hg, -, centre⟩ := exists_isRealAut_mulVec_eq hy base_mem_domain
  refine ⟨_, (automorphyFactor_mem_growthLE (g.map ofReal)).1, fun near => ?_⟩
  have moved := centre ▸ near.mulVec hg
  rw [← hg.kernelMetric_mul_norm_automorphyFactor near.mem_right, ← mul_assoc]
  exact ⟨mul_le_of_le_one_left (norm_nonneg _) (kernelMetric_le_one moved.mem_right),
    le_mul_of_one_le_left (norm_nonneg _) moved.one_le_pow_mul_kernelMetric⟩
theorem HodgeNormsComparable.peterssonNorm_le_of_vanishesToOrder {κ E l t : ℕ} {B}
    (near : D.HodgeNormsComparable κ y x) (hU : D.IsNormalisedSubalgebra U y) (hx : x ∈ D.slice U y)
    (hf : ChartedSet.IsHolomorphic (D.slice U y) D.harishChandraCoord f) (hκ : 2 * κ ≤ 2 ^ E)
    (bound : ∀ z ∈ D.slice U y, D.HodgeNormsComparable (2 * κ) y z → D.peterssonNorm k f z ≤ B)
    (le : 2 * κ * (E * n * k + l) ≤ t) (order : VanishesToOrder f y t (𝓝[D.slice U y] y)) :
    D.peterssonNorm k f x ≤ B / 2 ^ l := by
  obtain ⟨r, half, radii, radius⟩ := exists_ratio_radii_pow_le_half (mod_cast near.pos) le_rfl
  obtain ⟨β, hβ, rfl : β 0 = y, rfl : β r = x, close⟩ :=
    near.exists_disc hU hx (by positivity) (by linarith [near.one_le]) radii
  obtain ⟨e, he, bounds⟩ := exists_norm_mem_Icc_kernelMetric hU.mem
  have analytic : AnalyticOnNhd ℂ (e ∘ β) (Metric.ball 0 1) :=
    he.analyticOnNhd_comp (hβ.mono_right (Set.sep_subset ..))
  have frame (w) (hw : w ∈ Metric.ball 0 1) :
      ‖e (β w)‖ ∈ Set.Icc (D.kernelMetric (β w) : ℝ) (2 ^ (E * n) * D.kernelMetric (β w)) := by
    simpa [pow_mul] using bounds ((close w hw).mono (mod_cast hκ : (2 * κ : ℝ) ≤ 2 ^ E))
  exact hβ.norm_le_of_vanishesToOrder (μ := D.kernelMetric) analytic frame radius hf
    (fun w hw => bound _ (hβ.mapsTo hw) (close w hw)) le order
theorem IsNormalisedSubalgebra.peterssonNorm_le_add (hU : D.IsNormalisedSubalgebra U y)
    (hf : D.IsHolomorphic f) {L : ℕ} {A B R : ℝ} (hL : n * k < L) (hA : 1 ≤ A)
    (hR : 24 * A * L ≤ R) (bound : ∀ z ∈ D.slice U y,
      D.HodgeNormsComparable (1 + (L : ℝ)⁻¹) y z → D.peterssonNorm k f z ≤ B)
    (hx : x ∈ D.slice U y) (near : D.HodgeNormsComparable (1 + R⁻¹) y x) :
    D.peterssonNorm k f y ≤ 3 * D.peterssonNorm k f x + B / (2 * A) := by
  set N := D.peterssonNorm k f
  set ρ : ℝ := 1 + (L : ℝ)⁻¹ with hρ
  set r := (12 * A)⁻¹ with hr
  have one_le : 1 ≤ ρ := by bound
  have radius : (1 + R⁻¹ - 1) / (1 + R⁻¹ + 1) ≤ r * ((ρ - 1) / (ρ + 1)) := by
    have : (1 : ℝ) ≤ L := mod_cast by omega
    have : 0 < R := hR.trans_lt' (by positivity)
    simp [hρ, hr, field]
    nlinarith
  obtain ⟨β, hβ, rfl, rfl, inside⟩ := near.exists_disc hU hx (by positivity) one_le radius
  obtain ⟨e, he, bounds⟩ := exists_norm_mem_Icc_kernelMetric hU.mem
  let G (w) := f (β w) * e (β w) ^ k
  have euler : ρ ^ (n * k) ≤ 3 := by grw [hL, Real.one_add_inv_pow_le_exp, Real.exp_one_lt_three]
  have G_le (w) (hw : w ∈ Metric.ball 0 1) : ‖G w‖ ≤ 3 * N (β w) := by
    grw [norm_mul, norm_pow, (bounds (inside w hw)).2, mul_pow, ← pow_mul, euler, mul_left_comm]
    rfl
  have analytic : AnalyticOnNhd ℂ G (Metric.ball 0 1) :=
    have into := hβ.mono_right (Set.sep_subset ..)
    (hf.analyticOnNhd_comp into).mul ((he.analyticOnNhd_comp into).pow k)
  have norm_r : ‖(r : ℂ) - 0‖ = r := by rw [sub_zero, Complex.norm_of_nonneg (by positivity)]
  have mem : (r : ℂ) ∈ Metric.ball 0 1 :=
    mem_ball_iff_norm.2 (norm_r.trans_lt (inv_lt_one_of_one_lt₀ (by linarith)))
  have schwarz := calc ‖G r - G 0‖
    _ ≤ 2 * (3 * B) / 1 * ‖(r : ℂ) - 0‖ :=
      norm_sub_le_of_forall_mem_ball_norm_le analytic.differentiableOn
        (fun w hw => by grw [G_le w hw, bound _ (hβ.mapsTo hw) (inside w hw)]) mem
    _ = B / (2 * A) := by
      rw [norm_r, hr]
      field
  have centre : N (β 0) ≤ ‖G 0‖ := by
    grw [norm_mul, norm_pow, ← (bounds (.refl hU.mem)).1]
    rfl
  linarith [norm_le_insert (G r) (G 0), G_le r mem]
variable (D) in
def IsLargeAt (k : ℕ) (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (A : ℝ) : Prop :=
  ∀ y ∈ D.domain, D.peterssonNorm k f y < A * D.peterssonNorm k f x
theorem IsLargeAt.pos {A} (large : D.IsLargeAt k f x A) : 0 < D.peterssonNorm k f x :=
  peterssonNorm_nonneg.lt_of_ne' <|
    right_ne_zero_of_mul (peterssonNorm_nonneg.trans_lt (large _ base_mem_domain)).ne'
theorem IsLargeAt.ne_zero {A} (large : D.IsLargeAt k f x A) : f x ≠ 0 :=
  norm_ne_zero_iff.1 (left_ne_zero_of_mul large.pos.ne')
theorem IsLargeAt.of_le {A B} (large : D.IsLargeAt k f x A)
    (le : A * D.peterssonNorm k f x ≤ B * D.peterssonNorm k f y) : D.IsLargeAt k f y B :=
  fun z hz ↦ (large z hz).trans_le le
theorem IsLargeAt.mono {A B} (large : D.IsLargeAt k f x A) (le : A ≤ B) : D.IsLargeAt k f x B :=
  large.of_le (mul_le_mul_of_nonneg_right le peterssonNorm_nonneg)
theorem IsLargeAt.congr {g A} (large : D.IsLargeAt k f x A) (hx : x ∈ D.domain)
    (eq : D.domain.EqOn f g) : D.IsLargeAt k g x A :=
  fun y hy ↦ by simpa only [peterssonNorm, eq hx, eq hy] using large y hy
theorem IsRealAut.isLargeAt_slash_iff {g A} (hg : D.IsRealAut g) (hx : x ∈ D.domain) :
    D.IsLargeAt k (D.slash k g f) x A ↔ D.IsLargeAt k f (g *ᵥ x) A := by
  conv_rhs => rw [IsLargeAt, ← hg.image_domain, Set.forall_mem_image]
  simp +contextual [IsLargeAt, peterssonNorm_slash hg, hx]
theorem isLargeAt_sum {β : Type} [Fintype β] [DecidableEq β] {F : β → _} {c : β → ℂ} {q B}
    (ne : c ≠ 0) (largest : ‖c q‖ = ‖c‖) (lt : ∀ a, ∀ y ∈ D.domain, D.peterssonNorm k (F a) y < B)
    (node : ∀ a, D.peterssonNorm k (F a) x = if q = a then 1 else 0) :
    D.IsLargeAt k (∑ a, c a • F a) x (Fintype.card β * B) := by
  have one : ‖F q x‖ * D.kernelMetric x ^ k = 1 := by simpa using! node q
  have others (a) (ne : a ≠ q) : F a x = 0 := by
    simpa [peterssonNorm, ne.symm, right_ne_zero_of_mul_eq_one one] using node a
  have value : D.peterssonNorm k (∑ a, c a • F a) x = ‖c‖ := by
    rw [peterssonNorm, Finset.sum_apply, Fintype.sum_eq_single q (by simp +contextual [others])]
    simp [mul_assoc, one, largest]
  intro y hy
  calc _ ≤ ∑ a, ‖c‖ * D.peterssonNorm k (F a) y := by
        grw [peterssonNorm_sum_smul_le, norm_le_pi_norm c]
        exact peterssonNorm_nonneg
    _ < ∑ _ : β, ‖c‖ * B := Finset.sum_lt_sum_of_nonempty ⟨q, Finset.mem_univ q⟩ fun a _ ↦
        mul_lt_mul_of_pos_left (lt a y hy) (norm_pos_iff.2 ne)
    _ = _ := by simp [value, mul_assoc, mul_comm B]
end HermitianDatum
end

-- Lib.Hermitian.Thick.Net
section
open Matrix
section
namespace HermitianDatum
end HermitianDatum
open HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {τ : GrowthScale} {s : ℕ} {y : Fin n → ℝ}
  {U : Submodule ℚ (Fin n → ℚ)}
theorem Matrix.exists_finset_forall_conj_mem (dim_le : n ≤ τ.dim s) :
    ∃ T : Finset (Matrix (Fin n) (Fin n) ℚ), T.card ≤ τ (s + 5) ∧
      ∀ {M : Matrix _ _ ℚ} {P : GL _ ℤ}, M.den ≤ τ s →
        (∀ i j, ((P⁻¹.1 * M.num * P.1) i j).natAbs ≤ τ s) → P.toRat⁻¹.1 * M * P.toRat.1 ∈ T := by
  obtain ⟨T, card_T, mem_T⟩ :=
    Matrix.exists_finset_card_le_forall_mem_of_natAbs_le (σ := τ) (s := s) (ι := Fin n) (by simpa)
  refine ⟨(Finset.Ioc 0 (τ s)).image₂ (fun (N : ℕ) A ↦ (N : ℚ)⁻¹ • A.map (↑)) T, ?_, ?_⟩
  · grw [Finset.card_image₂_le, Nat.card_Ioc, tsub_zero]
    (focus (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)
  intro M P den_le num_le
  have eq : (M.den : ℚ)⁻¹ • (P⁻¹.1 * M.num * P.1).map (↑) = P.toRat⁻¹.1 * M * P.toRat.1 := by
    simp [map_mul_intCast, map_num_eq_smul, M.den_pos.ne', ← map_inv, -coe_units_inv]
  exact Finset.mem_image₂.2 ⟨M.den, by simp [M.den_pos, den_le], _, mem_T _ num_le, eq⟩
theorem HermitianDatum.exists_finset_conj_mem_of_isShortBasis (dim_le : n ≤ τ.dim s) :
    ∃ T : Finset (Matrix (Fin n) (Fin n) ℚ), T.card ≤ τ (s + 16) ∧
      ∀ {D : HermitianDatum n} {P y} {M : Matrix _ _ ℚ}, D.IsShortBasis P y (τ (s + 8)) →
        M.den ≤ τ s → (∀ v, D.hodgeNormSq y (M.map (↑) *ᵥ v) ≤ τ s * D.hodgeNormSq y v) →
          P.toRat⁻¹.1 * M * P.toRat.1 ∈ T := by
  obtain ⟨T, card_T, mem_T⟩ := exists_finset_forall_conj_mem (τ := τ) (s := s + 11) (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  refine ⟨T, card_T, fun {D P y M} hP den_le norm_le ↦ mem_T (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) fun i j ↦ ?_⟩
  have num_le (v) :
      D.hodgeNormSq y (M.num.map (↑) *ᵥ v) ≤ (M.den * τ s) ^ 2 * D.hodgeNormSq y v := by
    have nonneg := hodgeNormSq_nonneg hP.mem v
    grw [map_num_eq_smul, smul_mulVec, hodgeNormSq_smul_eq, norm_le, mul_pow, mul_assoc,
      ← le_self_pow₀ (τ.one_le_cast s) two_ne_zero]
  exact Int.natAbs_le_iff_abs_cast_le.2 <|
    (hP.abs_entry_le_of_hodgeNormSq_mulVec_le (by positivity) num_le i j).trans (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); positivity))
theorem HermitianDatum.exists_net_of_mark (disc : D.DiscrLE τ s) (Γ : Subgroup D.aut) [Γ.FiniteIndex] {α : Type}
    {A : Set α} (x : α → Fin n → ℝ) (M : α → Option (Fin n) → Matrix (Fin n) (Fin n) ℚ)
    (thick : ∀ a ∈ A, D.IsThick (τ s) (x a)) (den_le : ∀ a ∈ A, ∀ j, (M a j).den ≤ τ s)
    (norm_le : ∀ a ∈ A, ∀ j v,
      D.hodgeNormSq (x a) ((M a j).map (↑) *ᵥ v) ≤ τ s * D.hodgeNormSq (x a) v) :
    ∃ S : Finset α, ↑S ⊆ A ∧ S.card ≤ τ (s + 20) * Γ.index ∧ ∀ a ∈ A, ∃ b ∈ S, ∃ γ ∈ Γ,
      D.HodgeNormsComparable (τ (s + 10)) (γ • x a) (x b) ∧
      ∀ j, SemiconjBy γ.1.toRat.1 (M a j) (M b j) := by
  have dim_le := (disc.mono (s.le_add_right 8)).dim_le
  choose! P hP using fun a (ha : a ∈ A) => (thick a ha).exists_isShortBasis disc
  obtain ⟨T, card_T : T.card ≤ τ (s + 16), mem_T⟩ :=
    exists_finset_conj_mem_of_isShortBasis disc.dim_le
  let M' (a j) := (P a).toRat⁻¹.1 * M a j * (P a).toRat.1
  have few (a) (ha : a ∈ A) (j) : M' a j ∈ T := mem_T (hP a ha) (den_le a ha j) (norm_le a ha j)
  obtain ⟨S, subset, card_S, classes⟩ := exists_finset_small_bases (s := s + 10) (mark := M')
    (Int.castRingHom ℝ) (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (fun _ => mem_aut_iff) Γ
    (fun a ha => (hP a ha).exists_isHom_structureConstants_le dim_le)
    fun a ha => Fintype.mem_piFinset.2 (few a ha)
  refine ⟨S, subset, ?_, fun a ha => ?_⟩
  · calc S.card ≤ τ (s + 16) * T.card ^ (n + 1) * Γ.index := by simpa [mul_right_comm] using card_S
      _ ≤ τ (s + 20) * Γ.index := Nat.mul_le_mul_right _ (by rw [pow_succ]; (focus (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  obtain ⟨b, hb, γ, hγ, basis : γ * P a = P b, same : M' b = M' a⟩ := classes a ha
  have moved : D.IsShortBasis (P b) (γ • x a) (τ (s + 8)) := basis ▸ (hP a ha).mul γ
  have near : D.HodgeNormsComparable (τ (s + 8)) (γ • x a) (x b) :=
    (hP b (subset hb)).hodgeNormsComparable moved (τ.one_le_cast _) (sq _).ge
  have conj (j) : γ.1.toRat.1 * M a j = M b j * γ.1.toRat.1 := by
    simpa [M', ← basis, mul_assoc, -coe_units_inv, -GeneralLinearGroup.val_map_apply] using
      congr((P b).toRat.1 * $same j * (P a).toRat⁻¹.1).symm
  exact ⟨b, hb, γ, hγ, near.mono (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))), conj⟩
theorem HermitianDatum.IsMarkedSlice.image_slice_eq {M X α} (hM : D.IsMarkedSlice U y M X)
    (hα : α ∈ D.rationalGroup) (commute : ∀ j, Commute α.1 (M j)) :
    α • D.slice U y = D.slice U y := by
  have keeps : U.map α.1.mulVecLin = U := by
    rw [← hM.nondegenerateOn_killing.range_orthogonalProj, ← LinearMap.range_comp, ← mulVecLin_mul,
      ← LieLattice.proj, ← hM.proj_eq, commute, mulVecLin_mul, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 α.isUnit)
  obtain ⟨c, congruent, ad_mem⟩ := hM.exists_ad_mem
  have central : Commute (α.1.map (↑)) (D.ad ℝ c) := Commute.span_right (Set.forall_mem_image.2 <|
    Set.forall_mem_range.2 fun j ↦ (commute j).map (Rat.castHom ℝ).mapMatrix) _ ad_mem
  have fixed : α • c = c := D.isKilling.ad_injective ℝ <|
    hα.isUnit.mul_right_cancel ((hα.isHom c).symm.trans central)
  have moved : α • y - c ∈ U.realSpan := by
    rw [← keeps, ← fixed, U.realSpan_map]
    exact ⟨_, congruent, map_sub _ y _⟩
  refine (hα.image_slice hM.1).trans ?_
  rw [keeps]
  exact slice_eq_of_sub_mem (by simpa using! sub_mem moved congruent)
abbrev HermitianDatum.thickPart (D : HermitianDatum n) (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ) (b : ℝ) :
    Set (Fin n → ℝ) := {x ∈ D.slice U y | D.IsThick b x}
theorem HermitianDatum.IsSmallSlice.exists_net (bound : D.IsSmallSlice U y τ s) (Γ : Subgroup D.aut)
    [Γ.FiniteIndex] :
    ∃ S : Finset (Fin n → ℝ), ↑S ⊆ D.thickPart U y (τ s) ∧
      S.card ≤ τ (s + 20) * Γ.index ∧ ∀ x ∈ D.thickPart U y (τ s),
        ∃ γ ∈ Γ ⊓ MulAction.stabilizer D.aut (D.slice U y), ∃ p ∈ S,
          D.HodgeNormsComparable (τ (s + 10)) (γ • x) p := by
  have ⟨disc, M, hM⟩ := bound
  obtain ⟨S, subset, card_le, net⟩ := exists_net_of_mark (A := D.thickPart U y (τ s)) disc Γ
    id (fun _ => M) (fun x hx => hx.2) (fun _ _ => hM.den_le)
    fun x hx => (hM.of_mem_slice hx.1).norm_le
  refine ⟨S, subset, card_le, fun x hx => ?_⟩
  obtain ⟨p, hp, γ, hγ, near, commute⟩ := net x hx
  have image : γ • D.slice U y = D.slice U y := by
    simpa using! hM.image_slice_eq (α := γ.1.toRat) (toRat_mem_rationalGroup_iff.2 γ.2) commute
  exact ⟨γ, ⟨hγ, image⟩, p, hp, near⟩
end
end

-- Lib.Hermitian.Thick.Cusp
section
open Matrix Complex Set
noncomputable section
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {b : ℕ}
namespace CuspPosition
variable (c : D.CuspPosition y b)
theorem isThick_of_isTranslate {Z : ℝ} (le : b * 3 ^ 2 ≤ Z) {r : Fin c.m → ℝ} {w}
    (hw : D.IsTranslate (c.translation fun j => r j) c.x w) : D.IsThick Z w := by
  have hx := c.isThick.mem
  obtain ⟨γ, move⟩ := c.exists_isTranslate_act fun j => round (r j / 2)
  let r' (j) := r j - 2 * round (r j / 2)
  have norm_le : ‖r'‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j =>
    abs_le.2 (by grind [abs_le.1 (abs_sub_round (r j / 2))])
  let w' := D.innerAut ℝ (c.combination r') *ᵥ c.x
  have near : D.HodgeNormsComparable 3 c.x w' :=
    (hodgeNormsComparable_innerAut_of_hodgeNormSq_le hx zero_le_one
      (by grw [c.hodgeNormSq_sum_le r', norm_le])).mono Real.exp_one_lt_three.le
  have translate : D.IsTranslate (c.translation fun j => r' j) c.x w' :=
    c.translation_ofReal r' ▸ (isRealAut_innerAut _).isTranslate hx
  obtain rfl : w = γ • w' := hw.unique (by simpa [r'] using move translate)
  exact (c.isThick.of_hodgeNormsComparable near le).act_of_mem_aut γ
theorem hodgeNormsComparable : D.HodgeNormsComparable (1 + ‖c.depth‖ / 2) c.x y := by
  obtain ⟨P, l, eq, hl⟩ := c.exists_polydisc c.isThick.mem c.depth_nonneg
  have pos (j) : 0 < 1 + l j := by positivity [hl j]
  have le (j) : l j ≤ ‖c.depth‖ / 2 :=
    P.le_half_of_hodgeNormSq_le (norm_nonneg _) (by grw [← eq, c.hodgeNormSq_sum_le]) j
  have near : D.HodgeNormsComparable (1 + ‖c.depth‖ / 2) c.x (P.point (1 + l ·)) :=
    (P.hodgeNormsComparable_point_iff_le (by simpa) (by simp [div_nonneg])).2 (by simpa)
  rwa [← c.isTranslate.unique (Cusp.isTranslate_point eq pos)] at near
theorem peterssonNorm_le_norm_slashValue {κ : ℝ} (near : D.HodgeNormsComparable κ c.x y) (k : ℕ)
    (f) : D.peterssonNorm k f y ≤ κ ^ (n * k) * ‖c.slashValue k f c.x (I * c.depth ·)‖ := by
  obtain ⟨P, l, eq, hl⟩ := c.exists_polydisc c.isThick.mem c.depth_nonneg
  have pos (j) : 0 < 1 + l j := by positivity [hl j]
  have y_eq : y = P.point (1 + l ·) := c.isTranslate.unique (Cusp.isTranslate_point eq pos)
  have le : ∀ j, 1 + l j ≤ κ :=
    (P.hodgeNormsComparable_point_iff_le (by simpa) near.one_le).1 (y_eq ▸ near)
  have volume : P.volumeFactor (1 + l ·) ≤ κ ^ n := by
    simpa [Polydisc.volumeFactor] using
      P.volumeFactor_le_pow_mul (c := (1 + l ·)) (c' := 1) near.one_le (by simp [pos, le])
  set N := ‖c.slashValue k f c.x (I * c.depth ·)‖
  calc _ = N * P.volumeFactor (1 + l ·) ^ k :=
        Cusp.peterssonNorm_eq_norm_slashValue_mul eq pos c.isTranslate (by simp)
    _ ≤ N * (κ ^ n) ^ k := by
        gcongr
        exact (P.volumeFactor_pos pos).le
    _ = κ ^ (n * k) * N := by ring
end CuspPosition
end HermitianDatum
end
end

-- Lib.Hermitian.Automorphism.CocharacterConjugacy
section
open Matrix MulAction
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ}
theorem hodgeCocharacter_mem_orbit {y' : Fin n → ℝ} (hy : y ∈ D.domain) (hy' : y' ∈ D.domain) :
    hodgeCocharacter y' ∈ orbit (D.elementaryGroup (R := ℂ) ⊤) (hodgeCocharacter y) := by
  obtain ⟨H, -, rfl⟩ := (mem_domain_iff_exists_innerAut hy).1 hy'
  have aut := D.isAutomorphism_innerAut H
  have top : D.IsSemisimpleSubalgebra (K := ℂ) ⊤ := D.isKilling.isSemisimpleSubalgebra_top
  have inner : GeneralLinearGroup.map Complex.ofRealHom aut.isUnit.unit ∈ top.innerGroup :=
    D.isKilling.map_mem_innerGroup_of_exp_eq aut.isHom rfl _ top
      (by simp [Submodule.mem_transporter']) (by simp)
  exact ⟨⟨_, top.innerGroup_le_of_eq_top rfl inner⟩, (LieLattice.hodgeCocharacter_mulVec ..).symm⟩
end HermitianDatum
end

-- New.Shimura.GaloisOrbit.UniformizedModel.DiscLifting
section
open Filter Set Size Topology
namespace UniformizedModel
variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt}
open Complex Function.Periodic Metric
open scoped UpperHalfPlane
variable {y : ℍ → Pt} {f : ℂ → Pt}
theorem exists_extendsOverPuncture (continuous : Continuous y) {v : ℂ → M.κ → ℂ} {w : ℍ → M.κ → ℂ}
    (hv : ExtendsOverPuncture v w) (above : ∀ u, Proportional (M.θ (y u)) (w u))
    (interior : IsOffZeroLocus M.boundary (v 0)) : ∃ f, ExtendsOverPuncture f y := by
  have centre : v 0 ∈ coneOver M.θ univ := M.mem_coneOver_of_mem_closure interior
    (mem_closure_of_tendsto hv.tendsto (.of_forall fun u ↦ ⟨y u, trivial, above u⟩))
  replace above (u) : Proportional (M.θ (y u)) (v (qParam 1 u)) := hv.apply_qParam u ▸ above u
  have point (q) (mem : q ∈ ball 0 1) : v q ∈ coneOver M.θ univ := by
    obtain rfl | ne := eq_or_ne q 0
    · exact centre
    · obtain ⟨u, rfl⟩ := exists_qParam_eq one_pos mem ne
      exact ⟨y u, trivial, above u⟩
  have mem (u : ℍ) : qParam 1 u ∈ ball 0 1 := by simpa using norm_qParam_lt_one one_pos u.im_pos
  obtain ⟨g, hg, lifts, through⟩ := M.isUniformization.exists_continuousOn_lift (convex_ball ..)
    (continuous_quot_mk.comp_continuousOn hv.continuousOn) point (mem .I) (above .I)
  have agree : (fun u : ℍ ↦ g (qParam 1 u)) = y :=
    M.isUniformization.eq_of_proportional (hg.comp_continuous (by fun_prop) mem) continuous
      (fun u ↦ (lifts _ (mem u)).trans (above u).symm) through
  exact ⟨g, hg, congrFun agree⟩
theorem monodromy_eq_one (h : ExtendsOverPuncture f y) {γ : M.Γ}
    (turn : ∀ u, y ((1 : ℝ) +ᵥ u) = γ • y u) : γ = 1 :=
  IsCancelSMul.eq_one_of_smul ((turn .I).symm.trans (h.vadd_one .I))
end UniformizedModel
end
