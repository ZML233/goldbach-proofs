import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M010

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Entropy.Uniform
section
open Real
open scoped BigOperators
namespace Finset
variable {Ω α β : Type*} (s : Finset Ω)
noncomputable def surprisal (X : Ω → α) (a : α) : ℝ := -log (s.prob (X · = a))
protected noncomputable def entropy (X : Ω → α) : ℝ := 𝔼 ω ∈ s, s.surprisal X (X ω)
noncomputable abbrev condSurprisal (X : Ω → α) (Y : Ω → β) (ω : Ω) : ℝ :=
  (s.fibre Y ω).surprisal X (X ω)
noncomputable def condEntropy (X : Ω → α) (Y : Ω → β) : ℝ := 𝔼 ω ∈ s, s.condSurprisal X Y ω
variable {s} {X : Ω → α} {Y : Ω → β} {E : Ω → Prop} {ω : Ω}
theorem surprisal_nonneg (a : α) : 0 ≤ s.surprisal X a :=
  neg_nonneg.2 (log_nonpos prob_nonneg prob_le_one)
@[simp] theorem surprisal_const (a : α) : s.surprisal (fun _ ↦ a) a = 0 := by simp [surprisal, prob]
theorem surprisal_eq_log_sub (hω : ω ∈ s) : s.surprisal X (X ω) = log #s - log #(s.fibre X ω) := by
  rw [surprisal, prob, ← fibre, log_div, neg_sub]
  · exact mod_cast (fibre_nonempty hω).card_ne_zero
  · exact mod_cast card_ne_zero_of_mem hω
theorem surprisal_id (hω : ω ∈ s) : s.surprisal id (id ω) = log #s := by
  rw [surprisal_eq_log_sub hω, show s.fibre id ω = {ω} by ext; grind [mem_fibre]]
  simp
theorem surprisal_le_surprisal (hω : ω ∈ s) (h : ∀ χ ∈ s, X χ = X ω → Y χ = Y ω) :
    s.surprisal Y (Y ω) ≤ s.surprisal X (X ω) :=
  neg_le_neg (log_le_log (prob_pos hω rfl) (prob_mono h))
theorem entropy_le_of_factorsThrough (h : Y.FactorsThrough X) : s.entropy Y ≤ s.entropy X :=
  expect_le_expect fun _ hω ↦ surprisal_le_surprisal hω fun _ _ ↦ (h ·)
theorem sum_prob_eq_one (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) :
    ∑ a ∈ t, s.prob (X · = a) = 1 := by
  simpa [hs] using (expect_comp_eq_sum ht 1).symm
theorem gibbs_inequality (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) (ℓ : α → ℝ) :
    s.entropy X ≤ 𝔼 ω ∈ s, ℓ (X ω) + log (∑ a ∈ t, exp (-ℓ a)) := by
  let p (a : α) := s.prob (X · = a)
  have exp_le := calc exp (s.entropy X - 𝔼 ω ∈ s, ℓ (X ω))
    _ = exp (∑ a ∈ t, p a * (s.surprisal X a - ℓ a)) := by
        rw [← expect_comp_eq_sum ht, expect_sub_distrib, Finset.entropy]
    _ ≤ ∑ a ∈ t, p a * exp (s.surprisal X a - ℓ a) :=
        convexOn_exp.map_sum_le (fun _ _ ↦ prob_nonneg) (sum_prob_eq_one hs ht) (by simp)
    _ ≤ ∑ a ∈ t, exp (-ℓ a) := sum_le_sum fun a _ ↦ by
        grw [le_exp_log (p a), ← exp_add]
        grind [surprisal]
  rwa [← sub_le_iff_le_add', le_log_iff_exp_le ((exp_pos _).trans_le exp_le)]
theorem entropy_le_log_card (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) :
    s.entropy X ≤ log #t := by
  simpa using gibbs_inequality hs ht 0
theorem condEntropy_le_expect {t : β → Finset α} (ht : ∀ ω ∈ s, X ω ∈ t (Y ω)) (ℓ : β → α → ℝ) :
    s.condEntropy X Y ≤ 𝔼 ω ∈ s, (ℓ (Y ω) (X ω) + log (∑ a ∈ t (Y ω), exp (-ℓ (Y ω) a))) :=
  calc s.condEntropy X Y = 𝔼 ω ∈ s, (s.fibre Y ω).entropy X :=
        (expect_expect_fibre_self Y fun t χ ↦ t.surprisal X (X χ)).symm
    _ ≤ 𝔼 ω ∈ s, (𝔼 χ ∈ s.fibre Y ω, ℓ (Y ω) (X χ) + log (∑ a ∈ t (Y ω), exp (-ℓ (Y ω) a))) :=
        expect_le_expect fun ω hω ↦ gibbs_inequality (fibre_nonempty hω) (by grind [mem_fibre]) _
    _ = _ := by
        rw [expect_add_distrib, expect_add_distrib, ← expect_expect_fibre Y fun ω ↦ ℓ (Y ω) (X ω)]
        congr! 4 with ω _ χ hχ
        exact (mem_fibre.1 hχ).2.symm
theorem entropy_prod_eq : s.entropy (fun ω ↦ (X ω, Y ω)) = s.entropy X + s.condEntropy Y X := by
  refine (expect_congr rfl fun ω hω ↦ ?_).trans (expect_add_distrib ..)
  calc _ = log #s - log #((s.fibre X ω).fibre Y ω) := by
        rw [← fibre_prod, ← surprisal_eq_log_sub hω]
    _ = s.surprisal X (X ω) + s.condSurprisal Y X ω := by simp [surprisal_eq_log_sub, hω]
theorem condEntropy_le_entropy : s.condEntropy X Y ≤ s.entropy X := by
  classical
  have weight : ∀ a ∈ s.image X, exp (-s.surprisal X a) = s.prob (X · = a) :=
    forall_mem_image.2 fun ω hω ↦ by rw [surprisal, neg_neg, exp_log (prob_pos hω (by rfl))]
  grw [condEntropy_le_expect (t := fun _ ↦ s.image X) (fun _ ↦ mem_image_of_mem X)
    fun _ ↦ s.surprisal X, sum_congr rfl weight]
  exact expect_le_expect fun ω hω ↦ by simp [sum_prob_eq_one ⟨ω, hω⟩ fun _ ↦ mem_image_of_mem X]
theorem condEntropy_le_prob_add_of_guess (hs : s.Nonempty) (T g : β → Prop) {D : Ω → Prop}
    (right : ∀ ω ∈ s, ¬T (Y ω) → ¬D ω → (E ω ↔ g (Y ω))) {r : ℝ} (hr : 1 ≤ r) :
    s.condEntropy E Y ≤ s.prob (T <| Y ·) + (r⁻¹ + log r * s.prob D) := by
  classical
  let ρ (b : β) : ℝ := if T b then 1 else r
  let ℓ (b : β) (a : Prop) : ℝ := if a = g b then 0 else log (ρ b)
  have total (b : β) : log (∑ a ∈ {g b, ¬g b}, exp (-ℓ b a)) ≤ (ρ b)⁻¹ := by
    grw [log_le_sub_one_of_pos (by positivity)]
    simp [ℓ, exp_neg, exp_log (by grind : 0 < ρ b)]
  have log_nonneg : 0 ≤ log r := log_nonneg hr
  have inv_nonneg : 0 ≤ r⁻¹ := by positivity
  calc s.condEntropy E Y ≤ 𝔼 ω ∈ s, (ℓ (Y ω) (E ω) + (ρ (Y ω))⁻¹) := by
        grw [condEntropy_le_expect (t := fun b ↦ {g b, ¬g b}) (by grind) ℓ, total]
    _ ≤ 𝔼 ω ∈ s, ((if T (Y ω) then 1 else 0) + (r⁻¹ + log r * if D ω then 1 else 0)) :=
        expect_le_expect fun ω hω ↦ by
          split_ifs <;> grind [log_one]
    _ = _ := by simp only [expect_add_distrib, expect_const hs, ← mul_expect, prob_eq_expect]
end Finset
end

-- Lib.Entropy.Basic
section
open Function Filter Real Finset
open scoped BigOperators
namespace Discrete
variable {Γ Δ α β : Type} [Fintype Γ] [Fintype Δ]
theorem IsBalanced.expect_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (φ : Δ → ℝ) :
    𝔼 x, φ (f x) = 𝔼 y, φ y := by
  obtain ⟨γ, r, bijective⟩ := hf
  have : Nonempty Δ := .map f ‹_›
  have : Nonempty γ := .map r ‹_›
  have := Finite.of_surjective r (Prod.snd_surjective.comp bijective.2)
  have := Fintype.ofFinite γ
  calc 𝔼 x, φ (f x) = 𝔼 p : Δ × γ, φ p.1 := Fintype.expect_bijective _ bijective _ _ fun _ ↦ rfl
    _ = 𝔼 y, φ y := by simp [← univ_product_univ, expect_product]
theorem IsBalanced.prob_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (p : Δ → Prop) :
    univ.prob (p <| f ·) = univ.prob p := by
  classical simpa only [prob_eq_expect] using hf.expect_comp (if p · then 1 else 0)
theorem IsBalanced.entropy_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (κ : Δ → α) :
    univ.entropy (κ ∘ f) = univ.entropy κ := by
  simp only [Finset.entropy, surprisal, ← hf.expect_comp, ← hf.prob_comp, comp_apply]
theorem IsBalanced.entropy_eq [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) :
    univ.entropy f = log (Fintype.card Δ) := by
  have := Nonempty.map f ‹_›
  refine (hf.entropy_comp id).trans ?_
  classical simp [Finset.entropy, surprisal, prob_eq_expect, expect_eq_sum_div_card]
theorem entropy_prodMap (f : Γ → α) (g : Δ → β) : univ.entropy (Prod.map f g) =
    univ.entropy (fun p : Γ × Δ => f p.1) + univ.entropy (fun p : Γ × Δ => g p.2) := by
  refine (expect_congr rfl fun x mem ↦ ?_).trans (expect_add_distrib ..)
  have independent : univ.prob (Prod.map f g · = Prod.map f g x) =
      univ.prob (fun p : Γ × Δ ↦ f p.1 = f x.1) * univ.prob fun p : Γ × Δ ↦ g p.2 = g x.2 := by
    simpa [Prod.ext_iff] using prob_product_and (s := univ) (t := univ) (f · = f x.1) (g · = g x.2)
  simp only [surprisal, independent]
  rw [log_mul (prob_pos mem (by rfl)).ne' (prob_pos mem (by rfl)).ne', neg_add]
theorem entropy_le_of_expect_abs_le [Nonempty Γ] {κ : Γ → Δ → ℤ} {b s : ℝ} (pos : 0 < s)
    (le : ∀ i, 𝔼 x, |(κ x i : ℝ)| ≤ b) :
    univ.entropy κ ≤ Fintype.card Δ * (log (1 + 2 / s) + s * b) := by
  classical
  let ℓ (z : ℤ) := s * |(z : ℝ)|
  let t := insert 0 (univ.image (uncurry κ))
  have total : ∑ z ∈ t, exp (-ℓ z) ≤ 1 + 2 / s := by
    simpa [ℓ, ← exp_nat_mul, mul_comm] using sum_exp_neg_pow_natAbs_le pos t
  calc univ.entropy κ ≤ 𝔼 x, ∑ i, ℓ (κ x i) + log (∏ _ : Δ, ∑ z ∈ t, exp (-ℓ z)) := by
        grw [gibbs_inequality univ_nonempty (t := Fintype.piFinset fun _ => t)
          (by simp [t]) fun a => ∑ i, ℓ (a i)]
        simp only [← sum_neg_distrib, exp_sum, prod_univ_sum, le_rfl]
    _ = ∑ i, (log (∑ z ∈ t, exp (-ℓ z)) + s * 𝔼 x, |(κ x i : ℝ)|) := by
        simp [ℓ, expect_sum_comm, mul_expect, sum_add_distrib, add_comm]
    _ ≤ _ := by grw [le, total, sum_const, card_univ, nsmul_eq_mul]
theorem entropy_le_of_expect_sq_le [Nonempty Γ] {κ : Γ → Δ → ℤ} {v : ℝ} (hv : 1 ≤ v)
    (le : ∀ i, 𝔼 x, (κ x i : ℝ) ^ 2 ≤ v) :
    univ.entropy κ ≤ Fintype.card Δ * (log v / 2 + 4) := by
  have mean (i) : 𝔼 x, |(κ x i : ℝ)| ≤ √v := by
    grw [← le i, ← le_sqrt_of_sq_le]
    simpa using expect_mul_sq_le_sq_mul_sq univ (fun x => |(κ x i : ℝ)|) fun _ => 1
  have le_three_mul : 1 + 2 / (√v)⁻¹ ≤ 3 * √v := by
    rw [div_inv_eq_mul]
    linarith [one_le_sqrt.2 hv]
  grw [entropy_le_of_expect_abs_le (s := (√v)⁻¹) (by positivity) mean, le_three_mul,
    log_mul three_ne_zero (by positivity), log_le_self (x := 3) zero_le_three,
    log_sqrt (by positivity)]
  exact le_of_eq (by field)
noncomputable def entropy (X : SampleSpace → α) : ℝ :=
  limUnder atTop fun I => univ.entropy (X ∘ ofPattern I)
variable {X : SampleSpace → α} {Y : SampleSpace → β} {T : SampleSpace → Γ}
theorem Uniform.entropy_comp (hT : Uniform T) (κ : Γ → α) : entropy (κ ∘ T) = univ.entropy κ := by
  refine (tendsto_const_nhds.congr' (hT.eventually_exists_eq_comp_pattern.mono ?_)).limUnder_eq
  rintro I ⟨f, hf, rfl⟩
  simp only [← hf.entropy_comp κ, comp_def, ofPattern, pattern_updateFinset]
theorem entropy_const (a : α) : entropy (fun _ => a) = 0 :=
  ((uniform_pattern ∅).entropy_comp fun _ => a).trans (by simp [Finset.entropy])
theorem entropy_le_of_factorsThrough (hX : DependsOnFinite X) (h : Y.FactorsThrough X) :
    entropy Y ≤ entropy X := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hX.exists_eq_comp_pattern_and (hX.of_factorsThrough h)
  simp only [(uniform_pattern I).entropy_comp]
  exact Finset.entropy_le_of_factorsThrough ((pattern_surjective I).forall₂.2 h)
theorem entropy_pair_le (hX : DependsOnFinite X) (hY : DependsOnFinite Y) :
    entropy (pair X Y) ≤ entropy X + entropy Y := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hX.exists_eq_comp_pattern_and hY
  calc _ = univ.entropy fun w => (f w, g w) := (uniform_pattern I).entropy_comp fun w => (f w, g w)
    _ ≤ univ.entropy f + univ.entropy g := by grw [entropy_prod_eq, condEntropy_le_entropy]
    _ = _ := by simp only [(uniform_pattern I).entropy_comp]
end Discrete
end

-- Lib.Probability.Resampling
section
open Function Real Finset
open Fintype (card)
open scoped BigOperators
namespace Discrete
variable {Γ α Θ : Type} {κ : Γ → α}
variable (κ) in
abbrev Table := ∀ t : Γ, {s // κ s = κ t}
instance : Nonempty (Table κ) := ⟨fun t => ⟨t, rfl⟩⟩
theorem Table.exists_rest [Finite Γ] [Nonempty Γ] (κ : Γ → α) :
    ∃ A : Γ × Table κ → Table κ,
      (Bijective fun p : Γ × Table κ => ((p.2 p.1 : Γ), A p)) ∧
      ∀ {e e' : Γ} {f f' : Table κ}, (κ (f e), A (e, f)) = (κ (f' e'), A (e', f')) ↔
        e = e' ∧ ∀ t ≠ e, f t = f' t := by
  classical
  let ρ (e) := invFun κ (κ e)
  have base (e) : κ (ρ e) = κ e := invFun_eq ⟨_, rfl⟩
  let A (p : Γ × Table κ) : Table κ := fun t =>
    ⟨if t = ρ p.1 then p.1 else if t = p.1 then p.2 (ρ p.1) else p.2 t, by
      split_ifs <;> simp [*, (p.2 _).2]⟩
  refine ⟨A, (and_iff_right_of_imp fun names => ?coordinates).2 fun {e e' f f'} => ?names⟩
  case names =>
    rw [Prod.mk.injEq, (f e).2, (f' e').2]
    constructor
    ·
      rintro ⟨fibre, tables⟩
      have same (t) := congr(($tables t).1)
      obtain rfl : e = e' := by simpa [A, ρ, fibre] using same (ρ e)
      exact ⟨rfl, fun t ne => by grind only [same t, same e]⟩
    ·
      rintro ⟨rfl, others⟩
      by_cases same : ρ e = e <;> simp +contextual [A, others, same]
  case coordinates =>
    refine Finite.injective_iff_bijective.1 fun (e, f) (e', f') eq => ?_
    obtain ⟨rfl, others⟩ := names.1 congr(Prod.map κ id $eq)
    exact Prod.ext rfl (funext fun t => by grind only)
variable [Fintype Γ]
open Classical in
variable (κ) in
theorem card_mul_entropy_add :
    card Γ * univ.entropy κ + log (card (Table κ)) = card Γ * log (card Γ) := by
  have tables : card (Table κ) = ∏ t, #(univ.fibre κ t) := by simp [Fintype.card_subtype, fibre]
  have ne_zero (t) : (#(univ.fibre κ t) : ℝ) ≠ 0 :=
    mod_cast (fibre_nonempty (mem_univ _)).card_ne_zero
  rw [tables]
  simp [Finset.entropy, surprisal_eq_log_sub (X := κ), log_prod fun t _ => ne_zero t]
theorem entropy_pair_add_le [Fintype Θ] [Nonempty Θ] {e u : Θ → Γ} (hu : IsBalanced u)
    (same : ∀ p, κ (e p) = κ (u p)) :
    univ.entropy (fun p => (e p, u p)) + univ.entropy κ ≤ 2 * log (card Γ) := by
  have := Nonempty.map u ‹_›
  have given := calc univ.condEntropy u e
    _ ≤ 𝔼 p, log #(univ.fibre κ (e p)) := by
      simpa using condEntropy_le_expect (t := univ.fibre κ) (by simp [same]) 0
    _ = 𝔼 t, log #(univ.fibre κ t) := by simp only [fibre_congr (same _), ← hu.expect_comp]
    _ = log (card Γ) - univ.entropy κ := by
      simp [Finset.entropy, surprisal_eq_log_sub (X := κ), expect_sub_distrib]
  have le : univ.entropy e ≤ log (card Γ) := entropy_le_log_card univ_nonempty fun _ _ => mem_univ _
  grw [entropy_prod_eq, le, given]
  linarith
end Discrete
end

-- Lib.Probability.LatticeBox
section
open Function Discrete Module Filter
noncomputable section
section
namespace LatticeBox
end LatticeBox
open LatticeBox
variable {Λ δ α β : Type} [AddCommGroup Λ] [Fintype δ] (ω : Basis δ ℤ Λ)
def LatticeBox.coordMod (q : ℕ) : Λ →+ δ → ZMod q :=
  ((Int.castAddHom _).compLeft δ).comp ω.equivFun.toAddMonoidHom
def LatticeBox.boxRep {q : ℕ} (y : δ → ZMod q) : Λ := ω.equivFun.symm fun i => (y i).cast
def LatticeBox.boxDiv (q : ℕ) (x : Λ) : Λ := ω.equivFun.symm fun i => ω.repr x i / q
structure LatticeBox.UniformMod (m : ℕ) (V : SampleSpace → Λ) (Z : SampleSpace → β := by exact fun _ => ()) :
    Prop where
  dependsOnFinite : DependsOnFinite V
  uniform_comp {G : Type} [AddCommGroup G] (π : Λ →+ G) (onto : Surjective π)
    (kills : ∀ x, π (m • x) = 0) : Uniform (π ∘ V) ∧ Independent (π ∘ V) Z
section Arithmetic
variable (q : ℕ) (x y : Λ)
@[simp] theorem LatticeBox.repr_boxRep (y : δ → ZMod q) (i : δ) : ω.repr (boxRep ω y) i = (y i).cast :=
  ω.coord_equivFun_symm i _
@[simp] theorem LatticeBox.repr_boxDiv (i : δ) : ω.repr (boxDiv ω q x) i = ω.repr x i / q :=
  ω.coord_equivFun_symm i _
theorem LatticeBox.boxRep_add_smul_boxDiv : boxRep ω (coordMod ω q x) + q • boxDiv ω q x = x :=
  ω.ext_elem fun i => by simp [coordMod, ZMod.coe_intCast, Int.emod_add_mul_ediv]
theorem LatticeBox.boxRep_add_smul_boxDiv_comp (V : α → Λ) :
    boxRep ω ∘ coordMod ω q ∘ V + q • (boxDiv ω q ∘ V) = V :=
  funext fun o => boxRep_add_smul_boxDiv ω q (V o)
@[simp] theorem LatticeBox.coordMod_boxRep (y : δ → ZMod q) : coordMod ω q (boxRep ω y) = y :=
  funext fun i => by simp [coordMod]
theorem LatticeBox.coordMod_surjective : Surjective (coordMod ω q) :=
  RightInverse.surjective (coordMod_boxRep ω q)
theorem LatticeBox.boxRep_injective : Injective (boxRep ω (q := q)) :=
  LeftInverse.injective (coordMod_boxRep ω q)
theorem LatticeBox.coordMod_smul_self : coordMod ω q (q • x) = 0 := funext fun i => by simp [coordMod]
theorem LatticeBox.coordMod_add_smul : coordMod ω q (x + q • y) = coordMod ω q x := by
  rw [map_add, coordMod_smul_self, add_zero]
variable {q}
theorem LatticeBox.repr_boxRep_mem [NeZero q] (y : δ → ZMod q) (i : δ) :
    ω.repr (boxRep ω y) i ∈ Set.Ico (0 : ℤ) q := by
  simpa [← ZMod.natCast_val] using (y i).val_lt
theorem LatticeBox.exists_bijective_boxRep_eq {n q' : ℕ} [NeZero q] [NeZero q'] (eq : n = q * q') :
    ∃ high : (δ → ZMod n) → δ → ZMod q', Bijective (fun y => (coordMod ω q (boxRep ω y), high y)) ∧
      ∀ y, boxRep ω (coordMod ω q (boxRep ω y)) + q • boxRep ω (high y) = boxRep ω y := by
  subst eq
  let high (y : δ → ZMod (q * q')) := coordMod ω q' (boxDiv ω q (boxRep ω y))
  have quotient (y) : boxRep ω (high y) = boxDiv ω q (boxRep ω y) := ω.ext_elem fun i => by
    have lt : (y i).val / q < q' := Nat.div_lt_of_lt_mul (y i).val_lt
    simpa [high, coordMod, ZMod.coe_intCast] using congrArg Int.ofNat (Nat.mod_eq_of_lt lt)
  have digits (y) : boxRep ω (coordMod ω q (boxRep ω y)) + q • boxRep ω (high y) = boxRep ω y := by
    rw [quotient, boxRep_add_smul_boxDiv]
  refine ⟨high, Injective.bijective_of_nat_card_le (fun y y' eq => boxRep_injective ω _ ?_)
    (by simp [Nat.card_fun, mul_pow]), digits⟩
  rw [← digits, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2, digits]
variable {ω x} in
theorem LatticeBox.coordMod_eq_zero_iff : coordMod ω q x = 0 ↔ ∃ y, x = q • y :=
  ⟨fun zero => ⟨_, by simpa [zero, boxRep] using (boxRep_add_smul_boxDiv ω q x).symm⟩,
    fun ⟨_, eq⟩ => eq ▸ coordMod_smul_self ..⟩
end Arithmetic
variable {ω} {m q q' : ℕ} {U V T : SampleSpace → Λ} {Z : SampleSpace → β} {Z' : SampleSpace → α}
namespace LatticeBox.UniformMod
variable {Λ' G : Type} [AddCommGroup Λ'] [AddCommGroup G]
section
variable (h : UniformMod m V Z)
include h
theorem uniform : Uniform (coordMod ω m ∘ V) :=
  (h.uniform_comp _ (coordMod_surjective ω m) (coordMod_smul_self ω m)).1
theorem independent : Independent (coordMod ω m ∘ V) Z :=
  (h.uniform_comp _ (coordMod_surjective ω m) (coordMod_smul_self ω m)).2
theorem dependsOnFinite_right : DependsOnFinite Z :=
  (h.uniform_comp (G := Unit) 0 (surjective_to_subsingleton _) fun _ => rfl).2.right
theorem of_independent (indep : Independent V Z') : UniformMod m V Z' :=
  ⟨h.dependsOnFinite, fun π onto kills => ⟨(h.uniform_comp π onto kills).1, indep.comp_left π⟩⟩
theorem exists_copy : ∃ σ : LocalPerm, Independent (σ • V) V ∧ σ • σ • V = V ∧
    UniformMod m (σ • V) V ∧ UniformMod m V (σ • V) :=
  let ⟨σ, fresh, twice⟩ := h.dependsOnFinite.exists_smul_smul_eq
  have copy : UniformMod m (σ • V) V := ⟨fresh.left, fun π onto kills =>
    ⟨(h.uniform_comp π onto kills).1.smul σ, fresh.comp_left π⟩⟩
  ⟨σ, fresh, twice, copy, h.of_independent fresh.symm⟩
theorem unconditional : UniformMod m V := h.of_independent h.dependsOnFinite.independent_unit
theorem uniform_comp_pair {U : SampleSpace → Λ'} (hU : UniformMod q U V) {π : Λ × Λ' →+ G}
    (onto : Surjective π) (left : ∀ x, ∃ y, (m • x, y) ∈ π.ker) (right : ∀ y, (0, q • y) ∈ π.ker) :
    Uniform (π ∘ pair V U) := by
  obtain ⟨f, g, rfl⟩ : ∃ f g, π = .coprod f g := ⟨_, _, π.coprod_unique.symm⟩
  let φ := QuotientAddGroup.mk' g.range
  have same (x y) : φ (f x) = φ (f.coprod g (x, y)) := by simp [φ]
  obtain ⟨second, indep⟩ : Uniform (g.rangeRestrict ∘ U) ∧ Independent (g.rangeRestrict ∘ U) V :=
    hU.uniform_comp _ g.rangeRestrict_surjective fun y => Subtype.ext (by simpa using right y)
  have covers : Surjective (φ.comp f) :=
    ((QuotientAddGroup.mk'_surjective _).comp onto).forall.2 fun x => ⟨x.1, same ..⟩
  have kills (x) : φ (f (m • x)) = 0 := by
    obtain ⟨y, mem⟩ := left x
    rw [same _ y, AddMonoidHom.mem_ker.1 mem, map_zero]
  have first : Uniform (φ ∘ f ∘ V) := (h.uniform_comp _ covers kills).1
  exact second.add_of_uniform_mk (indep.comp id f) first
theorem mono (hq : q ∣ m) : UniformMod q V Z := by
  obtain ⟨k, rfl⟩ := hq
  exact ⟨h.dependsOnFinite, fun π onto kills =>
    h.uniform_comp π onto fun x => by simp [mul_smul, kills]⟩
omit h in
theorem pow_mono {k n : ℕ} (h : UniformMod (q ^ n) V Z) (le : k ≤ n) : UniformMod (q ^ k) V Z :=
  h.mono (pow_dvd_pow q le)
theorem map (f : Λ →+ Λ') (onto : Surjective f) : UniformMod m (f ∘ V) Z :=
  ⟨h.dependsOnFinite.comp f, fun π covers kills =>
    h.uniform_comp (π.comp f) (covers.comp onto) fun x => by simpa using kills (f x)⟩
theorem add (hT : T.FactorsThrough Z) : UniformMod m (V + T) Z := by
  obtain ⟨t, rfl⟩ := (factorsThrough_iff T).1 hT
  refine ⟨h.dependsOnFinite.add (h.dependsOnFinite_right.comp t), fun π onto kills => ?_⟩
  obtain ⟨uniform, indep⟩ := h.uniform_comp π onto kills
  simpa only [map_comp_add] using! uniform.add_comp_and_independent indep (π ∘ t)
theorem add_smul_self (hT : DependsOnFinite T) : UniformMod m (V + m • T) Z :=
  ⟨h.dependsOnFinite.add (hT.comp (m • ·)), fun π onto kills => by
    simpa [comp_def, kills, -map_nsmul] using h.uniform_comp π onto kills⟩
theorem sub (hT : T.FactorsThrough Z) : UniformMod m (V - T) Z := by
  simpa only [sub_eq_add_neg] using! h.add (hT.comp_left Neg.neg)
theorem sub_left (hT : T.FactorsThrough Z) : UniformMod m (T - V) Z := by
  simpa only [sub_eq_neg_add] using! (h.map negAddMonoidHom neg_surjective).add hT
theorem prodMk {U : SampleSpace → Λ'} (hU : UniformMod m U Z') (hV : V.FactorsThrough Z') :
    UniformMod m (pair V U) := by
  have given : UniformMod m U V :=
    ⟨hU.dependsOnFinite,
      fun π onto kills => (hU.uniform_comp π onto kills).imp_right (·.mono .rfl hV)⟩
  refine ⟨h.dependsOnFinite.prodMk hU.dependsOnFinite, fun π onto kills => ?_⟩
  have uniform : Uniform (π ∘ pair V U) := h.uniform_comp_pair given onto
    (fun x => ⟨0, by simpa using kills (x, 0)⟩) fun y => by simpa using kills (0, y)
  exact ⟨uniform, uniform.dependsOnFinite.independent_unit⟩
end
theorem pair_add_smul [DistribSMul Λ Λ] (h : UniformMod m (pair V U) Z) (u : Λ) :
    UniformMod m (pair (V + u • U) U) Z :=
  h.map (.mk' (fun x => (x.1 + u • x.2, x.2)) fun x y => by simp [add_add_add_comm])
    fun x => ⟨(x.1 - u • x.2, x.2), by simp⟩
theorem uniform_pair (h : UniformMod m (pair V U) Z) :
    Uniform (pair (coordMod ω m ∘ V) (coordMod ω m ∘ U)) :=
  have onto := coordMod_surjective ω m
  (h.uniform_comp ((coordMod ω m).prodMap (coordMod ω m)) (onto.prodMap onto) fun _ =>
    Prod.ext (coordMod_smul_self ..) (coordMod_smul_self ..)).1
variable {U : SampleSpace → Λ'} (h : UniformMod m (pair V U) Z)
include h
theorem fst : UniformMod m V Z := h.map (.fst Λ Λ') Prod.fst_surjective
theorem snd : UniformMod m U Z := h.map (.snd Λ Λ') Prod.snd_surjective
theorem swap : UniformMod m (pair U V) Z :=
  h.map (.mk' Prod.swap fun _ _ => rfl) Prod.swap_surjective
end LatticeBox.UniformMod
variable (ω) in
theorem LatticeBox.uniformMod_boxRep {E : SampleSpace → δ → ZMod q} (hE : Uniform E)
    (indep : Independent E Z) : UniformMod q (boxRep ω ∘ E) Z := by
  refine ⟨hE.dependsOnFinite.comp _, fun π onto kills => ⟨?_, indep.comp_left (π ∘ boxRep ω)⟩⟩
  have ker : (coordMod ω q).ker ≤ π.ker := fun _ zero =>
    have ⟨y, eq⟩ := coordMod_eq_zero_iff.1 zero
    eq ▸ kills y
  obtain ⟨φ, rfl⟩ : ∃ φ : _ →+ _, φ.comp (coordMod ω q) = π :=
    ⟨(coordMod ω q).liftOfSurjective (coordMod_surjective ω q) ⟨π, ker⟩, by simp⟩
  simpa [comp_def] using
    hE.comp (.of_surjective_addMonoidHom φ (.of_comp (g := coordMod ω q) onto))
variable (m) in
theorem Discrete.DependsOnFinite.exists_uniformMod [NeZero m] (hZ : DependsOnFinite Z)
    (ω : Basis δ ℤ Λ) :
    ∃ U : SampleSpace → Λ, UniformMod m U Z ∧ Independent U Z :=
  have ⟨_, hE, fresh⟩ := hZ.exists_uniform_independent (δ → ZMod m)
  ⟨_, uniformMod_boxRep ω hE fresh, fresh.comp_left _⟩
section Norm
variable (ω) in
def LatticeBox.CoordLE (V : α → Λ) (B : ℕ) : Prop := ∀ o i, |ω.repr (V o) i| ≤ B
variable {D : α → Λ} {B B' : ℕ}
omit [Fintype δ] in
theorem LatticeBox.CoordLE.mono (h : CoordLE ω D B) (le : B ≤ B') : CoordLE ω D B' :=
  fun o i => by grw [h o i, le]
omit [Fintype δ] in
theorem LatticeBox.CoordLE.nsmul (h : CoordLE ω D B) (q : ℕ) : CoordLE ω (q • D) (q * B) :=
  fun o i => by simpa [abs_mul] using mul_le_mul_of_nonneg_left (h o i) q.cast_nonneg
variable (ω)
theorem LatticeBox.exists_coordLE (finite : (Set.range D).Finite) : ∃ B, CoordLE ω D B := by
  obtain ⟨B, le⟩ := (finite.image2 (fun x i => (ω.repr x i).natAbs) Set.finite_univ).bddAbove
  exact ⟨B, fun o i => by simpa [← Int.ofNat_le] using le ⟨_, ⟨o, rfl⟩, i, trivial, rfl⟩⟩
theorem LatticeBox.exists_coordLE_comp (f : Λ →+ Λ) :
    ∃ C, ∀ {D : α → Λ} {B}, CoordLE ω D B → CoordLE ω (f ∘ D) (C * B) := by
  obtain ⟨C, bounded⟩ := exists_coordLE ω (Set.finite_range (f <| ω ·))
  refine ⟨Fintype.card δ * C, fun {D B} h o i => ?_⟩
  calc |ω.repr (f (D o)) i| = |∑ j, ω.repr (D o) j * ω.repr (f (ω j)) i| := by
        conv_lhs => rw [← ω.sum_repr (D o)]
        simp [-Basis.sum_repr]
    _ ≤ ∑ _ : δ, (B * C : ℤ) := by grw [Finset.abs_sum_le_sum_abs, (abs_mul ..).le, bounded _, h o]
    _ = _ := by simp [mul_assoc, mul_comm (B : ℤ)]
theorem LatticeBox.coordLE_boxRep [NeZero q] : CoordLE ω (boxRep ω (q := q)) q :=
  fun y i => by grind [repr_boxRep_mem ω y i]
structure LatticeBox.FillsBox (q B : ℕ) (V : SampleSpace → Λ) : Prop extends UniformMod q V where
  near : ∀ o i, ω.repr (V o) i ∈ Set.Ico (-B : ℤ) (q + B)
theorem LatticeBox.fillsBox_boxRep [NeZero q] {E : SampleSpace → δ → ZMod q} (hE : Uniform E) :
    FillsBox ω q 0 (boxRep ω ∘ E) where
  toUniformMod := uniformMod_boxRep ω hE hE.dependsOnFinite.independent_unit
  near o := by simpa using repr_boxRep_mem ω (E o)
variable {ω}
section
omit [Fintype δ]
theorem LatticeBox.FillsBox.add (h : FillsBox ω q B V) (indep : Independent V T) (short : CoordLE ω T B') :
    FillsBox ω q (B' + B) (V + T) where
  toUniformMod := ((h.of_independent indep).add .rfl).unconditional
  near o i := by simpa using by grind [h.near o i, short o i]
theorem LatticeBox.FillsBox.mono (h : FillsBox ω q B V) (le : B ≤ B') : FillsBox ω q B' V :=
  { h with near o i := by grind [h.near o i] }
theorem LatticeBox.FillsBox.coordLE (h : FillsBox ω q B V) : CoordLE ω V (q + B) :=
  fun o i => by grind [h.near o i]
end
open Finset in
open scoped BigOperators in
theorem LatticeBox.expect_abs_ediv_le [NeZero q] [Fintype α] [Nonempty α] {s : α → ℤ}
    (balanced : IsBalanced fun w => (s w : ZMod q)) (near : ∀ w, s w ∈ Set.Ico (-B : ℤ) (q + B))
    (le : B ≤ q) : 𝔼 w, |((s w / q : ℤ) : ℝ)| ≤ 2 * B / q := by
  let edge : Finset (ZMod q) := (Ico (-B : ℤ) B).image Int.cast
  have values (w) : |s w / q| ≤ if (s w : ZMod q) ∈ edge then 1 else 0 := by
    have pos : (0 : ℤ) < q := mod_cast NeZero.pos _
    have lower : s w ∈ Ico (-B : ℤ) B → (s w : ZMod q) ∈ edge := mem_image_of_mem _
    have upper : s w - q ∈ Ico (-B : ℤ) B → (s w : ZMod q) ∈ edge :=
      fun mem => mem_image.2 ⟨_, mem, by simp⟩
    rw [abs_le, Int.le_ediv_iff_mul_le pos, Int.ediv_le_iff_le_mul pos]
    grind [near w]
  calc _ ≤ univ.prob (· ∈ edge) := by
        rw [← balanced.prob_comp, prob_eq_expect]
        exact expect_le_expect fun w _ => mod_cast values w
    _ = #(edge) / q := by simp [prob]
    _ ≤ 2 * B / q := by
        grw [card_image_le, show #(Ico (-B : ℤ) B) = 2 * B by grind [Int.card_Ico], Nat.cast_mul]
        rfl
open Real in
open scoped BigOperators in
theorem LatticeBox.FillsBox.sqrt_entropy_sub_boxRep_le [NeZero q] (h : FillsBox ω q B V) {K : ℝ} (hK : 1 ≤ K)
    (le : K ^ 4 * B ≤ q) :
    √(entropy (V - boxRep ω ∘ coordMod ω q ∘ V)) ≤ 2 * √(Fintype.card δ) / K := by
  obtain ⟨I, v, rfl⟩ := h.dependsOnFinite.exists_eq_comp_pattern
  let c (w i) : ℤ := ω.repr (v w) i / q
  have B_le : B ≤ q := mod_cast (le_mul_of_one_le_left B.cast_nonneg (one_le_pow₀ hK)).trans le
  have rare (i) : 𝔼 w, |(c w i : ℝ)| ≤ 2 / K ^ 4 := by
    have balanced : IsBalanced fun w => (ω.repr (v w) i : ZMod q) :=
      (uniform_pattern I).isBalanced_of_comp (h.uniform.apply i)
    grw [expect_abs_ediv_le balanced ((pattern_surjective I).forall.2 (h.near · i)) B_le]
    rw [div_le_div_iff₀ (mod_cast NeZero.pos q) (by positivity)]
    linarith
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ = entropy ((q • boxDiv ω q ∘ v) ∘ pattern I) :=
        congrArg _ (sub_eq_of_eq_add' (boxRep_add_smul_boxDiv_comp ..).symm)
    _ = Finset.univ.entropy (q • boxDiv ω q ∘ v) := (uniform_pattern I).entropy_comp _
    _ ≤ Finset.univ.entropy c :=
        Finset.entropy_le_of_factorsThrough fun _ _ => congrArg (q • ω.equivFun.symm ·)
    _ ≤ Fintype.card δ * (log (1 + 2 / K ^ 2) + K ^ 2 * (2 / K ^ 4)) :=
        entropy_le_of_expect_abs_le (by positivity) rare
    _ ≤ _ := by
        grw [log_le_sub_one_of_pos (by positivity), div_pow, mul_pow, sq_sqrt (by positivity)]
        exact le_of_eq (by field)
end Norm
end
end
end

-- Lib.Probability.SmallCarry
section
open Function Discrete LatticeBox
noncomputable section
section
namespace HeightUpperBound
end HeightUpperBound
open HeightUpperBound
variable {Γ Γ' Δ G G' κ : Type} [AddCommGroup Γ] [AddCommGroup Γ'] [AddCommGroup G]
  [AddCommGroup G'] {e e' : ℝ} {φ : Γ → G} {ψ : Δ → Γ} {t : Δ → G}
theorem Real.sqrt_add_le (x y : ℝ) : √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_left (by positivity), add_sq', Real.sq_sqrt', Real.sq_sqrt']
  grw [← le_max_left x, ← le_max_left y]
  exact le_add_of_nonneg_right (by positivity)
variable (φ ψ t) in
def HeightUpperBound.carry (p : Γ × Δ) : G := φ p.1 + t p.2 - φ (p.1 + ψ p.2)
def HeightUpperBound.HasSmallCarry (e : ℝ) (φ : Γ → G) (ψ : Δ → Γ) (t : Δ → G) : Prop :=
  ∀ ⦃P⦄, Uniform P → √(entropy (carry φ ψ t ∘ P)) ≤ e
namespace HeightUpperBound.HasSmallCarry
theorem of_map_add (h : ∀ x d, φ (x + ψ d) = φ x + t d) : HasSmallCarry 0 φ ψ t := fun _ _ => by
  simp [comp_def, carry, h, entropy_const]
theorem comp (h : HasSmallCarry e φ ψ t) {F : Type} [FunLike F G G'] [AddMonoidHomClass F G G']
    (T : F) : HasSmallCarry e (T ∘ φ) ψ (T ∘ t) := fun P hP => by
  grw [← h hP, ← entropy_le_of_factorsThrough (hP.dependsOnFinite.comp _)]
  exact fun _ _ eq => by simpa [carry] using congrArg T eq
theorem prod {φ' : Γ' → G'} {ψ' : Δ → Γ'} {t' : Δ → G'} (h : HasSmallCarry e φ ψ t)
    (h' : HasSmallCarry e' φ' ψ' t') :
    HasSmallCarry (e + e') (Prod.map φ φ') (pair ψ ψ') (pair t t') := fun P hP => by
  have fst : Uniform (Prod.map Prod.fst id ∘ P) := hP.comp (isBalanced_fst.prodMap isBalanced_id)
  have snd : Uniform (Prod.map Prod.snd id ∘ P) := hP.comp (isBalanced_snd.prodMap isBalanced_id)
  grw [← h fst, ← h' snd, ← Real.sqrt_add_le,
    ← entropy_pair_le (fst.dependsOnFinite.comp _) (snd.dependsOnFinite.comp _)]
  rfl
end HeightUpperBound.HasSmallCarry
variable {q m : ℕ} {τ : Δ → κ → ℤ}
variable [Fintype κ]
abbrev HeightUpperBound.leastResidue : (κ → ZMod q) → κ → ℤ := boxRep (Pi.basisFun ℤ κ)
abbrev HeightUpperBound.cubeMod (q : ℕ) : (κ → ℤ) →+ κ → ZMod q := coordMod (Pi.basisFun ℤ κ) q
theorem HeightUpperBound.abs_leastResidue_le [NeZero q] (x : κ → ZMod q) (k : κ) : |(leastResidue x k : ℝ)| ≤ q :=
  mod_cast coordLE_boxRep (Pi.basisFun ℤ κ) x k
theorem HeightUpperBound.uniformMod_leastResidue (dvd : m ∣ q) ⦃E : SampleSpace → κ → ZMod q⦄
    (hE : Uniform E) : UniformMod m (leastResidue ∘ E) :=
  (uniformMod_boxRep _ hE hE.dependsOnFinite.independent_unit).mono dvd
variable (κ) in
noncomputable abbrev HeightUpperBound.carryBound : ℝ := 2 * √(Fintype.card κ)
theorem HeightUpperBound.carryBound_le_carryBound_sum : carryBound κ ≤ carryBound (κ ⊕ κ) := by
  grw [carryBound, carryBound, Fintype.card_sum, ← Nat.le_add_right]
theorem HeightUpperBound.hasSmallCarry_leastResidue_of_abs_le [NeZero q] {K : ℝ} (hK : 1 ≤ K)
    (small : ∀ d k, K ^ 4 * |(τ d k : ℝ)| ≤ q) :
    HasSmallCarry (carryBound κ / K) leastResidue (cubeMod q ∘ τ) τ := fun P hE => by
  obtain ⟨E, D, rfl⟩ : ∃ E D, P = pair E D := ⟨_, _, rfl⟩
  let ω := Pi.basisFun ℤ κ
  let B := ⌊q / K ^ 4⌋₊
  have pos : 0 < K ^ 4 := by positivity
  have budget : K ^ 4 * B ≤ q := (le_div_iff₀' pos).1 (Nat.floor_le (by positivity))
  have short : CoordLE ω (τ ∘ D) B := fun o k => by
    simpa [ω, B, Int.natCast_floor_eq_floor (div_nonneg q.cast_nonneg pos.le), Int.le_floor,
      le_div_iff₀' pos] using small (D o) k
  have fills : FillsBox ω q B (boxRep ω ∘ E + τ ∘ D) :=
    (fillsBox_boxRep ω hE.fst).add (hE.independent.comp _ τ) short
  simpa [comp_def, carry] using! fills.sqrt_entropy_sub_boxRep_le hK budget
theorem HeightUpperBound.hasSmallCarry_leastResidue [NeZero q] (ψ : Δ → κ → ZMod q) :
    HasSmallCarry (carryBound κ) leastResidue ψ (leastResidue ∘ ψ) := by
  simpa [comp_def, coordMod_boxRep _ _ _] using hasSmallCarry_leastResidue_of_abs_le (q := q)
    (τ := leastResidue ∘ ψ) le_rfl fun d => by simpa using abs_leastResidue_le (ψ d)
theorem HeightUpperBound.exists_factorsThrough_cubeMod [Finite Δ] (τ : Δ → κ → ℤ) :
    ∃ B : ℕ, τ.FactorsThrough (cubeMod (2 ^ B) ∘ τ) := by
  obtain ⟨B, le⟩ :=
    exists_coordLE (Pi.basisFun ℤ κ) (Set.finite_range fun p : Δ × Δ => τ p.1 - τ p.2)
  refine ⟨B, fun d d' eq => funext fun k => sub_eq_zero.1 ?_⟩
  have dvd : ↑(2 ^ B : ℕ) ∣ τ d k - τ d' k :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun eq k).symm
  exact Int.eq_zero_of_abs_lt_dvd dvd ((le (d, d') k).trans_lt (mod_cast B.lt_two_pow_self))
end
end
end

-- Lib.Convex.Alexandrov
section
open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {p : E → E →L[ℝ] ℝ}
  {z : E}
section Subgradient
variable (hp : ∀ x y, f x + p x (y - x) ≤ f y)
include hp
theorem DifferentiableAt.continuousAt_subgradient [FiniteDimensional ℝ E] (hf : Continuous f)
    (hz : DifferentiableAt ℝ f z) : ContinuousAt p z := by
  let D := fderiv ℝ f z
  have upper (v b) (lt : D v < b) : ∀ᶠ x in 𝓝 z, p x v < b := by
    obtain ⟨t, quotient : t⁻¹ * (f (z + t • v) - f z) < b, ht : 0 < t⟩ :=
      (((hz.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.eventually_lt_const lt).and
        self_mem_nhdsWithin).exists
    filter_upwards [ContinuousAt.eventually_lt (f := fun x ↦ t⁻¹ * (f (x + t • v) - f x))
      (by fun_prop) continuousAt_const quotient] with x quotient
    have le : p x v ≤ t⁻¹ * (f (x + t • v) - f x) := by
      simpa [le_inv_mul_iff₀ ht, le_sub_iff_add_le'] using hp x (x + t • v)
    exact le.trans_lt quotient
  have tendsto (v) : Tendsto (p · v) (𝓝 z) (𝓝 (D v)) :=
    tendsto_order.2 ⟨fun b lt ↦ by simpa using upper (-v) (-b) (by simpa), upper v⟩
  exact continuousAt_clm_apply.2 fun v ↦ continuousAt_of_tendsto_nhds (tendsto v)
theorem integral_subgradient (z d : E) :
    IntervalIntegrable (fun t : ℝ ↦ p (z + t • d) d) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, p (z + t • d) d = f (z + d) - f z := by
  let g (t : ℝ) := -f (z + t • d)
  let S (t : ℝ) := -p (z + t • d) d
  have support (s t) : g t - g s ≤ (t - s) * S s := by
    simpa [g, S, ← sub_smul, add_comm] using hp (z + s • d) (z + t • d)
  simpa [g, S, intervalIntegrable_iff, neg_add_eq_sub, neg_eq_iff_eq_neg] using
    integral_supergradient zero_le_one fun s _ t _ ↦ support s t
theorem HasFDerivAt.isLittleO_of_subgradient {A : E →L[ℝ] E →L[ℝ] ℝ} (hA : HasFDerivAt p A z) :
    (fun d ↦ f (z + d) - (f z + p z d + A d d / 2)) =o[𝓝 0] (‖·‖ ^ 2) := by
  refine .of_bound fun ε hε ↦ ?_
  obtain ⟨r, hr, near : ∀ d ∈ ball 0 r, ‖p (z + d) - p z - A d‖ ≤ ε * ‖d‖⟩ :=
    eventually_nhds_iff_ball.1 ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hA).def hε)
  filter_upwards [ball_mem_nhds 0 hr] with d hd
  obtain ⟨integrable, increment⟩ := integral_subgradient hp z d
  have polynomial : ∫ t in (0 : ℝ)..1, p z d + t * A d d = p z d + A d d / 2 := by
    simp [div_eq_inv_mul]
  calc _ = ‖∫ t in (0 : ℝ)..1, p (z + t • d) d - (p z d + t * A d d)‖ := by
        rw [intervalIntegral.integral_sub integrable (by simp), increment, polynomial, sub_sub, add_assoc]
    _ = ‖∫ t in (0 : ℝ)..1, (p (z + t • d) - p z - A (t • d)) d‖ := by simp [sub_sub]
    _ ≤ ε * ‖d‖ * ‖d‖ * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        replace ht : t ∈ Icc (0 : ℝ) 1 := by simpa using uIoc_subset_uIcc ht
        grw [ContinuousLinearMap.le_opNorm,
          near _ ((convex_ball ..).smul_mem_of_zero_mem (mem_ball_self hr) hd ht),
          norm_smul_of_nonneg ht.1, ht.2, one_mul]
    _ = _ := by simp [sq, mul_assoc]
end Subgradient
variable [FiniteDimensional ℝ E]
theorem ConvexOn.exists_subgradient (hf : ConvexOn ℝ univ f) (z : E) :
    ∃ g : E →L[ℝ] ℝ, ∀ x, f z + g (x - z) ≤ f x := by
  have isOpen : IsOpen {a : E × ℝ | a.1 ∈ univ ∧ f a.1 < a.2} := by
    simpa using isOpen_lt hf.locallyLipschitz.continuous.fst' continuous_snd
  obtain ⟨ℓ, lt⟩ :=
    geometric_hahn_banach_point_open hf.convex_strict_epigraph isOpen (x := (z, f z)) (by simp)
  obtain ⟨⟨g, c⟩, rfl⟩ := (ContinuousLinearMap.coprodEquiv (S := ℝ)).surjective ℓ
  have linear (t) : c t = t * c 1 := by simpa using c.map_smul t 1
  have above (x t) (ht : f x < t) : g z + f z * c 1 < g x + t * c 1 := by
    simpa [← linear] using lt (x, t) ⟨trivial, ht⟩
  have pos : 0 < c 1 := by simpa [add_mul] using above z _ (lt_add_one _)
  refine ⟨-(c 1)⁻¹ • g, fun x ↦ le_of_forall_gt fun t ht ↦ ?_⟩
  simp [field]
  linarith [above x t ht]
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
theorem LocallyLipschitz.ae_differentiableAt (hf : LocallyLipschitz f) :
    ∀ᵐ z ∂μ, DifferentiableAt ℝ f z := by
  choose K lipschitz using fun k : ℕ ↦
    hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 k)
  filter_upwards [ae_all_iff.2 fun k ↦ (lipschitz k).ae_differentiableWithinAt_of_mem] with z within
  obtain ⟨k, lt⟩ := exists_nat_gt (dist z 0)
  exact (within k lt.le).differentiableAt (closedBall_mem_nhds_of_mem lt)
theorem LipschitzWith.ae_forall_exists_hasFDerivAt {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G) :
    ∀ᵐ z ∂μ, ∀ y, G y = z → ∃ B : E ≃L[ℝ] E, HasFDerivAt G (B : E →L[ℝ] E) y := by
  let ν : Measure E := μH[Module.finrank ℝ E]
  refine (μ.absolutelyContinuous_isAddHaarMeasure ν).ae_le ?_
  let D := {y | DifferentiableAt ℝ G y}
  have rademacher : ν (G '' Dᶜ) = 0 := by
    grw [← nonpos_iff_eq_zero, hG.hausdorffMeasure_image_le (by positivity),
      mem_ae_iff.1 hG.ae_differentiableAt, mul_zero]
  have sard : ν (G '' {y ∈ D | (fderiv ℝ G y).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero ν
      (fun y hy ↦ hy.1.hasFDerivAt.hasFDerivWithinAt) fun y hy ↦ hy.2
  filter_upwards [compl_mem_ae_iff.2 rademacher, compl_mem_ae_iff.2 sard] with z smooth regular y eq
  obtain ⟨mem, ne⟩ : y ∈ D ∧ (fderiv ℝ G y).det ≠ 0 := by grind
  exact ⟨(fderiv ℝ G y).toContinuousLinearEquivOfDetNeZero ne, mem.hasFDerivAt⟩
theorem AntilipschitzWith.ae_differentiableAt {Y : E → E} {L : ℝ≥0} (hY : AntilipschitzWith L Y) :
    ∀ᵐ z ∂μ, ContinuousAt Y z → DifferentiableAt ℝ Y z := by
  obtain ⟨G₀, inverse⟩ := hY.injective.hasLeftInverse
  have lipschitz : LipschitzOnWith L G₀ (range Y) := by simpa [LipschitzOnWith, inverse _]
  obtain ⟨G, hG, eq⟩ := lipschitz.extend_finite_dimension
  replace inverse (z) : G (Y z) = z := (eq (mem_range_self z)).symm.trans (inverse z)
  filter_upwards [hG.ae_forall_exists_hasFDerivAt μ] with z sard hz
  obtain ⟨B, hB⟩ := sard (Y z) (inverse z)
  exact (hB.of_local_left_inverse hz (.of_forall inverse)).differentiableAt
theorem ae_differentiableAt_of_monotone (monotone : ∀ x y, 0 ≤ (p x - p y) (x - y)) :
    ∀ᵐ z ∂μ, ContinuousAt p z → DifferentiableAt ℝ p z := by
  obtain ⟨J, c, coercive : ∀ d, ‖d‖ ^ 2 ≤ c * J d d⟩ := exists_sq_norm_le_mul_apply E
  let Y (x) := J x + p x
  have expands : AntilipschitzWith c Y := .of_le_mul_dist fun x y ↦ by
    have le := calc ‖x - y‖ * ‖x - y‖
      _ ≤ c * (J (x - y) (x - y) + (p x - p y) (x - y)) := by
        grw [← sq, coercive, ← monotone, add_zero]
      _ = c * (Y x - Y y) (x - y) := by simp [Y, add_sub_add_comm]
      _ ≤ c * ‖Y x - Y y‖ * ‖x - y‖ := by
        grw [mul_assoc, ← ContinuousLinearMap.le_opNorm, ← Real.le_norm_self]
    obtain rfl | ne := eq_or_ne x y
    · simp
    · simpa [dist_eq_norm, sub_eq_zero, ne] using le
  filter_upwards [(J.symm.antilipschitzWith.comp expands).ae_differentiableAt μ] with z hY hz
  simpa [Y] using (J.symm.comp_differentiableAt_iff.1 (hY (by fun_prop))).fun_sub J.differentiableAt
theorem ConvexOn.ae_exists_isLittleO (hf : ConvexOn ℝ univ f) :
    ∀ᵐ z ∂μ, ∃ (g : E →L[ℝ] ℝ) (A : E →L[ℝ] E →L[ℝ] ℝ), (∀ x, f z + g (x - z) ≤ f x) ∧
      (fun d ↦ f (z + d) - (f z + g d + A d d / 2)) =o[𝓝 0] (‖·‖ ^ 2) := by
  choose p hp using hf.exists_subgradient
  have monotone (x y) : 0 ≤ (p x - p y) (x - y) := by
    simp only [sub_apply, map_sub] at hp ⊢
    linarith [hp x y, hp y x]
  have continuous := hf.locallyLipschitz.continuous
  filter_upwards [ae_differentiableAt_of_monotone μ monotone,
    hf.locallyLipschitz.ae_differentiableAt μ] with z slope differentiable
  have hz : DifferentiableAt ℝ p z := slope (differentiable.continuousAt_subgradient hp continuous)
  exact ⟨p z, _, hp z, hz.hasFDerivAt.isLittleO_of_subgradient hp⟩
end

-- Lib.Convex.SecondOrder
section
open Filter Topology Set MeasureTheory
variable (ν : Seminorm ℝ (ℝ × ℝ))
theorem Seminorm.ae_exists_tendsto_mul_sub :
    ∀ᵐ z, ∃ (g : ℝ × ℝ →L[ℝ] ℝ) (B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ), g z = ν z ∧ (∀ x, g x ≤ ν x) ∧
      ∀ w, Tendsto (fun y : ℝ => y * (ν (w + y • z) - g (w + y • z))) atTop (𝓝 (B w w / 2)) := by
  filter_upwards [ν.convexOn.ae_exists_isLittleO volume] with z ⟨g, B, support, expansion⟩
  have norming : g z = ν z := le_antisymm
    (by simpa using (support (z + z)).trans (map_add_le_add ..)) (by simpa using support 0)
  refine ⟨g, B, norming, by simpa [norming] using support, fun w => ?_⟩
  let d (y : ℝ) := y⁻¹ • w
  have small : Tendsto d atTop (𝓝 0) := tendsto_inv_atTop_zero.zero_smul_const w
  have error : (fun y => ν (z + d y) - (ν z + g (d y) + B (d y) (d y) / 2)) =o[atTop] (·⁻¹ ^ 2) :=
    (expansion.comp_tendsto small).trans_isBigO
      (.of_bound (‖w‖ ^ 2) (by simp [d, norm_smul, mul_pow, mul_comm]))
  refine tendsto_sub_nhds_zero_iff.1 (error.tendsto_div_nhds_zero.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with y hy
  have scaled : ν (w + y • z) = y * ν (z + d y) := by
    simpa [d, hy.ne', abs_of_pos hy, add_comm] using map_smul_eq_mul ν y (z + d y)
  simp [scaled, d, norming, field]
  ring
theorem Seminorm.exists_tendsto_mul_sub (pos : ∀ p ≠ 0, 0 < ν p) :
    ∃ (e u : ℝ × ℝ) (κ : ℝ), LinearIndependent ℝ ![e, u] ∧ ν u = 1 ∧
      ∀ x, Tendsto (fun y => y * (ν (x • e + y • u) - y)) atTop (𝓝 (κ * x ^ 2)) := by
  obtain ⟨z, ⟨g, B, norming, -, limit⟩, ne⟩ :=
    (ν.ae_exists_tendsto_mul_sub.and (volume.ae_ne 0)).exists
  set m := ν z
  have hm : 0 < m := pos z ne
  obtain ⟨e, he : g e = 0, e_ne⟩ := (Submodule.ne_bot_iff _).1
    (g.toLinearMap.ker_ne_bot_of_finrank_lt (by simp))
  have independent : LinearIndependent ℝ ![e, m⁻¹ • z] :=
    (LinearIndependent.pair_iff' e_ne).2 fun a eq => by
      simpa [he, norming, hm.ne'] using congrArg g eq
  refine ⟨_, _, m * (B e e / 2), independent, by simp [map_smul_eq_mul, m, hm.ne'], fun x => ?_⟩
  convert ((limit (x • e)).comp (tendsto_id.atTop_div_const hm)).const_mul m using 2 with y
  · simp [he, norming, smul_smul, div_eq_mul_inv]
    field
  · simp
    ring
theorem Seminorm.exists_nearly_straight_paths (v : ℝ × ℝ) {X : Set (ℝ × ℝ)} (hX : X.Finite)
    {η : ℝ} (pos : 0 < η) :
    ∃ e e', ∀ x ∈ X, ν (x - e) + ν v + ν (e' - (x + v)) ≤ ν (e' - e) + η := by
  have isOpen : IsOpen {u | ν (u - v) < η / 2} :=
    isOpen_lt (ν.convexOn.locallyLipschitz.continuous.comp (by fun_prop)) continuous_const
  obtain ⟨u, ⟨g, B, norming, le, limit⟩, near : ν (u - v) < η / 2⟩ :=
    (volume.dense_of_ae ν.ae_exists_tendsto_mul_sub).exists_mem_open isOpen ⟨v, by simpa⟩
  have linear (w) : Tendsto (fun M : ℝ => ν (w + M • u) - g (w + M • u)) atTop (𝓝 0) :=
    ((limit w).div_atTop tendsto_id).congr'
      ((eventually_ne_atTop 0).mono fun _ => mul_div_cancel_left₀ _)
  have gap : ν v - g v < η := by linarith [le_map_add_map_sub' ν v u, le (u - v), g.map_sub u v]
  have straight (x) (_ : x ∈ X) : ∀ᶠ M : ℝ in atTop,
      ν (x + M • u) + ν v + ν (-(x + v) + M • u) ≤ ν (M • u + M • u) + η := by
    filter_upwards [((linear x).add (linear (-(x + v)))).eventually_lt_const
      (show _ < η - (ν v - g v) by linarith)] with M far
    have segment : g (M • u + M • u) ≤ ν (M • u + M • u) := le _
    simp only [map_add, map_neg] at far segment
    linarith
  obtain ⟨M, far⟩ := (hX.eventually_all.2 straight).exists
  exact ⟨-(M • u), M • u, by simpa only [sub_neg_eq_add, neg_add_eq_sub] using far⟩
end

-- Lib.Combinatorics.FermionSplit
section
open Finset Real
open Fintype (card)
namespace Matrix
variable {α R : Type*}
def partialTranspose {β : Type*} (T : Matrix (α × β) (α × β) R) : Matrix (α × β) (α × β) R :=
  of fun (a, b) (a', b') => T (a', b) (a, b')
end Matrix
open Matrix (piKronecker piKronecker_mul)
open scoped Matrix
namespace Fermion
variable {M N m : ℕ}
noncomputable def createWord (K : ℕ) (y : Fin N → Fin 2) :
    Matrix (Fin N → State M) (Fin N → State M) ℤ :=
  ∑ j : Fin N → Fin (2 * M) with ∑ i, (j i : ℕ) = K,
    piKronecker fun i => createDifference (j i) (y i)
theorem energy_mem_Icc_of_createWord_ne_zero {K y} {g h : Fin N → State M}
    (ne : createWord K y g h ≠ 0) :
    ∑ i, energy (g i) + N * M ∈ Set.Icc (∑ i, energy (h i) + K) (∑ i, energy (h i) + K + N) := by
  rw [createWord, Matrix.sum_apply] at ne
  obtain ⟨j, level, entry⟩ := exists_ne_zero_of_sum_ne_zero ne
  obtain rfl : ∑ i, (j i : ℕ) = K := (mem_filter.1 level).2
  have step (i) : energy (g i) + M ∈ Set.Icc (energy (h i) + j i) (energy (h i) + j i + 1) :=
    energy_mem_Icc_of_createDifference_ne_zero (y := y i) fun zero =>
      entry (prod_eq_zero (mem_univ i) zero)
  constructor
  · simpa [sum_add_distrib] using sum_le_sum fun i (_ : i ∈ univ) => (step i).1
  · simpa [sum_add_distrib] using sum_le_sum fun i (_ : i ∈ univ) => (step i).2
variable (M N m) in
noncomputable def levelTerm (K : ℕ) :
    Matrix (lowEnergyStates M N m × (Fin N → Fin 2)) (lowEnergyStates M N m × (Fin N → Fin 2)) ℤ :=
  .of fun (g, x) (h, y) =>
    (piKronecker (fun i => annihilateLetter M (x i)) * createWord (M := M) K y) g h
theorem levelTerm_eq_createWord_mul (K : ℕ) (g x h y) : levelTerm M N m K (g, x) (h, y) =
    (createWord (M := M) K y * piKronecker fun i => -annihilateLetter M (x i)) g h := by
  simp only [levelTerm, Matrix.of_apply, createWord, mul_sum, sum_mul, ← piKronecker_mul,
    annihilateLetter_mul_createDifference]
theorem sum_levelTerm (low : m < M) {D : ℕ} (hD : N * (2 * M) < D) :
    ∑ K ∈ range D, levelTerm M N m K = 1 := by
  have cheap (h : lowEnergyStates M N m) (i) : energy (h.1 i) < M :=
    calc _ ≤ ∑ i, energy (h.1 i) :=
          single_le_sum_of_canonicallyOrdered (f := fun i => energy (h.1 i)) (mem_univ i)
      _ < M := (mem_filter.1 h.2).2.trans_lt low
  have level_lt (j : Fin N → Fin (2 * M)) : ∑ i, (j i : ℕ) ∈ range D := by
    grw [mem_range, Fin.is_le']
    simpa
  ext ⟨g, x⟩ ⟨h, y⟩
  calc (∑ K ∈ range D, levelTerm M N m K) (g, x) (h, y)
      = ∏ i, ∑ j : Fin (2 * M),
          (annihilateLetter M (x i) * createDifference j (y i)) (g.1 i) (h.1 i) := by
        simp only [levelTerm, createWord, mul_sum, ← piKronecker_mul, Matrix.sum_apply,
          Matrix.of_apply, Fintype.prod_sum]
        exact sum_fiberwise_of_maps_to (fun j _ => level_lt j) _
    _ = ∏ i, if h.1 i = g.1 i ∧ x i = y i then 1 else 0 :=
        prod_congr rfl fun i _ =>
          sum_annihilateLetter_mul_createDifference (cheap g i) (cheap h i) (x i) (y i)
    _ = _ := by
        simp only [Fintype.prod_boole, forall_and, ← funext_iff, Matrix.one_apply, Prod.ext_iff,
          Subtype.ext_iff, eq_comm]
theorem exists_rank_le_card_lowEnergyStates {W : Type} [Fintype W] {a c : ℕ}
    {T : Matrix (lowEnergyStates M N m × W) (lowEnergyStates M N m × W) ℤ} (ne : T ≠ 0)
    {P Q : W → Matrix (Fin N → State M) (Fin N → State M) ℤ}
    (eq : ∀ g x h y, T (g, x) (h, y) = (P x * Q y) g h)
    (shift : ∀ y b h, Q y b h ≠ 0 → ∑ i, energy (b i) + a ≤ ∑ i, energy (h i) + c) :
    ∃ e, e + a = m + c ∧ T.rank ≤ #(lowEnergyStates M N e) := by
  let V : Matrix _ (lowEnergyStates M N m × W) ℤ := .of fun b (h, y) => Q y b h
  obtain rfl : T = Matrix.of (fun r => P r.2 r.1) * V := Matrix.ext fun _ _ => eq ..
  have support : ∀ b s, V b s ≠ 0 → ∑ i, energy (b i) + a ≤ m + c := fun b (h, y) ne => by
    grw [shift y b h ne, (mem_filter.1 h.2).2]
  obtain ⟨b, s, entry⟩ : ∃ b s, V b s ≠ 0 := by
    contrapose! ne
    rw [show V = 0 from Matrix.ext ne, Matrix.mul_zero]
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right (support b s entry))
  refine ⟨e, he.symm, (Matrix.rank_mul_le_right _ V).trans
    (V.rank_le_card_of_support_subset _ fun b ne => ?_)⟩
  obtain ⟨s, ne⟩ := Function.ne_iff.1 ne
  simpa [he] using support b s ne
theorem exists_rank_levelTerm_le (K : ℕ) : ∃ e e', e + e' = 2 * m + N ∧
    (levelTerm M N m K).rank ≤ #(lowEnergyStates M N e) ∧
    (levelTerm M N m K).partialTranspose.rank ≤ #(lowEnergyStates M N e') := by
  obtain zero | ne := eq_or_ne (levelTerm M N m K) 0
  · rw [zero]
    exact ⟨_, 0, rfl, by simp, Matrix.rank_zero.trans_le (Nat.zero_le _)⟩
  obtain ⟨e, first : e + N * M = m + (K + N), rank_le⟩ :=
    exists_rank_le_card_lowEnergyStates ne (fun _ _ _ _ => rfl)
      fun y b h (ne : createWord K y b h ≠ 0) =>
        (energy_mem_Icc_of_createWord_ne_zero ne).2.trans_eq (add_assoc ..)
  have backwards (h x g y) : (levelTerm M N m K).partialTranspose (h, x) (g, y) =
      ((piKronecker fun i => -annihilateLetter M (x i))ᵀ * (createWord (M := M) K y)ᵀ) h g := by
    rw [← Matrix.transpose_mul]
    exact levelTerm_eq_createWord_mul K g x h y
  have ne' : (levelTerm M N m K).partialTranspose ≠ 0 :=
    fun zero => ne (congrArg Matrix.partialTranspose zero)
  obtain ⟨e', last : e' + K = m + N * M, rank_le'⟩ :=
    exists_rank_le_card_lowEnergyStates ne' backwards
      fun y b g (ne : createWord K y g b ≠ 0) => (energy_mem_Icc_of_createWord_ne_zero ne).1
  exact ⟨e, e', by lia, rank_le, rank_le'⟩
theorem eventually_exists_crossingDecomposition {β : ℝ} (hβ : β ∈ Set.Ioc 0 1) :
    ∀ᶠ n in .atTop, ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A)
      (T : Fin ((n + 1) ^ 4) → Matrix (A × (Fin n → Fin 2)) (A × (Fin n → Fin 2)) ℤ),
      log (card A) ≤ n * (24 / β) ∧ ∑ i, T i = 1 ∧
      ∀ i, log (T i).rank + log (T i).partialTranspose.rank ≤ 2 * log (card A) + β * n := by
  filter_upwards [(Filter.eventually_gt_atTop (24 / β / β)).natCast_atTop] with N long
  let M := N * N
  obtain ⟨m, ⟨lower, upper⟩, largest⟩ :=
    exists_log_card_lowEnergyStates_le M N hβ (2 * M + N)
  have low : (m : ℝ) < N * N :=
    calc (m : ℝ) ≤ 24 / β / β * N := by
          grw [(le_div_iff₀' hβ.1).2 (lower.trans upper)]
          exact le_of_eq (by ring)
      _ < N * N := mul_lt_mul_of_pos_right long (long.trans_le' (by positivity [hβ.1]))
  norm_cast at low
  refine ⟨lowEnergyStates M N m, inferInstance, inferInstance,
    (lowEnergyStates_nonempty m).to_subtype, fun K => levelTerm M N m K,
    ?alphabet, ?total, fun K => ?ranks⟩
  case alphabet => simpa only [Fintype.card_coe] using upper
  case total =>
    exact (sum_range _).symm.trans (sum_levelTerm low (by grind))
  obtain ⟨e, e', energies, rank_le, rank_le'⟩ :=
    exists_rank_levelTerm_le (M := M) (N := N) (m := m) K
  rw [Fintype.card_coe]
  linear_combination log_natCast_le_log_natCast rank_le + log_natCast_le_log_natCast rank_le' +
    largest e (by lia) + largest e' (by lia) + β * (mod_cast energies : (e + e' : ℝ) = 2 * m + N)
end Fermion
end

-- Lib.CommAlg.Etale.Coordinates
section
open MvPolynomial
open FunctionField (jacobian jacobian_hom_comp partials)
noncomputable section
theorem RingHom.Etale.comp {A S T : Type*} [CommRing A] [CommRing S] [CommRing T]
    {f : A →+* S} {g : S →+* T} (hf : f.Etale) (hg : g.Etale) : (g.comp f).Etale := by
  rw [RingHom.etale_iff_formallyUnramified_and_smooth] at hf hg ⊢
  exact ⟨hf.1.comp hg.1, hf.2.comp hg.2⟩
open scoped TensorProduct in
open Algebra Algebra.TensorProduct in
theorem RingHom.Etale.isReduced {R S : Type*} [CommRing R] [IsReduced R] [CommRing S]
    {φ : R →+* S} (hφ : φ.Etale) (finite : (minimalPrimes R).Finite) : IsReduced S := by
  algebraize [φ]
  classical
  have := finite.fintype
  have prime (p : minimalPrimes R) : p.1.IsPrime := p.2.isPrime
  let κ (p : minimalPrimes R) := p.1.ResidueField
  have embeds : Function.Injective (algebraMap R (∀ p, κ p)) := by
    have meet : sInf (minimalPrimes R) = ⊥ := by simp
    exact (injective_iff_map_eq_zero _).2 fun a zero ↦
      meet.le (Ideal.mem_sInf.2 fun p hp ↦ by simpa [κ] using congrFun zero ⟨p, hp⟩)
  have fibre (p) : IsReduced (S ⊗[R] κ p) :=
    have := FormallyUnramified.isReduced_of_field (κ p) (κ p ⊗[R] S)
    isReduced_of_injective _ (Algebra.TensorProduct.comm R _ _).injective
  have : IsReduced (S ⊗[R] ∀ p, κ p) := isReduced_of_injective _ (piRight R R S κ).injective
  exact isReduced_of_injective _ (includeLeft_injective (S := R) embeds)
open TensorProduct Algebra Algebra.TensorProduct in
theorem Algebra.TensorProduct.ker_includeRight {S B T : Type*} [CommRing S] [CommRing B]
    [CommRing T] [Algebra S B] [Algebra S T] (surjective : Function.Surjective (ofId S B)) :
    RingHom.ker (includeRight : T →ₐ[S] B ⊗[S] T) =
      (RingHom.ker (algebraMap S B)).map (algebraMap S T) := by
  apply Submodule.restrictScalars_injective S
  rw [← Ideal.smul_top_eq_map, ← ker_mk_one surjective]
  rfl
open TensorProduct Algebra.TensorProduct in
theorem AlgHom.exists_etale_of_surjective {A S B T C : Type*} [CommRing A] [CommRing S] [CommRing B]
    [CommRing T] [CommRing C] [Algebra A S] [Algebra A B] [Algebra A T] [Algebra A C]
    {φ : S →ₐ[A] T} (hφ : φ.toRingHom.Etale) {π : S →ₐ[A] B} (surjective : Function.Surjective π)
    {ψ : T →ₐ[A] C} (onto : Function.Surjective ψ)
    (ker_eq : RingHom.ker ψ = (RingHom.ker π).map φ) :
    ∃ χ : B →ₐ[A] C, χ.toRingHom.Etale ∧ ∀ s, χ (π s) = ψ (φ s) := by
  algebraize [π.toRingHom, φ.toRingHom]
  let ν : T →ₐ[A] B ⊗[S] T := includeRight.restrictScalars A
  have ν_onto : Function.Surjective ν := includeRight_surjective T surjective
  have ker_ν : RingHom.ker ν = RingHom.ker ψ := (ker_includeRight surjective).trans ker_eq.symm
  let e : B ⊗[S] T ≃ₐ[A] C := (Ideal.quotientKerAlgEquivOfSurjective ν_onto).symm.trans
    ((Ideal.quotientEquivAlgOfEq A ker_ν).trans (Ideal.quotientKerAlgEquivOfSurjective onto))
  have value (t) : e (ν t) = ψ t := by simp [e]
  exact ⟨e.toAlgHom.comp (IsScalarTower.toAlgHom A B _),
    (RingHom.etale_algebraMap.2 inferInstance).comp (.of_bijective e.bijective),
    fun s ↦ (congrArg e (includeRight.commutes s).symm).trans (value _)⟩
theorem AlgHom.exists_surjective_away {A P B : Type*} [CommRing A] [CommRing P] [CommRing B]
    [Algebra A P] [Algebra A B] {φ : P →ₐ[A] B} (surjective : Function.Surjective φ) {r : P}
    (unit : IsUnit (φ r)) : ∃ ψ : Localization.Away r →ₐ[A] B, Function.Surjective ψ ∧
      RingHom.ker ψ = (RingHom.ker φ).map (algebraMap P _) :=
  have := IsLocalization.away_of_isUnit_of_bijective B unit Function.bijective_id
  ⟨IsLocalization.Away.mapₐ _ _ φ r, IsLocalization.Away.mapₐ_surjective_of_surjective r surjective,
    IsLocalization.ker_map _ φ.toRingHom (Submonoid.map_powers _ _)⟩
theorem MvPolynomial.ker_killCompl {R ι κ : Type*} [CommRing R] {e : κ → ι}
    (he : Function.Injective e) :
    RingHom.ker (killCompl (R := R) he) = Ideal.span (X '' (Set.range e)ᶜ) := by
  ext p
  calc killCompl he p = 0 ↔ ∀ m ∈ Set.range (Finsupp.mapDomain e), p.coeff m = 0 := by
        simp [MvPolynomial.ext_iff, coeff_killCompl]
    _ ↔ _ := by
      simp only [Finsupp.mem_range_mapDomain_iff e he, mem_ideal_span_X_image, mem_support_iff]
      exact forall_congr' fun m ↦ by simp [not_imp_comm, -Set.mem_range]
section
namespace Algebra
end Algebra
open Algebra
variable (A : Type*) {S T ι : Type*} [CommRing A] [CommRing S] [CommRing T] [Algebra A S]
  [Algebra A T]
def Algebra.IsEtaleCoordinates (u : ι → S) : Prop := (aeval u : MvPolynomial ι A →ₐ[A] S).toRingHom.Etale
variable {A}
theorem Algebra.formallyEtale_aeval_of_basis [FormallySmooth A S] {y : ι → S} (b : Module.Basis ι S Ω[S⁄A])
    (hb : ∀ i, b i = KaehlerDifferential.D A S (y i)) :
    (aeval (R := A) y).toRingHom.FormallyEtale := by
  algebraize [(aeval (R := A) y).toRingHom]
  let dX := (KaehlerDifferential.mvPolynomialBasis A ι).baseChange S
  have maps_basis : KaehlerDifferential.mapBaseChange A (MvPolynomial ι A) S =
      (dX.equiv b (.refl ι)).toLinearMap := by
    refine dX.ext fun i ↦ ?_
    rw [LinearEquiv.coe_coe, dX.equiv_apply]
    simp [dX, hb, RingHom.algebraMap_toAlgebra]
  refine FormallyEtale.of_bijective_mapBaseChange (R := A) ?_
  rw [maps_basis]
  exact LinearEquiv.bijective _
theorem Algebra.isEtaleCoordinates_of_basis [Finite ι] [Smooth A S] {y : ι → S}
    (b : Module.Basis ι S Ω[S⁄A]) (hb : ∀ i, b i = KaehlerDifferential.D A S (y i)) :
    IsEtaleCoordinates A y := by
  algebraize [(aeval (R := A) y).toRingHom]
  exact ⟨formallyEtale_aeval_of_basis b hb, .of_restrict_scalars_finitePresentation A _ _⟩
theorem Algebra.isEtaleCoordinates_X : IsEtaleCoordinates A (X : ι → MvPolynomial ι A) := by
  rw [IsEtaleCoordinates, aeval_X_left]
  exact .of_bijective Function.bijective_id
section
namespace Algebra.IsEtaleCoordinates
end Algebra.IsEtaleCoordinates
open Algebra.IsEtaleCoordinates
variable {u y : ι → S} (hu : IsEtaleCoordinates A u)
include hu
theorem Algebra.IsEtaleCoordinates.map {φ : S →ₐ[A] T} (hφ : φ.toRingHom.Etale) : IsEtaleCoordinates A (φ ∘ u) := by
  rw [IsEtaleCoordinates, Function.comp_def, ← comp_aeval]
  exact RingHom.Etale.comp hu hφ
theorem Algebra.IsEtaleCoordinates.restrictScalars (A₀ : Type*) [CommRing A₀] [Algebra A₀ A] [Algebra A₀ S]
    [IsScalarTower A₀ A S] [Etale A₀ A] : IsEtaleCoordinates A₀ u := by
  let : Algebra (MvPolynomial ι A₀) (MvPolynomial ι A) := algebraMvPolynomial
  have etale : (algebraMap (MvPolynomial ι A₀) (MvPolynomial ι A)).Etale :=
    RingHom.etale_algebraMap.2 (.of_equiv (IsPushout.equiv A₀ (MvPolynomial ι A₀) A _))
  simpa [Function.comp_def] using isEtaleCoordinates_X.map
    (φ := .comp ((aeval u).restrictScalars A₀) (IsScalarTower.toAlgHom ..)) (etale.comp hu)
theorem Algebra.IsEtaleCoordinates.isStandardSmoothOfRelativeDimension [Finite ι] :
    IsStandardSmoothOfRelativeDimension (Nat.card ι) A S := by
  algebraize [(aeval (R := A) u).toRingHom]
  have := (Etale.iff_isStandardSmoothOfRelativeDimension_zero (R := MvPolynomial ι A) (S := S)).1 hu
  have := IsStandardSmoothOfRelativeDimension.mvPolynomial A ι
  simpa using IsStandardSmoothOfRelativeDimension.trans (Nat.card ι) 0 A (MvPolynomial ι A) S
theorem Algebra.IsEtaleCoordinates.smooth [Finite ι] : Smooth A S :=
  have := hu.isStandardSmoothOfRelativeDimension.isStandardSmooth
  inferInstance
theorem Algebra.IsEtaleCoordinates.isTranscendenceBasis [IsDomain A] [IsDomain S] : IsTranscendenceBasis A u := by
  algebraize [(aeval (R := A) u).toRingHom]
  have : Etale (MvPolynomial ι A) S := hu
  have := isAlgebraic_of_formallyUnramified (MvPolynomial ι A) S
  have coord_eq : algebraMap (MvPolynomial ι A) S ∘ X = u := funext (aeval_X u)
  exact coord_eq ▸ (IsTranscendenceBasis.mvPolynomial ι A).algebraMap_comp
private theorem Algebra.IsEtaleCoordinates.exists_basis :
    ∃ b : Module.Basis ι S Ω[S⁄A], ∀ i, b i = KaehlerDifferential.D A S (u i) := by
  algebraize [(aeval (R := A) u).toRingHom]
  have : Etale (MvPolynomial ι A) S := hu
  refine ⟨((KaehlerDifferential.mvPolynomialBasis A ι).baseChange S).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A (MvPolynomial ι A) S), fun i ↦ ?_⟩
  simp [RingHom.algebraMap_toAlgebra]
def Algebra.IsEtaleCoordinates.basis : Module.Basis ι S Ω[S⁄A] := hu.exists_basis.choose
theorem Algebra.IsEtaleCoordinates.basis_apply (i : ι) : hu.basis i = KaehlerDifferential.D A S (u i) :=
  hu.exists_basis.choose_spec i
theorem Algebra.IsEtaleCoordinates.coe_basis : hu.basis = KaehlerDifferential.D A S ∘ u := funext hu.basis_apply
open scoped TensorProduct in
theorem Algebra.IsEtaleCoordinates.baseChange [Finite ι] (A' : Type*) [CommRing A'] [Algebra A A'] :
    IsEtaleCoordinates A' ((TensorProduct.includeRight : S →ₐ[A] A' ⊗[A] S) ∘ u) := by
  have := hu.smooth
  let := TensorProduct.rightAlgebra (R := A) (A := A') (B := S)
  refine isEtaleCoordinates_of_basis ((hu.basis.baseChange _).map
    (KaehlerDifferential.tensorKaehlerEquiv A A' S (A' ⊗[A] S))) fun i ↦ ?_
  simp [basis_apply, RingHom.algebraMap_toAlgebra]
section Zero
variable {π : S →ₐ[A] T} (surjective : Function.Surjective π)
include surjective
theorem Algebra.IsEtaleCoordinates.of_surjective {κ : Type*} {e : κ → ι} (he : Function.Injective e)
    (ker_eq : RingHom.ker π = Ideal.span (u '' (Set.range e)ᶜ)) :
      IsEtaleCoordinates A (π ∘ u ∘ e) := by
  obtain ⟨ψ, etale, ψ_apply⟩ := AlgHom.exists_etale_of_surjective hu
    (Function.LeftInverse.surjective (killCompl_rename_app he)) surjective
    (by simp [ker_eq, ker_killCompl, Ideal.map_span, Set.image_image])
  have ψ_X (j : κ) : ψ (X j) = π (u (e j)) := by simpa [killCompl] using ψ_apply (X (e j))
  rwa [aeval_unique ψ, Function.comp_def, funext ψ_X] at etale
theorem Algebra.IsEtaleCoordinates.etale_of_surjective (ker_eq : RingHom.ker π = Ideal.span (Set.range u)) : Etale A T := by
  have none := hu.of_surjective surjective (Function.injective_of_subsingleton Empty.elim)
    (by simpa [Set.range_eq_empty])
  simpa [Etale.iff_isStandardSmoothOfRelativeDimension_zero]
    using none.isStandardSmoothOfRelativeDimension
end Zero
variable {M : Type*} [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower A S M]
theorem Algebra.IsEtaleCoordinates.derivation_ext {D D' : Derivation A S M} (h : ∀ i, D (u i) = D' (u i)) : D = D' :=
  (KaehlerDifferential.linearMapEquivDerivation A S).symm.injective <|
    hu.basis.ext fun i ↦ by simpa [basis_apply] using h i
theorem Algebra.IsEtaleCoordinates.exists_derivation (c : ι → M) : ∃ D : Derivation A S M, ∀ i, D (u i) = c i :=
  ⟨(hu.basis.constr S c).compDer (KaehlerDifferential.D A S), fun i ↦ by simp [← hu.basis_apply]⟩
theorem Algebra.IsEtaleCoordinates.partials_apply [DecidableEq ι] (i j : ι) :
    partials A u i (u j) = if i = j then 1 else 0 := by
  unfold partials
  convert Classical.epsilon_spec (hu.exists_derivation fun j ↦ if i = j then (1 : S) else 0) j
theorem Algebra.IsEtaleCoordinates.partials_eq [DecidableEq ι] {D : ι → Derivation A S S}
    (dual : ∀ i j, D i (u j) = if i = j then 1 else 0) : partials A u = D :=
  funext fun i ↦ hu.derivation_ext fun j ↦ (hu.partials_apply i j).trans (dual i j).symm
theorem Algebra.IsEtaleCoordinates.partials_eq_repr (i : ι) (s : S) :
    partials A u i s = hu.basis.repr (KaehlerDifferential.D A S s) i := by
  classical
  have dual : partials A u = fun i ↦ (hu.basis.coord i).compDer (KaehlerDifferential.D A S) :=
    hu.partials_eq (by simp [← hu.basis_apply, Finsupp.single_apply, eq_comm])
  exact congr($dual i s)
omit hu in
theorem FunctionField.partials_X : partials A (X : ι → MvPolynomial ι A) = pderiv := by
  classical
  exact isEtaleCoordinates_X.partials_eq (by simp [Pi.single_apply, eq_comm])
variable [Fintype ι]
variable {N A' : Type*} [AddCommGroup N] [Module A N] [Module T N] [IsScalarTower A T N]
  [CommRing A'] [Algebra A A'] [Algebra A' T] [IsScalarTower A A' T] (φ : S →ₐ[A] T)
omit hu in
open KaehlerDifferential in
theorem Derivation.smul_eq_sum_of_differentials (δ : Derivation A T N) {c s : S} {a : ι → S}
    (relation : c • D A S s = ∑ i, a i • D A S (y i)) :
    φ c • δ (φ s) = ∑ i, φ (a i) • δ (φ (y i)) := by
  algebraize [φ.toRingHom]
  simpa [← algebraMap_smul T] using!
    congr(δ.liftKaehlerDifferential (KaehlerDifferential.map A A S T $relation))
theorem Algebra.IsEtaleCoordinates.apply_algHom (D : Derivation A T N) (s : S) :
    D (φ s) = ∑ i, φ (partials A u i s) • D (φ (u i)) := by
  rw [← D.smul_eq_sum_of_differentials φ (c := 1) (s := s), map_one, one_smul]
  simp [hu.partials_eq_repr, ← hu.basis_apply]
variable {φ} in
theorem Algebra.IsEtaleCoordinates.partials_algHom (hφ : IsEtaleCoordinates A' (φ ∘ u)) (i : ι) (s : S) :
    partials A' (φ ∘ u) i (φ s) = φ (partials A u i s) := by
  classical
  have on_coord (j) : partials A' (φ ∘ u) i (φ (u j)) = _ := hφ.partials_apply i j
  simpa [on_coord] using hu.apply_algHom φ ((partials A' (φ ∘ u) i).restrictScalars A) s
variable [DecidableEq ι]
theorem Algebra.IsEtaleCoordinates.jacobian_eq_det (y : ι → S) :
    jacobian (partials A u) y = hu.basis.det (KaehlerDifferential.D A S ∘ y) := by
  simp only [jacobian, Derivation.jacobian, hu.partials_eq_repr]
  exact (Matrix.det_transpose _).symm.trans (hu.basis.det_apply _).symm
theorem Algebra.IsEtaleCoordinates.jacobian_smul (D : Derivation A T N) (y : ι → S) (s : S) :
    φ (jacobian (partials A u) y) • D (φ s) =
      ∑ i, φ (jacobian (partials A u) (Function.update y i s)) • D (φ (y i)) := by
  apply D.smul_eq_sum_of_differentials
  simpa only [hu.jacobian_eq_det, Function.comp_update] using! hu.basis.det_smul_eq_sum _ _
variable {φ}
theorem Algebra.IsEtaleCoordinates.formallyUnramified_of_isUnit_jacobian (hφ : φ.toRingHom.FormallyUnramified)
    (hy : ∀ i, φ (y i) = 0) (unit : IsUnit (φ (jacobian (partials A u) y))) :
    FormallyUnramified A T := by
  algebraize [φ.toRingHom]
  refine .of_derivation_eq_zero
    (Derivation.congr_fun (FormallyUnramified.derivation_eq_zero S fun s ↦ ?_))
  simpa [hy, unit.smul_eq_zero] using! hu.jacobian_smul φ (KaehlerDifferential.D A T) y s
variable (A u) in
def Algebra.hessian (g : S) : S := jacobian (partials A u) (partials A u · g)
theorem Algebra.IsEtaleCoordinates.hessian_algHom (hφ : IsEtaleCoordinates A' (φ ∘ u)) (g : S) :
    hessian A' (φ ∘ u) (φ g) = φ (hessian A u g) :=
  have map := hu.partials_algHom hφ
  (congrArg _ (funext (map · g))).trans (jacobian_hom_comp map _)
theorem Algebra.IsEtaleCoordinates.of_isUnit_jacobian (hy : IsUnit (jacobian (partials A u) y)) :
    IsEtaleCoordinates A y := by
  have := hu.smooth
  obtain ⟨b, hb⟩ := hu.basis.exists_coe_eq (by rwa [← hu.jacobian_eq_det])
  exact isEtaleCoordinates_of_basis b (congrFun hb)
theorem Algebra.IsEtaleCoordinates.localizationAway_jacobian (y : ι → S) : IsEtaleCoordinates A fun i ↦
    algebraMap S (Localization.Away (jacobian (partials A u) y)) (y i) := by
  let φ := IsScalarTower.toAlgHom A S (Localization.Away (jacobian (partials A u) y))
  have hφ : IsEtaleCoordinates A (φ ∘ u) := hu.map (RingHom.etale_algebraMap.2 inferInstance)
  refine hφ.of_isUnit_jacobian (y := φ ∘ y) ?_
  rw [jacobian_hom_comp (hu.partials_algHom hφ)]
  exact IsLocalization.Away.algebraMap_isUnit _
end
end
theorem Algebra.IsSmoothAt.exists_isEtaleCoordinates (A : Type*) {S : Type*}
    [CommRing A] [CommRing S]
    [Algebra A S] [FinitePresentation A S] (p : Ideal S) [p.IsPrime] [IsSmoothAt A p] :
    ∃ r ∉ p, ∃ (n : ℕ) (u : Fin n → Localization.Away r), IsEtaleCoordinates A u := by
  obtain ⟨r, hr, n, _, _, _⟩ := exists_isStandardEtale_mvPolynomial (R := A) (p := p)
  exact ⟨r, hr, n, _, isEtaleCoordinates_X.map (φ := IsScalarTower.toAlgHom ..)
    (RingHom.etale_algebraMap.2 inferInstance)⟩
end
end

-- New.ModP.DigitProfile.Window
section
open MeasureTheory Set NNReal
open scoped Finset
noncomputable section
namespace ModP.DigitProfile
section Defs
variable (a : DigitProfile)
def window (j : ℕ) (lo hi : ℝ) : DigitProfile :=
  onLowDigits j (.indicator 1 (Ioc lo hi))
def IsSupportedIn (θ : DigitProfile) : Prop := ∀ ⦃i μ⦄, a i μ ≠ 0 → θ i μ = 1
inductive IsCompactlySupported {κ : Type*} (a : κ → DigitProfile) : Prop
  | mk {n lo hi} (pos : 0 < lo) (inside : ∀ k, (a k).IsSupportedIn (window n lo hi))
def ofCount (f : ℝ → ℕ) (hf : Measurable f) : DigitProfile :=
  ⟨fun i => .indicator 1 {μ | i < f μ},
    fun _ _ h μ => indicator_le_indicator_of_subset (fun _ hμ => h.trans_lt hμ)
      (fun _ => zero_le) μ⟩
end Defs
variable {a b θ θ' : DigitProfile} {m n j : ℕ} {lo hi lo' hi' : ℝ}
theorem window_apply (j i : ℕ) (lo hi μ : ℝ) :
    window j lo hi i μ = if i < j ∧ μ ∈ Ioc lo hi then 1 else 0 := by
  by_cases hij : i < j <;> simp [window, hij, Set.indicator_apply]
theorem isSupportedIn_window_iff :
    a.IsSupportedIn (window n lo hi) ↔ ∀ ⦃i μ⦄, a i μ ≠ 0 → i < n ∧ μ ∈ Ioc lo hi := by
  simp [IsSupportedIn, window_apply, -mem_Ioc]
alias ⟨IsSupportedIn.mem_box, _⟩ := isSupportedIn_window_iff
theorem IsSupportedIn.trans (h : a.IsSupportedIn θ) (h' : θ.IsSupportedIn θ') :
    a.IsSupportedIn θ' :=
  fun _ _ ne => h' ((h ne).trans_ne one_ne_zero)
theorem IsSupportedIn.le_smul {s : ℝ≥0} (h : a.IsSupportedIn θ) (le : a ≤ s • 1) : a ≤ s • θ :=
  le_of_forall_ne_zero fun j μ ne => by simpa [h ne] using le j μ
theorem IsSupportedIn.le_one (h : θ.IsSupportedIn θ) : θ ≤ 1 :=
  le_of_forall_ne_zero fun _ _ ne => (h ne).le
theorem IsSupportedIn.exists_interlaced (h : a.IsSupportedIn (window (n + 1) lo hi)) :
    ∃ c, Interlaced a c ∧ c.IsSupportedIn (window n lo hi) := by
  let c : DigitProfile := ⟨fun i => a (i + 1), fun _ _ le => a.antitone (Nat.succ_le_succ le)⟩
  refine ⟨c, ⟨fun i => a.antitone i.le_succ, fun _ _ => le_rfl⟩, ?_⟩
  exact isSupportedIn_window_iff.2 fun _ _ ne => (h.mem_box ne).imp_left Nat.lt_of_succ_lt_succ
theorem IsSupportedIn.apply_eq_zero_of_le (h : a.IsSupportedIn (window n lo hi)) {i : ℕ}
    (le : n ≤ i) (μ : ℝ) : a i μ = 0 :=
  by_contra fun ne => (h.mem_box ne).1.not_ge le
theorem IsSupportedIn.mono (h : a.IsSupportedIn (window m lo hi)) (hn : m ≤ n) (hlo : lo' ≤ lo)
    (hhi : hi ≤ hi') :
    a.IsSupportedIn (window n lo' hi') :=
  isSupportedIn_window_iff.2 fun _ _ ne =>
    (h.mem_box ne).imp (·.trans_le hn) (Ioc_subset_Ioc hlo hhi ·)
theorem IsSupportedIn.of_le (h : b.IsSupportedIn θ) (le : a ≤ b) : a.IsSupportedIn θ :=
  fun i μ ne => h (ne_bot_of_le_ne_bot ne (le i μ))
theorem IsSupportedIn.add (ha : a.IsSupportedIn θ) (hb : b.IsSupportedIn θ) :
    (a + b).IsSupportedIn θ :=
  fun _ _ ne => (not_and_or.1 (add_eq_zero.not.1 ne)).elim (ha ·) (hb ·)
theorem IsSupportedIn.smul (ha : a.IsSupportedIn θ) (t : ℝ≥0) : (t • a).IsSupportedIn θ :=
  fun _ _ ne => ha (right_ne_zero_of_mul ne)
namespace IsCompactlySupported
variable {κ κ' : Type*} {a b : κ → DigitProfile}
theorem of_forall [Finite κ] (h : ∀ k, ∃ n, ∃ lo > 0, ∃ hi, (a k).IsSupportedIn (window n lo hi)) :
    IsCompactlySupported a := by
  choose n lo pos hi inside using h
  obtain ⟨N, n_le⟩ := Finite.exists_le n
  obtain ⟨H, hi_le⟩ := Finite.exists_le hi
  obtain ⟨L, L_pos, lt_lo⟩ := Pi.exists_forall_pos_add_lt pos
  exact ⟨L_pos, fun k => (inside k).mono (n_le k) (by simpa using (lt_lo k).le) (hi_le k)⟩
variable (ha : IsCompactlySupported a)
include ha
theorem of_le (le : b ≤ a) : IsCompactlySupported b :=
  let ⟨pos, inside⟩ := ha
  ⟨pos, fun k => (inside k).of_le (le k)⟩
theorem smul (t : ℝ≥0) : IsCompactlySupported (t • a) :=
  let ⟨pos, inside⟩ := ha
  ⟨pos, fun k => (inside k).smul t⟩
theorem comp (e : κ' → κ) : IsCompactlySupported (a ∘ e) :=
  let ⟨pos, inside⟩ := ha
  ⟨pos, fun k => inside (e k)⟩
theorem sumElim [Finite κ] [Finite κ'] {c : κ' → DigitProfile} (hc : IsCompactlySupported c) :
    IsCompactlySupported (Sum.elim a c) :=
  let ⟨pos, left⟩ := ha
  let ⟨pos', right⟩ := hc
  of_forall (Sum.rec (⟨_, _, pos, _, left ·⟩) (⟨_, _, pos', _, right ·⟩))
end IsCompactlySupported
theorem window_mono (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    window n lo hi ≤ window n lo' hi' := le_def.2 fun j μ => by
  simp only [window_apply]
  grind [zero_le]
theorem window_add_window {t hi' : ℝ} (below : t ≤ lo) (le : lo ≤ hi) (above : hi ≤ hi') :
    window n t hi' + window n lo hi = window n t hi + window n lo hi' := by
  apply ModP.DigitProfile.ext
  intro i
  apply MeasureTheory.Profile.ext
  intro μ
  simp [window_apply]
  grind
theorem window_eq_add_inf {t hi' : ℝ} (below : t ≤ lo) (above : hi ≤ hi') :
    window n t hi' = (window n t hi' + window n lo hi) ⊓ (1 : ℝ≥0) • 1 := by
  apply ModP.DigitProfile.ext
  intro i
  apply MeasureTheory.Profile.ext
  intro μ
  by_cases small : i < n ∧ μ ∈ Ioc lo hi
  · simp [window_apply, small, Ioc_subset_Ioc below above small.2, -mem_Ioc]
  · simp [window_apply, small, ite_le_one, -mem_Ioc]
theorem isSupportedIn_window (j : ℕ) (lo hi : ℝ) :
    (window j lo hi).IsSupportedIn (window j lo hi) := by
  grind [IsSupportedIn, window_apply]
theorem window_le_one (j : ℕ) (lo hi : ℝ) : window j lo hi ≤ 1 :=
  (isSupportedIn_window j lo hi).le_one
theorem isSupportedIn_smul_window (le : j ≤ n) (γ : Profile) :
    (γ • window j lo hi).IsSupportedIn (window n lo hi) :=
  fun _ _ ne => (isSupportedIn_window j lo hi).mono le le_rfl le_rfl (right_ne_zero_of_mul ne)
theorem ofCount_apply {f : ℝ → ℕ} (hf : Measurable f) (i : ℕ) (μ : ℝ) :
    ofCount f hf i μ = if i < f μ then 1 else 0 :=
  Set.indicator_apply {μ | i < f μ} 1 μ
theorem ofCount_ne_zero {f : ℝ → ℕ} {hf i μ} : ofCount f hf i μ ≠ 0 ↔ i < f μ := by
  simp [ofCount_apply]
theorem isSupportedIn_ofCount_self {f : ℝ → ℕ} {hf} :
    (ofCount f hf).IsSupportedIn (ofCount f hf) := by
  grind [IsSupportedIn, ofCount_apply]
theorem interlaced_ofCount {f g : ℝ → ℕ} {hf hg} (near : ∀ μ, g μ ∈ Icc (f μ) (f μ + 1)) :
    Interlaced (ofCount g hg) (ofCount f hf) := by
  refine ⟨le_def.2 fun i μ => ?_, fun i μ => ?_⟩ <;>
    grind [ofCount_apply, near μ, zero_le]
theorem isSupportedIn_ofCount {f : ℝ → ℕ} (hf : Measurable f) (le : ∀ μ, f μ ≤ n)
    (subset : f.support ⊆ Ioc lo hi) : (ofCount f hf).IsSupportedIn (window n lo hi) :=
  isSupportedIn_window_iff.2 fun _ μ ne =>
    have lt := ofCount_ne_zero.1 ne
    ⟨lt.trans_le (le μ), subset lt.ne_zero⟩
theorem IsSupportedIn.count_le {f : ℝ → ℕ} {hf}
    (h : (ofCount f hf).IsSupportedIn (window n lo hi)) (μ) :
    f μ ≤ n :=
  le_of_not_gt fun lt => (h.mem_box (ofCount_ne_zero.2 lt)).1.false
theorem IsSupportedIn.support_subset {f : ℝ → ℕ} {hf}
    (h : (ofCount f hf).IsSupportedIn (window n lo hi)) :
    f.support ⊆ Ioc lo hi :=
  fun _ ne => (h.mem_box (ofCount_ne_zero.2 (Nat.pos_of_ne_zero ne))).2
theorem window_eq_ofCount : window j lo hi = ofCount (j • (Ioc lo hi).indicator 1)
    ((measurable_one.indicator measurableSet_Ioc).const_smul j) := by
  apply ModP.DigitProfile.ext
  intro i
  apply MeasureTheory.Profile.ext
  intro μ
  by_cases mem : μ ∈ Ioc lo hi <;> simp [window_apply, ofCount_apply, mem, -mem_Ioc]
end ModP.DigitProfile
namespace FiltrationCone
open ModP DigitProfile
variable {κ : Type} {a b : κ → DigitProfile} {n : ℕ}
theorem isSupportedIn_zero {θ} (k) : ((0 : κ → DigitProfile) k).IsSupportedIn θ :=
  fun _ _ ne => absurd rfl ne
theorem isSupportedIn_sum {ι θ} {I : Finset ι} {p : ι → κ → DigitProfile}
    (inside : ∀ i ∈ I, ∀ k, (p i k).IsSupportedIn θ) (k) : ((∑ i ∈ I, p i) k).IsSupportedIn θ :=
  Finset.sum_apply k I p ▸
    Finset.sum_induction _ (IsSupportedIn · θ) (fun _ _ => .add) nofun (inside · · k)
theorem exists_le_smul_of_isSupportedIn [Fintype κ] {θ} (inside : ∀ k, (a k).IsSupportedIn θ) :
    ∃ s : ℝ≥0, a ≤ s • fun _ => θ :=
  (exists_le_smul_one a).imp fun _ le k => (inside k).le_smul (le k)
theorem exists_smul_le [Fintype κ] (compact : IsCompactlySupported a) :
    ∃ r > (0 : ℝ≥0), ∀ k j, ∀ μ > (0 : ℝ), ((r • a) k j μ : ℝ) ≤ μ := by
  obtain @⟨n, l, l', pos, inside⟩ := compact
  obtain ⟨M, le⟩ := exists_le_smul_one a
  obtain ⟨r, r_pos, lt⟩ := exists_pos_mul_lt pos M
  lift r to ℝ≥0 using r_pos.le
  refine ⟨r, r_pos, fun k j μ pos => ?_⟩
  obtain zero | ne := eq_or_ne (a k j μ) 0
  · simp [zero, pos.le]
  calc (r * a k j μ : ℝ) ≤ r * M := by grw [show (a k j μ : ℝ) ≤ M by simpa using le k j μ]
    _ ≤ l := by grw [mul_comm, lt]
    _ ≤ μ := ((inside k).mem_box ne).2.1.le
inductive IsPeriodSum (p : ℕ) : ℕ → DigitProfile → Prop
  | mk {ι : Type} (s : Finset ι) {t : ι → ℝ} (prime : p.Prime) (pos : ∀ i, 0 < t i) :
      IsPeriodSum p #s (ofCount (∑ i ∈ s, (Ioc (t i) (p * t i)).indicator 1) (by measurability))
variable {p r : ℕ} {θ : DigitProfile}
theorem isPeriodSum_window (hp : p.Prime) {lo : ℝ} (pos : 0 < lo) (n w) :
    IsPeriodSum p (n * w) (window n lo (p ^ w * lo)) := by
  let t (j : ℕ) := p ^ j * lo
  let period (j) := Ioc (t j) (p * t j)
  have mono : Monotone t := (pow_right_mono₀ (mod_cast hp.one_le)).mul_const pos.le
  have union : ⋃ j ∈ Finset.range w, period j = Ioc lo (t w) := by
    simpa [period, t, pow_succ', mul_assoc] using mono.biUnion_Ico_Ioc_map_succ 0 w
  have disjoint : Pairwise (Function.onFun Disjoint period) := by
    simpa [period, t, pow_succ', mul_assoc] using mono.pairwise_disjoint_on_Ioc_succ
  have tiles : ∑ j ∈ .range w, (period j).indicator (1 : ℝ → ℕ) = (Ioc lo (t w)).indicator 1 := by
    rw [← union, Finset.indicator_biUnion _ _ (disjoint.set_pairwise _), Finset.sum_fn]
  simpa [window_eq_ofCount, tiles, Finset.sum_product, period] using
    IsPeriodSum.mk (.range n ×ˢ .range w) (t := (t ·.2)) hp fun _ => by positivity [hp.pos]
theorem isPeriodSum_period (hp : p.Prime) {t : ℝ} (pos : 0 < t) (n) :
    IsPeriodSum p n (window n t (p * t)) := by
  simpa using isPeriodSum_window hp pos n 1
namespace IsPeriodSum
variable (h : IsPeriodSum p r θ)
include h
theorem prime : p.Prime := h.rec fun _ _ prime _ => prime
theorem eq_one : θ.IsSupportedIn θ := by
  cases h
  exact isSupportedIn_ofCount_self
theorem le_one : θ ≤ 1 := h.eq_one.le_one
theorem exists_isSupportedIn : ∃ lo > 0, ∃ hi, θ.IsSupportedIn (window r lo hi) := by
  obtain @⟨_, s, t, -, pos⟩ := h
  let lo := s.fold min 1 t
  let hi := s.fold max 0 (p * t ·)
  have bounds : ∀ i ∈ s, lo ≤ t i ∧ p * t i ≤ hi := by
    grind [Finset.fold_min_le, Finset.le_fold_max]
  refine ⟨lo, by simp [lo, Finset.lt_fold_min, pos], hi, isSupportedIn_ofCount _ ?_ fun μ ne => ?_⟩
  ·
    simp [indicator_apply, Finset.card_filter_le]
  ·
    obtain ⟨i, mem, inside⟩ : ∃ i ∈ s, μ ∈ Ioc (t i) (p * t i) := by simpa using ne
    grind
theorem isCompactlySupported_of_isSupportedIn (ha : ∀ k, (a k).IsSupportedIn θ) :
    IsCompactlySupported a :=
  let ⟨_, pos, _, inside⟩ := h.exists_isSupportedIn
  ⟨pos, fun k => (ha k).trans inside⟩
theorem isSupportedIn_of_le {s : ℝ≥0} (le : a ≤ s • fun _ => θ) (k) : (a k).IsSupportedIn θ :=
  (h.eq_one.smul s).of_le (le k)
end IsPeriodSum
theorem isCompactlySupported_of_isPeriodSum [Finite κ] {e : κ → ℕ}
    (h : ∀ k, IsPeriodSum p (e k) (a k)) : IsCompactlySupported a :=
  .of_forall fun k => ⟨_, (h k).exists_isSupportedIn⟩
end FiltrationCone
end
end

-- Lib.Derivation.Generators
section
section
namespace KaehlerDifferential
end KaehlerDifferential
open KaehlerDifferential
open Algebra Set
variable {R S F ι : Type*} [CommRing R] [CommRing S] [Algebra R S] {u : ι → S}
  [Field F] [Algebra R F] [Algebra S F] [IsScalarTower R S F]
theorem KaehlerDifferential.span_range_D_eq_top_of_forall_isMaximal [EssFiniteType R S]
    (eq_zero : ∀ (𝔪 : Ideal S) [𝔪.IsMaximal] (δ : Derivation R S (S ⧸ 𝔪)),
      (∀ i, δ (u i) = 0) → δ = 0) :
    Submodule.span S (range fun i ↦ D R S (u i)) = ⊤ := by
  refine (eq_top_or_exists_le_coatom _).resolve_right fun ⟨N, maximal, le⟩ ↦ ?_
  obtain ⟨𝔪, _, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 maximal)
  let δ := (e.toLinearMap ∘ₗ N.mkQ).compDer (D R S)
  have kills_iff (a) : δ a = 0 ↔ D R S a ∈ N := by simp [δ]
  have zero : δ = 0 := eq_zero 𝔪 δ fun i ↦ (kills_iff _).2 (le (Submodule.subset_span ⟨i, rfl⟩))
  exact maximal.ne_top (eq_top_of_forall_D_mem fun a ↦ (kills_iff a).1 congr($zero a))
theorem KaehlerDifferential.span_range_D_eq_top_of_separates_tangents [EssFiniteType R S] [IsLocalHom (algebraMap S F)]
    (eq_zero : ∀ δ : Derivation R S F, (∀ i, δ (u i) = 0) → δ = 0) :
    Submodule.span S (range fun i ↦ D R S (u i)) = ⊤ := by
  refine span_range_D_eq_top_of_forall_isMaximal fun 𝔪 _ δ kills ↦ ?_
  let := Ideal.Quotient.field 𝔪
  let j : S ⧸ 𝔪 →ₐ[S] F := Ideal.Quotient.liftₐ 𝔪 (ofId S F) fun s mem ↦
    by_contra fun ne ↦ 𝔪.notMem_of_isUnit (.of_map (algebraMap S F) s (Ne.isUnit ne)) mem
  have zero : j.toLinearMap.compDer δ = 0 := eq_zero _ fun i ↦ by simp [kills]
  exact Derivation.ext fun a ↦ by simpa using congr($zero a)
open MvPolynomial in
theorem Derivation.map_map_aeval {k L M : Type*} [CommRing k] [CommRing L] [Algebra k L]
    [AddCommGroup M] [Module L M] [Module k M]
    [FormallyUnramified ℤ R] [Fintype ι] (δ : Derivation k L M) (φ : S →+* L) (u : ι → S)
    (P : MvPolynomial ι R) : δ (φ (aeval u P)) = ∑ i, φ (aeval u (pderiv i P)) • δ (φ (u i)) := by
  have constants : ∀ c, δ (φ (algebraMap R S c)) = 0 :=
    δ.apply_ringHom_eq_zero (φ.comp (algebraMap R S))
  apply eq_sum_pderiv_smul (φ.comp (aeval u).toRingHom) (δ := fun P ↦ δ (φ (aeval u P))) <;>
    simp [constants, -map_aeval]
variable (span : Submodule.span S (range fun i ↦ D R S (u i)) = ⊤)
include span
theorem KaehlerDifferential.exists_chain_rule [Fintype ι] (x : S) :
    ∃ b : ι → S, ∀ {k B : Type} [CommRing k] [CommRing B] [Algebra k B] (π : S →+* B)
      (δ : Derivation k B B), (∀ c, δ (π (algebraMap R S c)) = 0) →
        δ (π x) = ∑ i, π (b i) * δ (π (u i)) := by
  obtain ⟨b, relation⟩ : ∃ b : ι → S, ∑ i, b i • D R S (u i) = D R S x :=
    (Submodule.mem_span_range_iff_exists_fun S).1 (span.ge trivial)
  refine ⟨b, ?_⟩
  intro k B _ _ _ π δ const
  algebraize [π, π.comp (algebraMap R S)]
  let δ' : Derivation R S B := ((δ.restrictScalars ℤ).compAlgebraMap S).extendScalars R const
  simpa using! congr(δ'.liftKaehlerDifferential $relation).symm
theorem KaehlerDifferential.formallyUnramified_of_span_eq_top (P : Type*) [CommRing P] [Algebra R P] [Algebra P S]
    [IsScalarTower R P S]
    (mem : ∀ i, u i ∈ range (algebraMap P S)) : FormallyUnramified P S :=
  have kills : (D P S).restrictScalars R = 0 := Derivation.eq_zero_of_span_eq_top span
    fun i ↦ (mem i).elim fun a eq ↦ eq ▸ (D P S).map_algebraMap a
  .of_derivation_eq_zero (congr($kills ·))
variable [IsDomain S] [EssFiniteType R S]
theorem KaehlerDifferential.isAlgebraic_of_span_eq_top : Algebra.IsAlgebraic (adjoin R (range u)) S :=
  let P := adjoin R (range u)
  have : EssFiniteType P S := .of_comp R P S
  have : FormallyUnramified P S :=
    formallyUnramified_of_span_eq_top span P fun i ↦ ⟨⟨u i, subset_adjoin ⟨i, rfl⟩⟩, rfl⟩
  isAlgebraic_of_formallyUnramified P S
theorem KaehlerDifferential.formallyEtale_and_isIntegrallyClosed [IsDomain R] [IsIntegrallyClosed R] [Finite ι]
    (independent : AlgebraicIndependent R u) :
    (MvPolynomial.aeval u : MvPolynomial ι R →ₐ[R] S).toRingHom.FormallyEtale ∧
      IsIntegrallyClosed S := by
  let P := MvPolynomial ι R
  algebraize [(MvPolynomial.aeval (R := R) u).toRingHom]
  have : FaithfulSMul P S := (faithfulSMul_iff_algebraMap_injective _ _).2 independent
  have : EssFiniteType P S := .of_comp R _ _
  have : FormallyUnramified P S :=
    formallyUnramified_of_span_eq_top span P fun i ↦ ⟨.X i, MvPolynomial.aeval_X u i⟩
  exact FormallyUnramified.formallyEtale_and_isIntegrallyClosed P S
end
end

-- Lib.Lie.Representation.Sl2Spectrum
section
namespace Module.End
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {E F H : End K V}
  {m d : ℕ} {v : V}
open Polynomial in
theorem le_iSup_eigenspace_of_filtration [CharZero K] {A : ℤ → Submodule K V}
    (acts : ∀ j, A j ≤ (A (j + 1)).comap (H - (j : K) • 1))
    (bot : ∀ j > (d : ℤ), A j ≤ ⊥) (i : ℤ) : A i ≤ ⨆ j ∈ Set.Icc i d, H.eigenspace j := by
  have ker (i : ℤ) : ⨆ j ∈ Set.Icc i d, H.eigenspace j =
      (aeval H (∏ j ∈ Finset.Icc i d, (X - C (j : K)))).ker := by
    simp only [H.ker_aeval_prod_X_sub_C Int.cast_injective, Set.mem_Icc, Finset.mem_Icc]
  induction i using Int.inductionOn' (b := d + 1) with
  | zero | succ => exact (bot _ (by omega)).trans bot_le
  | pred i small ih =>
    rw [← sub_add_cancel i 1, ker] at ih
    intro x hx
    rw [ker, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega), Finset.prod_insert (by simp),
      mul_comm, map_mul]
    simpa [-map_intCast, -Int.cast_sub] using ih (acts _ hx)
variable (hEF : ⁅E, F⁆ = H) (hHE : ⁅H, E⁆ = (2 : K) • E)
include hHE
theorem mul_pow_of_lie_eq (m : ℕ) : H * E ^ m = E ^ m * (H + (2 * m : K) • 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mul_assoc, eq_add_of_sub_eq hHE, add_mul, mul_assoc, ih]
    simp [mul_add, mul_assoc]
    module
include hEF
theorem pow_succ_mul_of_lie_eq (m : ℕ) :
    E ^ (m + 1) * F = F * E ^ (m + 1) + (m + 1 : K) • E ^ m * (H + (m : K) • 1) := by
  induction m with
  | zero => simp [← hEF, Ring.lie_def]
  | succ m ih =>
    rw [pow_succ E (m + 1), mul_assoc, eq_add_of_sub_eq hEF, mul_add, ← mul_assoc, ih]
    simp [mul_add, add_mul, mul_assoc, eq_add_of_sub_eq hHE, pow_succ]
    module
variable [CharZero K]
theorem exists_apply_add_smul_eq_ker_add_range (zero : (E ^ (m + 1)) v = 0) :
    ∃ w u, (E ^ m) w = 0 ∧ (E ^ (m + 2)) u = 0 ∧ H v + (m : K) • v = w + E u := by
  let x := H v + (m : K) • v
  let u := (m + 1 : K)⁻¹ • F v
  have killed : (E ^ (m + 1)) x = 0 := by
    simpa [x, zero] using (have eqStep1 := mul_pow_of_lie_eq hHE (m + 1); congr(($eqStep1) v)).symm
  have agree : (E ^ (m + 1)) u = (E ^ m) x := by
    rw [map_smul, inv_smul_eq_iff₀ (Nat.cast_add_one_ne_zero m)]
    simpa [x, zero] using (have eqStep1 := pow_succ_mul_of_lie_eq hEF hHE m; congr(($eqStep1) v))
  refine ⟨x - E u, u, by simp [← agree, pow_succ], ?_, (sub_add_cancel _ _).symm⟩
  rw [pow_succ', mul_apply_eq_comp, agree, ← mul_apply_eq_comp, ← pow_succ', killed]
open Submodule in
theorem mem_iSup_eigenspace_of_pow_apply_eq_zero (nilpotent : E ^ (d + 1) = 0)
    (zero : (E ^ m) v = 0) : v ∈ ⨆ j ∈ Set.Icc (1 - m : ℤ) d, H.eigenspace j := by
  let A (i : ℤ) := span K
    {x | ∃ (a m : ℕ) (v : V), (E ^ m) v = 0 ∧ i = 1 - m + 2 * a ∧ (E ^ a) v = x}
  refine le_iSup_eigenspace_of_filtration (A := A) (fun i ↦ span_le.2 ?acts)
    (fun i lt ↦ span_le.2 ?bot) _ (subset_span ⟨0, m, v, zero, by simp, rfl⟩)
  case acts =>
    rintro _ ⟨a, _ | m, v, zero, weight, rfl⟩
    · simp_all
    obtain ⟨w, u, hw, hu, eq⟩ := exists_apply_add_smul_eq_ker_add_range hEF hHE zero
    have split : H ((E ^ a) v) - (i : K) • (E ^ a) v = (E ^ a) w + (E ^ (a + 1)) u := by
      rw [pow_succ, mul_apply_eq_comp, ← map_add, ← eq, ← mul_apply_eq_comp, mul_pow_of_lie_eq hHE]
      simp [weight]
      module
    change H _ - (i : K) • _ ∈ A (i + 1)
    exact split ▸ add_mem (subset_span ⟨a, m, w, hw, by omega, rfl⟩)
      (subset_span ⟨a + 1, m + 2, u, hu, by omega, rfl⟩)
  case bot =>
    rintro _ ⟨a, m, v, zero, weight, rfl⟩
    obtain large | small := le_or_gt m a
    · exact pow_map_zero_of_le large zero
    · simp [pow_eq_zero_of_le (by omega : d + 1 ≤ a) nilpotent]
end Module.End
end

-- Lib.LinearAlgebra.PositiveForm.Comparable
section
open scoped Kronecker
namespace Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {H H' H'' : Matrix ι ι ℝ} {Q Q' : Matrix κ κ ℝ}
  {c c' : ℝ}
structure IsComparable (c : ℝ) (H H' : Matrix ι ι ℝ) : Prop where
  left : H.PosDef
  right : H'.PosDef
  one_le : 1 ≤ c
  le : ∀ v, v ⬝ᵥ H *ᵥ v ≤ c * (v ⬝ᵥ H' *ᵥ v) ∧ v ⬝ᵥ H' *ᵥ v ≤ c * (v ⬝ᵥ H *ᵥ v)
namespace IsComparable
variable (h : IsComparable c H H')
include h
theorem nonneg : 0 ≤ c := zero_le_one.trans h.one_le
theorem symm : IsComparable c H' H := ⟨h.right, h.left, h.one_le, fun v ↦ (h.le v).symm⟩
theorem trans (h' : IsComparable c' H' H'') : IsComparable (c * c') H H'' := by
  obtain ⟨hc, hc'⟩ := And.intro h.nonneg h'.nonneg
  refine ⟨h.left, h'.right, one_le_mul_of_one_le_of_one_le h.one_le h'.one_le, fun v ↦ ⟨?_, ?_⟩⟩
  · grw [(h.le v).1, (h'.le v).1, mul_assoc]
  · grw [(h'.le v).2, (h.le v).2, mul_left_comm, mul_assoc]
theorem mono (le : c ≤ c') : IsComparable c' H H' := by
  refine ⟨h.left, h.right, h.one_le.trans le, fun v ↦ ?_⟩
  grw [← le]
  exacts [h.le v, h.right.posSemidef.dotProduct_mulVec_nonneg v,
    h.left.posSemidef.dotProduct_mulVec_nonneg v]
omit h in
theorem refl (pos : H.PosDef) (one_le : 1 ≤ c) : IsComparable c H H :=
  .mono ⟨pos, pos, le_rfl, by simp⟩ one_le
theorem transpose_mul_mul_of_injective {B : Matrix ι κ ℝ} (basis : Function.Injective B.mulVec) :
    IsComparable c (Bᵀ * H * B) (Bᵀ * H' * B) :=
  ⟨h.left.conjTranspose_mul_mul_same basis, h.right.conjTranspose_mul_mul_same basis, h.one_le,
    fun v ↦ by simpa only [dotProduct_transpose_mul_mul_mulVec] using h.le (B *ᵥ v)⟩
protected theorem fromBlocks (h' : IsComparable c Q Q') :
    IsComparable c (fromBlocks H 0 0 Q) (fromBlocks H' 0 0 Q') := by
  refine ⟨h.left.fromBlocks_zero h'.left, h.right.fromBlocks_zero h'.right, h.one_le, fun v ↦ ?_⟩
  simp only [fromBlocks_mulVec, dotProduct_block v, zero_mulVec, add_zero, zero_add, mul_add]
  exact ⟨add_le_add (h.le _).1 (h'.le _).1, add_le_add (h.le _).2 (h'.le _).2⟩
protected theorem inv [DecidableEq ι] : IsComparable c H⁻¹ H'⁻¹ :=
  ⟨h.left.inv, h.right.inv, h.one_le, fun v ↦
    ⟨h.right.dotProduct_inv_mulVec_le_mul h.left h.nonneg (h.le · |>.2) v,
      h.left.dotProduct_inv_mulVec_le_mul h.right h.nonneg (h.le · |>.1) v⟩⟩
omit h in
theorem sq_apply_le [DecidableEq ι] (h : IsComparable c H 1) (v : ι → ℝ) (i : ι) :
    v i ^ 2 ≤ c * (v ⬝ᵥ H *ᵥ v) :=
  .trans (by simpa using PosDef.one.sq_apply_le_inv_diag_mul_dotProduct_mulVec v i) (h.le v).2
theorem rpow_neg_le {v : ι → ℝ} (ne : v ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (v ⬝ᵥ H' *ᵥ v) ^ (-ε) ≤ c ^ ε * (v ⬝ᵥ H *ᵥ v) ^ (-ε) := by
  have pos : 0 < v ⬝ᵥ H *ᵥ v := h.left.dotProduct_mulVec_pos ne
  have hc := one_pos.trans_le h.one_le
  calc _ ≤ (c⁻¹ * (v ⬝ᵥ H *ᵥ v)) ^ (-ε) := Real.rpow_le_rpow_of_nonpos (by positivity)
        ((inv_mul_le_iff₀ hc).2 (h.le v).1) (neg_nonpos.2 hε)
    _ = _ := by rw [Real.mul_rpow (by positivity) pos.le, ← Real.rpow_neg_eq_inv_rpow, neg_neg]
theorem posSemidef : (c • H' - H).PosSemidef :=
  .of_dotProduct_mulVec_nonneg
    ((h.right.isHermitian.smul (.all c)).sub h.left.isHermitian) fun v ↦ by
    simpa [sub_mulVec, smul_mulVec] using (h.le v).1
theorem kronecker_le (h' : IsComparable c' Q Q') (v : ι × κ → ℝ) :
    v ⬝ᵥ (H ⊗ₖ Q) *ᵥ v ≤ c * c' * (v ⬝ᵥ (H' ⊗ₖ Q') *ᵥ v) := by
  have pos := (h.posSemidef.kronecker (h'.right.posSemidef.smul h'.nonneg)).add
    (h.left.posSemidef.kronecker h'.posSemidef)
  have eq : (c • H' - H) ⊗ₖ (c' • Q') + H ⊗ₖ (c' • Q' - Q) = (c * c') • H' ⊗ₖ Q' - H ⊗ₖ Q := by
    ext
    simp
    ring
  simpa [eq, sub_mulVec, smul_mulVec] using pos.dotProduct_mulVec_nonneg v
protected theorem kronecker (h' : IsComparable c' Q Q') :
    IsComparable (c * c') (H ⊗ₖ Q) (H' ⊗ₖ Q') :=
  ⟨h.left.kronecker h'.left, h.right.kronecker h'.right,
    one_le_mul_of_one_le_of_one_le h.one_le h'.one_le, fun v ↦
      ⟨h.kronecker_le h' v, h.symm.kronecker_le h'.symm v⟩⟩
protected theorem tensorPower [DecidableEq ι] (r : ℕ) :
    IsComparable (c ^ r) (H.tensorPower (Fin r)) (H'.tensorPower (Fin r)) := by
  induction r with
  | zero => simpa [piKronecker_zero] using refl .one le_rfl
  | succ r ih =>
    obtain ⟨A, -, basis, eq⟩ := exists_tensorPower_succ_eq_conj_kronecker ℝ ι r
    simpa only [eq, pow_succ'] using (h.kronecker ih).transpose_mul_mul_of_injective basis
omit h in
theorem transpose_one_add_mul_mul_of_trace_le [DecidableEq ι] (h : IsComparable c H 1)
    {N : Matrix ι ι ℝ} {η : ℝ} (hη : η ∈ Set.Icc 0 1)
    (small : c * (Nᵀ * N).trace * c ≤ (η / 4) ^ 2) :
    IsComparable (1 + η) ((1 + N)ᵀ * H * (1 + N)) H := by
  have hc := h.nonneg
  obtain ⟨hH, -, -, h⟩ := h
  have one_le : 1 ≤ 1 + η := by linarith [hη.1]
  set G := (1 + N)ᵀ * H * (1 + N)
  suffices le : ∀ v, v ⬝ᵥ G *ᵥ v ≤ (1 + η) * (v ⬝ᵥ H *ᵥ v) ∧
      v ⬝ᵥ H *ᵥ v ≤ (1 + η) * (v ⬝ᵥ G *ᵥ v) by
    refine ⟨.of_dotProduct_mulVec_pos (isHermitian_conjTranspose_mul_mul _ hH.isHermitian)
      fun v ne ↦ ?_, hH, one_le, le⟩
    exact pos_of_mul_pos_right ((hH.dotProduct_mulVec_pos ne).trans_le (le v).2) (by positivity)
  intro v
  have nonneg (w) : 0 ≤ w ⬝ᵥ H *ᵥ w := hH.posSemidef.dotProduct_mulVec_nonneg w
  have gram : (Nᵀ * N).PosSemidef := posSemidef_conjTranspose_mul_self N
  have short : N *ᵥ v ⬝ᵥ H *ᵥ N *ᵥ v ≤ (η / 4) ^ 2 * (v ⬝ᵥ H *ᵥ v) := by
    grw [(h _).1, ← dotProduct_transpose_mul_mul_mulVec, mul_one,
      PosDef.one.dotProduct_mulVec_le_trace_mul gram, (h v).2, ← small]
    · simp [mul_assoc]
    all_goals simp [nonneg, gram.trace_nonneg]
  have mixed : |v ⬝ᵥ H *ᵥ N *ᵥ v| ≤ η / 4 * (v ⬝ᵥ H *ᵥ v) := by
    refine abs_le_of_sq_le_sq ?_ (by bound [hη.1, nonneg v])
    grw [hH.posSemidef.dotProduct_mulVec_sq_le, short]
    exacts [le_of_eq (by ring), nonneg v]
  have symm : N *ᵥ v ⬝ᵥ H *ᵥ v = v ⬝ᵥ H *ᵥ N *ᵥ v := IsSymm.dotProduct_mulVec_comm hH.isHermitian
  simp only [G, dotProduct_transpose_mul_mul_mulVec, add_mulVec, one_mulVec, mulVec_add, add_dotProduct, dotProduct_add, symm]
  constructor <;>
    nlinarith [abs_le.1 mixed, mul_nonneg hη.1 (nonneg v), nonneg (N *ᵥ v), hη.1, hη.2]
end IsComparable
protected theorem PosDef.tensorPower [DecidableEq ι] (hH : H.PosDef) (r : ℕ) :
    (H.tensorPower (Fin r)).PosDef :=
  ((IsComparable.refl hH le_rfl).tensorPower r).left
theorem PosDef.vec_dotProduct_kronecker [DecidableEq ι] (hH : H.PosDef) (A : Matrix ι ι ℝ) :
    vec A ⬝ᵥ (H⁻¹ ⊗ₖ H') *ᵥ vec A = (H⁻¹ * (Aᵀ * H' * A)).trace := by
  simp [kronecker_mulVec_vec, vec_dotProduct_vec, hH.inv.isHermitian.isSymm.eq, trace_mul_comm H⁻¹,
    mul_assoc]
theorem PosDef.isComparable_one_of_diag_le_of_inv_diag_le [DecidableEq ι] (hH : H.PosDef)
    (le : ∀ i, H i i ≤ c) (inv_le : ∀ i, H⁻¹ i i ≤ c) (hc : Fintype.card ι * c ≤ c')
    (one_le : 1 ≤ c') : IsComparable c' H 1 := by
  have trace_le {A : Matrix ι ι ℝ} (le : ∀ i, A i i ≤ c) : A.trace ≤ c' :=
    (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ le i).trans (by simpa using hc)
  refine ⟨hH, .one, one_le, fun v ↦ ⟨?_, ?_⟩⟩
  · grw [PosDef.one.dotProduct_mulVec_le_trace_mul hH.posSemidef, inv_one, one_mul, trace_le le]
    exact PosSemidef.one.dotProduct_mulVec_nonneg v
  · grw [hH.dotProduct_mulVec_le_trace_mul .one, mul_one, trace_le inv_le]
    exact hH.posSemidef.dotProduct_mulVec_nonneg v
theorem IsComparable.of_gramCols_eq [DecidableEq ι] (h : IsComparable c H' H'') {a : GL ι ℤ}
    (isometry : H'.gramCols a.1 = H) : IsComparable c H (H''.gramCols a.1) :=
  isometry ▸ h.transpose_mul_mul_of_injective
    (mulVec_injective_of_isUnit (a.isUnit.map (Int.castRingHom ℝ).mapMatrix))
theorem isComparable_diagonal_one [DecidableEq ι] {d : ι → ℝ} (one_le : 1 ≤ c)
    (mem : ∀ i, d i ∈ Set.Icc c⁻¹ c) : IsComparable c (diagonal d) 1 := by
  have pos : 0 < c := one_pos.trans_le one_le
  refine ⟨.diagonal fun i ↦ (inv_pos.2 pos).trans_le (mem i).1, .one, one_le, fun v ↦ ?_⟩
  simp only [dotProduct, mulVec_diagonal, one_mulVec, Finset.mul_sum, mul_left_comm (v _), ← sq]
  constructor <;> refine Finset.sum_le_sum fun i _ ↦ ?_
  · grw [(mem i).2]
  · grw [← (mem i).1, mul_inv_cancel_left₀ pos.ne']
end Matrix
end

-- Lib.InnerProduct.GramDet
section
open scoped InnerProductSpace
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
noncomputable def gramDet (x : ι → V) : ℝ := ‖(Matrix.gram ℂ x).det‖
theorem gramDet_nonneg (x : ι → V) : 0 ≤ gramDet x := norm_nonneg _
theorem gramDet_pos_iff {x : ι → V} : 0 < gramDet x ↔ LinearIndependent ℂ x :=
  norm_pos_iff.trans Matrix.det_gram_ne_zero_iff_linearIndependent
theorem gramDet_unique [Unique ι] (x : ι → V) : gramDet x = ‖x default‖ ^ 2 := by
  simp [gramDet]
theorem gramDet_sum_smul (g : Matrix ι ι ℂ) (x : ι → V) :
    gramDet (fun a ↦ ∑ b, g a b • x b) = ‖g.det‖ ^ 2 * gramDet x := by
  have gram_eq : Matrix.gram ℂ (fun a ↦ ∑ b, g a b • x b) =
      g.transpose.conjTranspose * Matrix.gram ℂ x * g.transpose := by
    ext a b
    simp [Matrix.mul_apply, mul_comm]
  simp only [gramDet, gram_eq, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_transpose,
    norm_mul, norm_star]
  ring
open Set Submodule in
omit [DecidableEq ι] in
theorem exists_orthonormal_mem_span {x : ι → V} (hx : LinearIndependent ℂ x) {u : V}
    (hu : u ∈ span ℂ (range x)) : ∃ e : ι → V, Orthonormal ℂ e ∧
      (∀ a, e a ∈ span ℂ (range x)) ∧ (u ≠ 0 → ∃ a, e a = (‖u‖⁻¹ : ℂ) • u) := by
  let S := span ℂ (range x)
  have : FiniteDimensional ℂ S := .span_of_finite ℂ (finite_range x)
  let U := {v : S | u ≠ 0 ∧ v = (‖u‖⁻¹ : ℂ) • ⟨u, hu⟩}
  have unit : Orthonormal ℂ ((↑) : U → S) :=
    ⟨by simp +contextual [U, norm_smul], by simp +contextual [Pairwise, U]⟩
  obtain ⟨B, b, subset, coe_b⟩ := unit.exists_orthonormalBasis_extension
  let i : ι ≃ B := Fintype.equivOfCardEq
    ((finrank_span_eq_card hx).symm.trans (Module.finrank_eq_card_basis b.toBasis))
  let e := S.subtype ∘ b ∘ i
  have orthonormal : Orthonormal ℂ e :=
    (b.orthonormal.comp i i.injective).comp_linearIsometry S.subtypeₗᵢ
  exact ⟨e, orthonormal, fun a ↦ (b (i a)).2,
    fun ne ↦ ⟨i.symm ⟨_, subset ⟨ne, rfl⟩⟩, by simp [e, coe_b]⟩⟩
theorem norm_det_inner_sq_eq_of_mem_span {x z : ι → V}
    (hz : ∀ a, z a ∈ Submodule.span ℂ (Set.range x)) :
    ‖(Matrix.of fun a b ↦ ⟪z a, x b⟫_ℂ).det‖ ^ 2 = gramDet z * gramDet x := by
  choose g hg using fun a ↦ (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hz a)
  have inner_eq : (Matrix.of fun a b ↦ ⟪z a, x b⟫_ℂ) =
      (Matrix.of g).transpose.conjTranspose * Matrix.gram ℂ x := by
    ext a b
    simp [← hg, Matrix.mul_apply, mul_comm, Function.swap]
  have gramDet_eq : gramDet z = ‖(Matrix.of g).det‖ ^ 2 * gramDet x := by
    simp [← gramDet_sum_smul, hg]
  rw [inner_eq, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_transpose, norm_mul, norm_star,
    ← gramDet, gramDet_eq]
  ring
open scoped ComplexOrder in
theorem gramDet_le_exp (x : ι → V) : gramDet x ≤ Real.exp (∑ a, ‖x a‖ ^ 2 - Fintype.card ι) := by
  simpa [gramDet, Matrix.trace, ← Complex.ofReal_pow]
    using (Matrix.posSemidef_gram ℂ x).norm_det_le_exp_trace_sub_card
theorem norm_det_inner_sq_le (x z : ι → V) : ‖(Matrix.of fun a b ↦ ⟪z a, x b⟫_ℂ).det‖ ^ 2 ≤
    Real.exp (∑ a, ‖z a‖ ^ 2 - Fintype.card ι) * gramDet x := by
  let S := Submodule.span ℂ (Set.range x)
  have : FiniteDimensional ℂ S := .span_of_finite ℂ (Set.finite_range x)
  have inner_eq (a b) : ⟪z a, x b⟫_ℂ = ⟪S.starProjection (z a), x b⟫_ℂ := by
    rw [S.inner_starProjection_left_eq_right,
      S.starProjection_eq_self_iff.2 (Submodule.subset_span ⟨b, rfl⟩)]
  simp_rw [inner_eq]
  have nonneg := gramDet_nonneg x
  grw [norm_det_inner_sq_eq_of_mem_span fun a ↦ S.starProjection_apply_mem (z a), gramDet_le_exp,
    S.norm_starProjection_apply_le]
open Matrix in
theorem gramDet_le_mul_norm_maximalMinor {n : Type*} [Fintype n] {x : ι → V} {A : Matrix ι n ℂ}
    {K : ℝ} (hK : 0 ≤ K) (le : ∀ c : ι → ℂ, ‖∑ s, c s • x s‖ ≤ K * ‖∑ s, c s • A s‖) :
    gramDet x ≤ (K ^ Fintype.card ι * ‖A.maximalMinor‖) ^ 2 := by
  obtain zero | pos := (gramDet_nonneg x).eq_or_lt
  · exact zero ▸ sq_nonneg _
  let B := (K : ℂ) • A
  have le_B (c : ι → ℂ) : ‖∑ s, c s • x s‖ ≤ ‖c ᵥ* B‖ := by
    grw [le c, ← vecMul_eq_sum]
    simp [B, vecMul_smul, norm_smul, abs_of_nonneg hK]
  have rank : LinearIndependent ℂ B.row :=
    Fintype.linearIndependent_iff.2 fun c zero ↦ Fintype.linearIndependent_iff.1
      (gramDet_pos_iff.1 pos) c (by simpa [(vecMul_eq_sum c B).trans zero] using le_B c)
  obtain ⟨I, det_ne, small⟩ := B.exists_abs_inv_mul_le_one (NormedField.toAbsoluteValue ℂ) rank
  set G := B.submatrix id I
  have short (r) : ‖∑ s, G⁻¹ r s • x s‖ ≤ 1 :=
    (le_B _).trans ((pi_norm_le_iff_of_nonneg zero_le_one).2 (small r))
  calc gramDet x = ‖G.det‖ ^ 2 * gramDet fun r ↦ ∑ s, G⁻¹ r s • x s := by
        simp [gramDet_sum_smul, det_ne]
    _ ≤ ‖G.det‖ ^ 2 := by
        grw [gramDet_le_exp, short]
        simp
    _ ≤ ‖B.maximalMinor‖ ^ 2 := by grw [← norm_le_pi_norm B.maximalMinor I, maximalMinor]
    _ = _ := by
        rw [maximalMinor_smul]
        simp [norm_smul, abs_of_nonneg hK]
open Module in
theorem Submodule.exists_finrank_le_card_mul_norm {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [Nonempty ι]
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) :
    ∃ w ∈ W, ‖w‖ ≤ 1 ∧ ∃ i, (finrank 𝕜 W : ℝ) ≤ Fintype.card ι * ‖w i‖ := by
  let e := EuclideanSpace.basisFun ι 𝕜
  have isProj : LinearMap.IsProj W W.starProjection.toLinearMap :=
    ⟨W.starProjection_apply_mem, fun _ ↦ starProjection_eq_self_iff.2⟩
  have trace : (finrank 𝕜 W : 𝕜) = ∑ i, W.starProjection (e i) i := by
    simp [← isProj.trace, LinearMap.trace_eq_sum_inner _ e, e]
  obtain ⟨i, largest⟩ := Finite.exists_max fun i ↦ ‖W.starProjection (e i) i‖
  have large : (finrank 𝕜 W : ℝ) ≤ Fintype.card ι * ‖W.starProjection (e i) i‖ := by
    grw [← RCLike.norm_natCast (K := 𝕜), trace, norm_sum_le, largest]
    simp
  exact ⟨_, W.starProjection_apply_mem _,
    (W.norm_starProjection_apply_le _).trans (e.norm_eq_one i).le, i, large⟩
end

-- Lib.Valuation.ZariskiRiemann.Ultraproduct
section
open Filter Ultrafilter.Ultraproduct
noncomputable section
theorem Ultrafilter.exists_finset_cover {I α : Type*} {s : α → Set I}
    (mem : ∀ U : Ultrafilter I, ∃ a, s a ∈ U) : ∃ S : Finset α, ∀ i, ∃ a ∈ S, i ∈ s a := by
  obtain ⟨S, cover⟩ := isCompact_univ.elim_finite_subcover (fun a ↦ {U : Ultrafilter I | s a ∈ U})
    (fun a ↦ ultrafilter_isOpen_basic (s a)) fun U _ ↦ Set.mem_iUnion.2 (mem U)
  exact ⟨S, fun i ↦ by simpa using cover (Set.mem_univ (pure i))⟩
variable {ι κ : Type*} {K : ι → Type*} [∀ i, Field (K i)]
namespace Ultrafilter
variable (U : Ultrafilter ι) {a : ∀ i, K i}
def subringOfBalls (B : κ → ∀ i, Set (K i)) (total : ∃ n, ∀ i a, a ∈ B n i ∨ a⁻¹ ∈ B n i)
    (closed : ∀ m n, ∃ r, ∀ i, ∀ a ∈ B m i, ∀ b ∈ B n i, a * b ∈ B r i ∧ a - b ∈ B r i) :
    ValuationSubring (U.Product K) :=
  let S : Set (∀ i, K i) := {a | ∃ n, ∀ᶠ i in U, a i ∈ B n i}
  have mem_or_inv_mem (a) : a ∈ S ∨ a⁻¹ ∈ S := total.elim fun n hn ↦
    (eventually_or.1 (.of_forall fun i ↦ hn i (a i))).imp (⟨n, ·⟩) (⟨n, ·⟩)
  have mul_sub_mem {a b} : a ∈ S → b ∈ S → a * b ∈ S ∧ a - b ∈ S := fun ⟨m, ha⟩ ⟨n, hb⟩ ↦ by
    obtain ⟨r, hr⟩ := closed m n
    exact (eventually_and.1 ((ha.and hb).mono fun i hi ↦ hr i _ hi.1 _ hi.2)).imp (⟨r, ·⟩) (⟨r, ·⟩)
  have one_mem : 1 ∈ S := by simpa using mem_or_inv_mem 1
  let A : Subring (∀ i, K i) :=
    { AddSubgroup.ofSub S ⟨1, one_mem⟩
        fun a ha b hb ↦ sub_eq_add_neg a b ▸ (mul_sub_mem ha hb).2 with
      one_mem' := one_mem
      mul_mem' ha hb := (mul_sub_mem ha hb).1 }
  .ofSubring (A.map U.classOf) <| (classOf_surjective U).forall.2 fun a ↦
    (mem_or_inv_mem a).imp (⟨a, ·, rfl⟩) (⟨a⁻¹, ·, rfl⟩)
variable {U} in
theorem classOf_mem_subringOfBalls {B : κ → ∀ i, Set (K i)} {total closed} :
    U.classOf a ∈ U.subringOfBalls B total closed ↔ ∃ n, ∀ᶠ i in U, a i ∈ B n i := by
  refine ⟨fun ⟨b, ⟨n, mem⟩, class_eq⟩ ↦ ⟨n, ?_⟩, (⟨a, ·, rfl⟩)⟩
  filter_upwards [classOf_eq_iff.1 class_eq, mem] with i eq mem
  rwa [← eq]
def ultraproductSubring (V : ∀ i, ValuationSubring (K i)) : ValuationSubring (U.Product K) :=
  U.subringOfBalls (fun (_ : Unit) i ↦ V i)
    (total := ⟨(), fun i ↦ (V i).mem_or_inv_mem⟩)
    (closed := fun _ _ ↦ ⟨(), fun _ _ ha _ hb ↦ ⟨mul_mem ha hb, sub_mem ha hb⟩⟩)
variable {U} in
theorem classOf_mem_ultraproductSubring {V : ∀ i, ValuationSubring (K i)} :
    U.classOf a ∈ U.ultraproductSubring V ↔ ∀ᶠ i in U, a i ∈ V i := by
  simp [ultraproductSubring, classOf_mem_subringOfBalls]
variable {U} in
theorem valuation_classOf_le_iff {Γ : ι → Type*} [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    (v : ∀ i, Valuation (K i) (Γ i)) {b : ∀ i, K i} :
    letI O := U.ultraproductSubring fun i ↦ (v i).valuationSubring
    O.valuation (U.classOf a) ≤ O.valuation (U.classOf b) ↔
      ∀ᶠ i in U, v i (a i) ≤ v i (b i) := by
  let V (i) := (v i).valuationSubring
  calc _ ↔ ∃ z ∈ U.ultraproductSubring V, z * U.classOf b = U.classOf a := by
        simp [ValuationSubring.valuation_le_iff, V]
    _ ↔ ∃ z : ∀ i, K i, ∀ᶠ i in U, z i ∈ V i ∧ z i * b i = a i := by
      simp [(classOf_surjective U).exists, classOf_mem_ultraproductSubring, ← map_mul,
        classOf_eq_iff]
    _ ↔ ∀ᶠ i in U, ∃ z ∈ V i, z * b i = a i := by simp only [skolem]
    _ ↔ _ := eventually_congr <| .of_forall fun i ↦ (v i).le_iff_exists_mul_eq.symm
variable {K : ι → Type*} [∀ i, NormedField (K i)] {a : ∀ i, K i}
def finiteNumbers : ValuationSubring (U.Product K) :=
  U.subringOfBalls (fun (C : ℝ) i ↦ {a | ‖a‖ ≤ C})
    (total := ⟨1, fun i a ↦ (le_total ‖a‖ 1).imp_right fun one_le ↦ by
      simpa using inv_le_one_of_one_le₀ one_le⟩)
    (closed := fun C D ↦ ⟨max (C * D) (C + D), fun i a ha b hb ↦
      ⟨(norm_mul_le_of_le ha hb).trans (le_max_left ..),
        (norm_sub_le_of_le ha hb).trans (le_max_right ..)⟩⟩)
variable {U} in
theorem classOf_mem_finiteNumbers_iff_norm_le :
    U.classOf a ∈ U.finiteNumbers ↔ ∃ C, ∀ᶠ i in U, ‖a i‖ ≤ C :=
  classOf_mem_subringOfBalls
end Ultrafilter
end
end
