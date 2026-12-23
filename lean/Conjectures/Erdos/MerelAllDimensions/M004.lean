import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M000

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Projective.Cone.Proportional
section
open Filter Topology
variable {A K κ : Type*} [Field K] {x y z : κ → K}
def Proportional (x y : κ → K) : Prop := ∃ s : K, s ≠ 0 ∧ y = s • x
def coneOver (f : A → κ → ℂ) (S : Set A) : Set (κ → ℂ) := {x | ∃ p ∈ S, Proportional (f p) x}
def InChart (x : κ → K) (j : κ) (P : Set K) : Prop :=
  x j ≠ 0 ∧ ∀ i, x i / x j ∈ P
def IsOffZeroLocus (𝓑 : Set (Finset κ)) (x : κ → K) (P : Set K := .univ) : Prop :=
  ∃ T ∈ 𝓑, ∀ j ∈ T, InChart x j P
@[simp] theorem inChart_univ {j : κ} : InChart x j .univ ↔ x j ≠ 0 := by simp [InChart]
theorem proportional_iff_span_eq : Proportional x y ↔ K ∙ x = K ∙ y := by
  rw [Submodule.span_singleton_eq_span_singleton]
  exact ⟨fun ⟨c, ne, eq⟩ => ⟨.mk0 c ne, eq.symm⟩, fun ⟨c, eq⟩ => ⟨c, c.ne_zero, eq.symm⟩⟩
theorem Units.mk_eq_mk_iff :
    (⟦y⟧ : MulAction.orbitRel.Quotient Kˣ (κ → K)) = ⟦x⟧ ↔ Proportional x y :=
  Quotient.eq.trans <| (Units.exists_iff_ne_zero (p := (· • x = y))).trans
    (by simp [Proportional, eq_comm])
protected theorem Proportional.rfl : Proportional x x := proportional_iff_span_eq.2 rfl
theorem Proportional.symm (h : Proportional x y) : Proportional y x := by
  simp_all only [proportional_iff_span_eq]
theorem Proportional.trans (hxy : Proportional x y) (hyz : Proportional y z) :
    Proportional x z := by
  simp_all only [proportional_iff_span_eq]
theorem Proportional.smul {c : K} (h : Proportional x y) (hc : c ≠ 0) : Proportional x (c • y) :=
  h.trans ⟨c, hc, rfl⟩
theorem Proportional.div {i : κ} (ne : x i ≠ 0) : Proportional x (x · / x i) :=
  ⟨_, inv_ne_zero ne, funext fun _ => div_eq_inv_mul ..⟩
theorem Proportional.map (h : Proportional x y) (τ : K ≃+* K) : Proportional (τ ∘ x) (τ ∘ y) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨τ s, by simpa using hs, funext fun i => by simp⟩
theorem MvPolynomial.eval_comp_map_eq_zero_iff (τ : K ≃+* K) {F : MvPolynomial κ K} :
    eval (τ ∘ x) (F.map (τ : K →+* K)) = 0 ↔ eval x F = 0 := by
  rw [← τ.coe_toRingHom, ← map_eval, map_eq_zero]
theorem Proportional.ne_zero (h : Proportional x y) (hx : x ≠ 0) : y ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact smul_ne_zero hs hx
theorem Proportional.apply_ne_zero (h : Proportional x y) {i : κ} (ne : x i ≠ 0) : y i ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_ne_zero hs ne
theorem Proportional.div_eq (h : Proportional x y) (i j : κ) : y i / y j = x i / x j := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_div_mul_left _ _ hs
theorem Proportional.of_div_eq {j : κ} (ne : y j ≠ 0) (eq : ∀ i, y i / y j = x i / x j) :
    Proportional x y :=
  have chart : x j ≠ 0 := fun zero => by simpa [zero, ne] using eq j
  (div chart).trans (by simpa only [eq] using (div ne).symm)
theorem Proportional.mem_span (h : Proportional x y) : y ∈ K ∙ x :=
  (proportional_iff_span_eq.1 h).ge (Submodule.mem_span_singleton_self y)
theorem Proportional.of_mem_span (mem : y ∈ K ∙ x) (ne : y ≠ 0) : Proportional x y :=
  have ⟨c, eq⟩ := Submodule.mem_span_singleton.1 mem
  ⟨c, left_ne_zero_of_smul (eq.trans_ne ne), eq.symm⟩
theorem Pi.exists_eq_smul_iff_forall_mul_eq {u v : κ → K} (hv : v ≠ 0) :
    (∃ a : K, u = a • v) ↔ ∀ i j, u i * v j = u j * v i := by
  constructor
  · rintro ⟨a, rfl⟩ i j
    exact mul_right_comm a (v i) (v j)
  · obtain ⟨j, hj : v j ≠ 0⟩ := Function.ne_iff.1 hv
    exact fun minors => ⟨u j / v j, funext fun i => by simp [field, minors i j]⟩
theorem proportional_iff_forall_mul_eq (hx : x ≠ 0) :
    Proportional x y ↔ y ≠ 0 ∧ ∀ i j, x i * y j = x j * y i := by
  have minors : y ∈ K ∙ x ↔ ∀ i j, x i * y j = x j * y i := by
    simpa only [Submodule.mem_span_singleton, eq_comm, mul_comm] using
      Pi.exists_eq_smul_iff_forall_mul_eq (u := y) hx
  rw [← minors]
  exact ⟨fun h => ⟨h.ne_zero hx, h.mem_span⟩, fun ⟨ne, mem⟩ => .of_mem_span mem ne⟩
theorem Proportional.of_tendsto {l : Filter A} [l.NeBot] {f g : A → κ → ℂ} {x y : κ → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y))
    (h : ∀ᶠ a in l, Proportional (f a) (g a)) : Proportional x y := by
  have minors (i j) : ∀ᶠ a in l, f a i * g a j = f a j * g a i :=
    h.mono fun a ⟨s, _, eq⟩ => by simp [eq, mul_comm, mul_left_comm]
  exact (proportional_iff_forall_mul_eq hx).2 ⟨hy, fun i j => tendsto_nhds_unique_of_eventuallyEq
    ((hf.apply_nhds i).mul (hg.apply_nhds j))
      ((hf.apply_nhds j).mul (hg.apply_nhds i)) (minors i j)⟩
end

-- Lib.Projective.Cone.Segre
section
open Filter Metric Submodule
def segreProduct {K κ κ' : Type*} [Mul K] (x : κ → K) (x' : κ' → K) (i : κ × κ') : K :=
  x i.1 * x' i.2
abbrev portSegre {K κ κ' : Type*} [Mul K] (x : κ → K) (x' : κ' → K) := segreProduct x x'
theorem portSegreApply {K κ κ' : Type*} [Mul K] (x : κ → K) (x' : κ' → K) (i : κ × κ') :
    segreProduct x x' i = x i.1 * x' i.2 := rfl
theorem segreProduct_ne_zero {K κ κ' : Type*} [Field K] {x : κ → K} {x' : κ' → K} :
    segreProduct x x' ≠ 0 ↔ x ≠ 0 ∧ x' ≠ 0 := by
  simp [Function.ne_iff, segreProduct]
variable {κ κ' : Type} {x w : κ → ℂ} {x' w' : κ' → ℂ}
theorem segreProduct_comp_swap : segreProduct x x' ∘ .swap = segreProduct x' x :=
  funext fun _ => mul_comm ..
theorem segreProduct_mem_span (mem : x ∈ ℂ ∙ w) (mem' : x' ∈ ℂ ∙ w') :
    segreProduct x x' ∈ ℂ ∙ segreProduct w w' := by
  obtain ⟨⟨s, rfl⟩, s', rfl⟩ := mem_span_singleton.1 mem, mem_span_singleton.1 mem'
  exact mem_span_singleton.2 ⟨s * s', funext fun _ => mul_mul_mul_comm ..⟩
theorem segreProduct_column_mem_span (j : κ') : segreProduct x x' ∘ (·, j) ∈ ℂ ∙ x :=
  mem_span_singleton.2 ⟨x' j, funext fun _ => mul_comm ..⟩
theorem mapsTo_comp_span {ι : Type} {j : ι → κ} {y : ι → ℂ} (mem : x ∘ j ∈ ℂ ∙ y) :
    Set.MapsTo (fun v : κ → ℂ => v ∘ j) (ℂ ∙ x) (ℂ ∙ y) := fun _ multiple =>
  have ⟨c, eq⟩ := mem_span_singleton.1 multiple
  eq ▸ smul_mem _ c mem
theorem comp_segreProduct (σ : ℂ ≃+* ℂ) :
    σ ∘ segreProduct x x' = segreProduct (σ ∘ x) (σ ∘ x') :=
  funext fun _ => map_mul σ _ _
theorem Proportional.comp {ι κ : Type} {x x' : κ → ℂ} (h : Proportional x x') (i : ι → κ) :
    Proportional (x ∘ i) (x' ∘ i) :=
  h.imp fun _ ⟨ne, eq⟩ => ⟨ne, congrArg (· ∘ i) eq⟩
theorem Proportional.segreProduct (h : Proportional x w) (h' : Proportional x' w') :
    Proportional (segreProduct x x') (segreProduct w w') := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨s', hs', rfl⟩ := h'
  exact ⟨s * s', mul_ne_zero hs hs', funext fun _ => mul_mul_mul_comm ..⟩
theorem column_and_row_mem_span {z : κ × κ' → ℂ} (mem : z ∈ ℂ ∙ segreProduct x x') :
    (∀ j, z ∘ (·, j) ∈ ℂ ∙ x) ∧ ∀ i, z ∘ (i, ·) ∈ ℂ ∙ x' := by
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 mem
  exact ⟨fun j => smul_mem _ c (segreProduct_column_mem_span j),
    fun i => smul_mem _ c (mem_span_singleton.2 ⟨x i, rfl⟩)⟩
theorem Proportional.column_and_row_of_segreProduct {z : κ × κ' → ℂ}
    (h : Proportional (portSegre x x') z) {i j} (ne : z (i, j) ≠ 0) :
    Proportional x (z ∘ (·, j)) ∧ Proportional x' (z ∘ (i, ·)) :=
  have ⟨column, row⟩ := column_and_row_mem_span h.mem_span
  ⟨.of_mem_span (column j) (Function.ne_iff.2 ⟨i, ne⟩),
    .of_mem_span (row i) (Function.ne_iff.2 ⟨j, ne⟩)⟩
def RefinesCoords {A : Type} (S : Set A) (z : A → κ → ℂ) (θ : A → κ' → ℂ) : Prop :=
  ∀ p ∈ S, ∃ j, z p ∘ j ≠ 0 ∧ ∀ q ∈ S, z q ∘ j ∈ ℂ ∙ θ q
namespace RefinesCoords
variable {A B ι ι' : Type} {S : Set A} {T : Set B} {z : A → ι → ℂ} {θ : A → κ → ℂ}
theorem refl (ne : ∀ p ∈ S, θ p ≠ 0) : RefinesCoords S θ θ :=
  fun p hp => ⟨id, ne p hp, fun _ _ => mem_span_singleton_self _⟩
variable (h : RefinesCoords S z θ)
include h
theorem ne_zero (p) (hp : p ∈ S) : z p ≠ 0 := fun zero => by simpa [zero] using h p hp
theorem comp {f} (maps : T.MapsTo f S) : RefinesCoords T (z ∘ f) (θ ∘ f) :=
  fun _ hp => (h _ (maps hp)).imp fun _ => .imp_right fun multiple _ hq => multiple _ (maps hq)
theorem trans {η : A → κ' → ℂ} (h' : RefinesCoords S θ η) : RefinesCoords S z η := fun p hp => by
  obtain ⟨⟨j, ne, multiple⟩, j', ne', multiple'⟩ := h p hp, h' p hp
  refine ⟨j ∘ j', ?_, fun q hq => mapsTo_comp_span (multiple' q hq) (multiple q hq)⟩
  have same : Proportional (θ p) (z p ∘ j) := .of_mem_span (multiple p hp) ne
  exact (same.comp j').ne_zero ne'
theorem prod {z' : B → ι' → ℂ} {θ' : B → κ' → ℂ} (h' : RefinesCoords T z' θ') :
    RefinesCoords (S ×ˢ T) (fun p => segreProduct (z p.1) (z' p.2))
      fun p => segreProduct (θ p.1) (θ' p.2) := fun p hp => by
  obtain ⟨⟨j, ne, multiple⟩, j', ne', multiple'⟩ := h _ hp.1, h' _ hp.2
  exact ⟨Prod.map j j', segreProduct_ne_zero.2 ⟨ne, ne'⟩,
    fun q hq => segreProduct_mem_span (multiple _ hq.1) (multiple' _ hq.2)⟩
omit h in
theorem segreProduct {ψ : A → ι' → ℂ} (ne : ∀ p ∈ S, segreProduct (z p) (ψ p) ≠ 0) :
    RefinesCoords S (fun p => segreProduct (z p) (ψ p)) z := fun p hp =>
  have ⟨c, ne⟩ := Function.ne_iff.1 (ne p hp)
  ⟨(·, c.2), Function.ne_iff.2 ⟨c.1, ne⟩, fun _ _ => segreProduct_column_mem_span c.2⟩
end RefinesCoords
theorem proportional_segreProduct_comp_iff {ν : Type} {c : ν → κ × κ'} {i j} (hi : x i ≠ 0)
    (hj : x' j ≠ 0) (column : ∀ l, (l, j) ∈ Set.range c) (row : ∀ l, (i, l) ∈ Set.range c) :
    Proportional (segreProduct x x' ∘ c) (segreProduct w w' ∘ c) ↔
      Proportional x w ∧ Proportional x' w' := by
  refine ⟨fun ⟨s, hs, eq⟩ => ?_, fun h => (h.1.segreProduct h.2).comp c⟩
  have entry : ∀ a ∈ Set.range c, w a.1 * w' a.2 = s * (x a.1 * x' a.2) :=
    Set.forall_mem_range.2 (congrFun eq)
  obtain ⟨left, right⟩ : w i ≠ 0 ∧ w' j ≠ 0 := by simp [← mul_ne_zero_iff, entry _ (row j), *]
  exact ⟨.of_div_eq left fun l => by grind [entry _ (column l), entry _ (column i)],
    .of_div_eq right fun l => by grind [entry _ (row l), entry _ (row j)]⟩
theorem proportional_segreProduct_iff (hx : x ≠ 0) (hx' : x' ≠ 0) :
    Proportional (segreProduct x x') (segreProduct w w') ↔
      Proportional x w ∧ Proportional x' w' := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := Function.ne_iff.1 hx, Function.ne_iff.1 hx'
  exact proportional_segreProduct_comp_iff (c := id) hi hj (by simp) (by simp)
variable {P : Set ℂ} {j : κ} {j' : κ'} {R : ℝ}
theorem inChart_closedBall [Fintype κ] : InChart x j (closedBall 0 R) ↔ x j ≠ 0 ∧ ‖x‖ ≤ R * ‖x j‖ :=
  have : Nonempty κ := ⟨j⟩
  and_congr_right fun ne => by simp [pi_norm_le_iff_of_nonempty, div_le_iff₀, ne]
namespace InChart
theorem of_proportional (h : InChart x j P) (same : Proportional x w) : InChart w j P :=
  ⟨same.apply_ne_zero h.1, by simpa only [same.div_eq] using h.2⟩
theorem of_mem_span (h : InChart x j P) (mem : x ∈ ℂ ∙ w) : InChart w j P :=
  h.of_proportional (.symm (.of_mem_span mem (Function.ne_iff.2 ⟨j, h.1⟩)))
theorem of_segreProduct (h : InChart (segreProduct x x') (j, j') P) :
    InChart x j P ∧ InChart x' j' P :=
  have ⟨left, right⟩ : x j ≠ 0 ∧ x' j' ≠ 0 := mul_ne_zero_iff.1 h.1
  ⟨⟨left, fun i => by simpa [segreProduct, mul_div_mul_right, right] using h.2 (i, j')⟩,
    right, fun i => by simpa [segreProduct, mul_div_mul_left, left] using h.2 (j, i)⟩
theorem nonneg (h : InChart x j (closedBall 0 R.exp)) : 0 ≤ R := by simpa [h.1] using h.2 j
end InChart
abbrev IsFarFromZeroLocus (𝓑 : Set (Finset κ)) (x : κ → ℂ) (R : ℝ) : Prop :=
  IsOffZeroLocus 𝓑 x (closedBall 0 R.exp)
variable {𝓑 : Set (Finset κ)} {𝓑' : Set (Finset κ')}
theorem IsOffZeroLocus.of_mem_span (off : IsOffZeroLocus 𝓑 x P) (mem : x ∈ ℂ ∙ w) :
    IsOffZeroLocus 𝓑 w P :=
  off.imp fun _ => .imp_right fun charts j hj => (charts j hj).of_mem_span mem
section Product
variable (ne : ∀ T ∈ 𝓑, T.Nonempty) (ne' : ∀ T ∈ 𝓑', T.Nonempty)
include ne ne'
theorem IsOffZeroLocus.exists_column_and_row {z : κ × κ' → ℂ}
    (off : IsOffZeroLocus (Set.image2 (· ×ˢ ·) 𝓑 𝓑') z P) :
    ∃ i j, IsOffZeroLocus 𝓑 (z ∘ (·, j)) P ∧ IsOffZeroLocus 𝓑' (z ∘ (i, ·)) P := by
  obtain ⟨_, ⟨T, hT, T', hT', rfl⟩, charts⟩ := off
  obtain ⟨⟨i, hi⟩, j, hj⟩ := ne T hT, ne' T' hT'
  exact ⟨i, j, ⟨T, hT, fun a ha => (charts (a, j) (by grind)).imp_right (· ⟨·, j⟩)⟩,
    T', hT', fun b hb => (charts (i, b) (by grind)).imp_right (· ⟨i, ·⟩)⟩
theorem IsOffZeroLocus.of_segreProduct
    (off : IsOffZeroLocus (Set.image2 (· ×ˢ ·) 𝓑 𝓑') (segreProduct x x') P) :
    IsOffZeroLocus 𝓑 x P ∧ IsOffZeroLocus 𝓑' x' P :=
  have ⟨i, j, left, right⟩ := off.exists_column_and_row ne ne'
  have ⟨column, row⟩ := column_and_row_mem_span (mem_span_singleton_self (segreProduct x x'))
  ⟨left.of_mem_span (column j), right.of_mem_span (row i)⟩
end Product
theorem IsOffZeroLocus.segreProduct (off : IsOffZeroLocus 𝓑 x) (off' : IsOffZeroLocus 𝓑' x') :
    IsOffZeroLocus (Set.image2 (· ×ˢ ·) 𝓑 𝓑') (segreProduct x x') := by
  obtain ⟨⟨T, hT, ne⟩, T', hT', ne'⟩ := off, off'
  exact ⟨_, ⟨T, hT, T', hT', rfl⟩, by simp_all [portSegreApply]⟩
theorem IsOffZeroLocus.exists_eventually_isFarFromZeroLocus [Finite κ]
    (off : IsOffZeroLocus 𝓑 x) : ∃ R, ∀ᶠ w in nhds x, IsFarFromZeroLocus 𝓑 w R := by
  obtain ⟨T, hT, ne⟩ := off
  have := Fintype.ofFinite κ
  have large : ∀ᶠ R : ℝ in atTop, ∀ j ∈ T, ‖x‖ < R.exp * ‖x j‖ := T.eventually_all.2 fun j hj =>
    (Real.tendsto_exp_atTop.atTop_mul_const (by simpa using ne j hj)).eventually_gt_atTop _
  obtain ⟨R, lt⟩ := large.exists
  have near : ∀ᶠ w in nhds x, ∀ j ∈ T, ‖w‖ < R.exp * ‖w j‖ := T.eventually_all.2 fun j hj =>
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (lt j hj)
  exact ⟨R, near.mono fun w lt => ⟨T, hT, by grind [inChart_closedBall, norm_nonneg, norm_zero]⟩⟩
section Monomial
variable {A A' J S : Type} (L : Type) [Fintype L] (z : A → J → ℂ) (π : J → S) (θ : A → κ → ℂ)
variable (𝓑) in
def IsMonomialIn : Prop := ∀ B ∈ 𝓑, ∃ f : J → L → κ,
  (∀ x, ∃ a, ∀ c, a * z x c = ∏ l, θ x (f c l)) ∧ ∀ s, ∃ c, π c = s ∧ ∀ l, f c l ∈ B
namespace IsMonomialIn
variable {L z π θ} (h : IsMonomialIn 𝓑 L z π θ)
include h
theorem exists_inChart {x} {P P' : Set ℂ} (off : IsOffZeroLocus 𝓑 (θ x) P)
    (prod_mem : ∀ t : L → ℂ, (∀ l, t l ∈ P) → ∏ l, t l ∈ P') (s) :
    ∃ c, π c = s ∧ InChart (z x) c P' := by
  obtain ⟨B, hB, charts⟩ := off
  obtain ⟨f, monomial, classes⟩ := h B hB
  obtain ⟨c, class_eq : π c = s, mem : ∀ l, f c l ∈ B⟩ := classes s
  have chart : InChart (fun i => ∏ l, θ x (f i l)) c P' :=
    ⟨Finset.prod_ne_zero_iff.2 fun l _ => (charts _ (mem l)).1,
      fun i => by simpa using prod_mem _ fun l => (charts _ (mem l)).2 (f i l)⟩
  exact ⟨c, class_eq, chart.of_mem_span (mem_span_singleton.2 ((monomial x).imp fun _ => funext))⟩
theorem exists_proportional [Nonempty S] {B} (hB : B ∈ 𝓑) : ∃ f : J → L → κ,
    ∀ y, (∀ i ∈ B, θ y i ≠ 0) → Proportional (z y) fun c => ∏ l, θ y (f c l) := by
  obtain ⟨f, monomial, classes⟩ := h B hB
  refine ⟨f, fun y ne => ?_⟩
  obtain ⟨a, eq : ∀ c, a * z y c = ∏ l, θ y (f c l)⟩ := monomial y
  obtain ⟨c, -, mem : ∀ l, f c l ∈ B⟩ := classes (Classical.arbitrary S)
  have product : a * z y c ≠ 0 := by simp_all [Finset.prod_ne_zero_iff]
  exact ⟨a, left_ne_zero_of_mul product, (funext eq).symm⟩
theorem proportional_comp [Nonempty S] {σ : ℂ ≃+* ℂ} {x x'} (off : IsOffZeroLocus 𝓑 (θ x))
    (conjugate : Proportional (σ ∘ θ x) (θ x')) : Proportional (σ ∘ z x) (z x') := by
  obtain ⟨⟨B, hB, ne⟩, t, t_ne, θ_eq⟩ := off, conjugate
  obtain ⟨f, multiple⟩ := h.exists_proportional hB
  let m (y c) := ∏ l, θ y (f c l)
  have monomials : Proportional (σ ∘ m x) (m x') :=
    ⟨_, pow_ne_zero (Fintype.card L) t_ne, by simp [funext_iff, m, θ_eq, Finset.prod_mul_distrib]⟩
  exact ((multiple x (by simpa using ne)).map σ).trans
    (monomials.trans (multiple x' (by simp_all)).symm)
variable (g : A' → A) (θ' : A' → κ' → ℂ)
  (ne : ∀ B ∈ 𝓑', B.Nonempty)
include ne
theorem segreProduct_left : IsMonomialIn (Set.image2 (· ×ˢ ·) 𝓑 𝓑') L (z ∘ g) π
    fun x => segreProduct (θ (g x)) (θ' x) := by
  rintro _ ⟨B, hB, B', hB', rfl⟩
  obtain ⟨⟨f, eq, classes⟩, j, hj⟩ := h B hB, ne B' hB'
  refine ⟨fun c l => (f c l, j), fun x => ?_, by simpa [hj]⟩
  obtain ⟨a, eq⟩ := eq (g x)
  use θ' x j ^ Fintype.card L * a
  intro c
  calc _ = (∏ l, θ (g x) (f c l)) * θ' x j ^ Fintype.card L := by grind
    _ = ∏ l, θ (g x) (f c l) * θ' x j := by simp [Finset.prod_mul_distrib]
theorem segreProduct_right : IsMonomialIn (Set.image2 (· ×ˢ ·) 𝓑' 𝓑) L (z ∘ g) π
    fun x => segreProduct (θ' x) (θ (g x)) := by
  rintro _ ⟨B', hB', B, hB, rfl⟩
  obtain ⟨f, eq, classes⟩ := h.segreProduct_left g θ' ne _ ⟨B, hB, B', hB', rfl⟩
  exact ⟨fun c l => (f c l).swap, by simpa [segreProduct, mul_comm] using eq,
    by simpa [and_comm] using classes⟩
end IsMonomialIn
end Monomial
end

-- Lib.Hermitian.Adele.ProfiniteInt
section
noncomputable section
theorem Padic.norm_natCast_le_of_dvd {l M M' : ℕ} [Fact l.Prime] (dvd : M ∣ M') :
    ‖(M' : ℚ_[l])‖ ≤ ‖(M : ℚ_[l])‖ := by
  obtain ⟨c, rfl⟩ := dvd
  grw [Nat.cast_mul, norm_mul, IsUltrametricDist.norm_natCast_le_one ℚ_[l] c, mul_one]
namespace PadicInt
variable {l N : ℕ} [Fact l.Prime] {x : ℤ_[l]}
theorem natCast_dvd_iff (hN : N ≠ 0) : (N : ℤ_[l]) ∣ x ↔ toZModPow (N.factorization l) x = 0 := by
  have unit : IsUnit ((ordCompl[l] N : ℕ) : ℤ_[l]) :=
    isUnit_iff.2 (norm_natCast_eq_one_iff.2 (Nat.coprime_ordCompl Fact.out hN))
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N l]
  rw [Nat.cast_mul, unit.mul_right_dvd, ← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton,
    Nat.cast_pow]
theorem dvd_iff_norm_le {a : ℤ_[l]} : a ∣ x ↔ ‖x‖ ≤ ‖a‖ :=
  (Valuation.integer.integers (NormedField.valuation (K := ℚ_[l]))).dvd_iff_le
end PadicInt
instance Nat.Primes.fact_prime (l : Nat.Primes) : Fact l.1.Prime := ⟨l.2⟩
abbrev ProfiniteInt : Type := ∀ l : Nat.Primes, ℤ_[l]
namespace ProfiniteInt
variable {N N' : ℕ} [NeZero N] [NeZero N'] {x y : ProfiniteInt}
def reduce (N : ℕ) [NeZero N] : ProfiniteInt →+* ZMod N :=
  (ZMod.equivPi N (NeZero.ne N)).symm.toRingHom.comp <| RingHom.pi fun l : N.primeFactors ↦
    letI p : Nat.Primes := ⟨l, Nat.prime_of_mem_primeFactors l.2⟩
    (PadicInt.toZModPow (p := p) (N.factorization p)).comp (Pi.evalRingHom _ p)
theorem reduce_eq_iff_forall : reduce N x = reduce N y ↔
    ∀ l, (x l).toZModPow (N.factorization l) = (y l).toZModPow (N.factorization l) := by
  rw [reduce]
  refine (ZMod.equivPi N (NeZero.ne N)).symm.injective.eq_iff.trans
    ⟨fun congr l ↦ ?_, fun congr ↦ funext fun l ↦ congr _⟩
  by_cases mem : l.1 ∈ N.primeFactors
  ·
    exact congrFun congr ⟨l, mem⟩
  ·
    rw [Finsupp.notMem_support_iff.1 mem]
    exact Subsingleton.elim (α := ZMod 1) _ _
theorem reduce_eq_zero_iff_dvd : reduce N x = 0 ↔ (N : ProfiniteInt) ∣ x := by
  rw [← map_zero (reduce N), reduce_eq_iff_forall]
  simp [pi_dvd_iff, PadicInt.natCast_dvd_iff (NeZero.ne N)]
theorem reduce_eq_iff_exists_add : reduce N x = reduce N y ↔ ∃ w, x = y + N • w := by
  rw [← sub_eq_zero, ← map_sub, reduce_eq_zero_iff_dvd]
  simp only [dvd_def, sub_eq_iff_eq_add', nsmul_eq_mul]
theorem intCast_dvd_iff {n m : ℤ} : (n : ProfiniteInt) ∣ m ↔ n ∣ m := by
  suffices nat : ∀ N : ℕ, (N : ProfiniteInt) ∣ m ↔ (N : ℤ) ∣ m by
    obtain ⟨N, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [nat]
  intro N
  obtain rfl | ⟨_⟩ := eq_zero_or_neZero N
  · simp
  · rw [← reduce_eq_zero_iff_dvd, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
theorem castHom_reduce (dvd : N ∣ N') (x : ProfiniteInt) :
    ZMod.castHom dvd (ZMod N) (reduce N' x) = reduce N x := by
  obtain ⟨z, w, rfl⟩ : ∃ (z : ℕ) (w : ProfiniteInt), x = z + N' • w :=
    ⟨(reduce N' x).val, reduce_eq_iff_exists_add.1 (by simp)⟩
  simp [(ZMod.natCast_eq_zero_iff ..).2 dvd, -ZMod.castHom_apply]
theorem ext_reduce (h : ∀ (N : ℕ) [NeZero N], reduce N x = reduce N y) : x = y :=
  funext fun l ↦ PadicInt.ext_of_toZModPow.1 fun k ↦ by
    have congr := reduce_eq_iff_forall.1 (h (l ^ k)) l
    rwa [Nat.factorization_pow_self l.2] at congr
theorem continuous_reduce (N : ℕ) [NeZero N] : Continuous (reduce N) := by
  have closed : IsClosed ((reduce N).toAddMonoidHom.ker : Set ProfiniteInt) := by
    convert (isCompact_range (continuous_const_mul (N : ProfiniteInt))).isClosed
    exact Set.ext fun _ ↦ reduce_eq_zero_iff_dvd.trans (exists_congr fun _ ↦ eq_comm)
  refine continuous_of_continuousAt_zero (reduce N) ?_
  simpa [ContinuousAt] using!
    (AddSubgroup.isOpen_of_isClosed_of_finiteIndex _ closed).mem_nhds (zero_mem _)
end ProfiniteInt
end
end

-- Lib.LFunction.Hecke.GammaFactor
section
open Complex MeasureTheory Module NumberField.InfinitePlace
open scoped Real
theorem Complex.norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq <|
    setIntegral_congr_fun measurableSet_Ioi fun t pos => ?_
  simp [norm_cpow_eq_rpow_re_of_pos pos, norm_exp]
theorem Complex.norm_Gammaℝ_le {s : ℂ} (hs : s.re ∈ Set.Icc (1 / 2) 6) : ‖Gammaℝ s‖ ≤ 24 := by
  set x := s.re / 2
  have ⟨lower, upper⟩ : 1 / 4 ≤ x ∧ x ≤ 3 := by grind
  have power : π ^ (-x) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)
  have convex : Real.Gamma (x + 1) ≤ max (Real.Gamma 1) (Real.Gamma 4) :=
    Real.convexOn_Gamma.le_max_of_mem_Icc (by simp) (by simp) (by grind)
  calc ‖Gammaℝ s‖ = π ^ (-x) * ‖Gamma (s / 2)‖ := by
        simp [Gammaℝ_def, norm_cpow_eq_rpow_re_of_pos Real.pi_pos, x, neg_div]
    _ ≤ Real.Gamma x := by
        grw [power, one_mul, norm_Gamma_le_Gamma_re (by simp; linarith [hs.1]), div_ofNat_re]
    _ = Real.Gamma (x + 1) / x := by
        rw [Real.Gamma_add_one (by positivity)]
        field_simp
    _ ≤ 24 := by
        grw [convex, ← lower]
        norm_num [Real.Gamma_ofNat_eq_factorial, Nat.factorial]
theorem Complex.exists_differentiable_Gammaℝ_pow_mul_eq_one (r c b : ℕ) :
    ∃ γ, Differentiable ℂ γ ∧
      ∀ s : ℂ, 0 < s.re → s ^ r * (Gammaℝ s ^ (r + c) * Gammaℝ (s + 1) ^ b) * γ s = 1 := by
  let e (s : ℂ) := (Gammaℝ s)⁻¹
  have entire : Differentiable ℂ e := differentiable_Gammaℝ_inv
  refine ⟨fun s => (e (s + 2) / 2 / π) ^ r * e s ^ c * e (s + 1) ^ b, by fun_prop, fun s pos => ?_⟩
  simp only [e, Gammaℝ_add_two (ne_zero_of_re_pos pos), div_pow, inv_pow, mul_pow]
  field [ne_zero_of_re_pos pos, Gammaℝ_ne_zero_of_re_pos pos,
    Gammaℝ_ne_zero_of_re_pos (s := s + 1) (add_pos pos one_pos)]
namespace NumberField
variable (K : Type*) [Field K] [NumberField K]
theorem finrank_eq_card_add_nrComplexPlaces :
    finrank ℚ K = Fintype.card (InfinitePlace K) + nrComplexPlaces K := by
  grind [card_add_two_mul_card_eq_rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
noncomputable abbrev sqrtDiscrPow (s : ℂ) : ℂ := exp (s * Real.log √|(discr K : ℝ)|)
noncomputable def dedekindGammaFactor (s : ℂ) : ℂ := sqrtDiscrPow K s *
  (Gammaℝ s ^ Fintype.card (InfinitePlace K) * Gammaℝ (s + 1) ^ nrComplexPlaces K)
theorem dedekindGammaFactor_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    dedekindGammaFactor K s ≠ 0 := by
  simp [dedekindGammaFactor, Gammaℝ_ne_zero_of_re_pos, hs, add_pos]
theorem differentiable_inv_dedekindGammaFactor :
    Differentiable ℂ fun s => (dedekindGammaFactor K s)⁻¹ := by
  simp only [dedekindGammaFactor, mul_inv, ← inv_pow, ← exp_neg]
  exact .mul (by fun_prop) <|
    (differentiable_Gammaℝ_inv.pow _).mul ((differentiable_Gammaℝ_inv.comp (by fun_prop)).pow _)
theorem dedekindGammaFactor_zero : dedekindGammaFactor K 0 = 0 := by
  simp [dedekindGammaFactor, Gammaℝ_def]
theorem norm_dedekindGammaFactor_le {s : ℂ} (hs : s.re ∈ Set.Icc (1 / 2) 4) :
    ‖dedekindGammaFactor K s‖ ≤
      |(discr K : ℝ)| * 200 ^ finrank ℚ K * ‖dedekindGammaFactor K 2‖ := by
  have one_le : 1 ≤ |(discr K : ℝ)| := mod_cast Int.one_le_abs (discr_ne_zero K)
  have power (z : ℂ) : ‖sqrtDiscrPow K z‖ = |(discr K : ℝ)| ^ (z.re / 2) := by
    simp [norm_exp, Real.rpow_def_of_pos (one_pos.trans_le one_le), Real.log_sqrt, field]
  have even : ‖Gammaℝ s‖ ≤ 200 * ‖Gammaℝ 2‖ := by
    grw [norm_Gammaℝ_le (by grind)]
    simp [Gammaℝ_def, cpow_neg_one, field]
    linarith [Real.pi_lt_four]
  have odd : ‖Gammaℝ (s + 1)‖ ≤ 200 * ‖Gammaℝ (2 + 1)‖ := by
    grw [norm_Gammaℝ_le (by simp; grind), add_comm, Gammaℝ_add_two one_ne_zero]
    simp [field]
    linarith [Real.pi_lt_four]
  calc _ ≤ |(discr K : ℝ)| ^ (4 / 2 : ℝ) * ((200 * ‖Gammaℝ 2‖) ^ Fintype.card (InfinitePlace K) *
        (200 * ‖Gammaℝ (2 + 1)‖) ^ nrComplexPlaces K) := by
        simp only [dedekindGammaFactor, norm_mul, norm_pow, power]
        grw [even, odd, hs.2]
    _ = _ := by
        norm_num [dedekindGammaFactor, power, finrank_eq_card_add_nrComplexPlaces, -sq_abs]
        ring
end NumberField
end

-- Lib.WittVector.UniversalProperty
section
theorem MonoidHom.exists_ringHom_of_add_eq_one {K Q : Type*} [Field K] [Infinite K] [CommRing Q]
    (f : Kˣ →* Q) (one : ∀ s t : Kˣ, (s + t : K) = 1 → f s + f t = 1) :
    ∃ φ : K →+* Q, ∀ t : Kˣ, φ t = f t := by
  classical
  let φ := MulChar.ofUnitHom f.toHomUnits
  have units (t : Kˣ) : φ t = f t := MulChar.ofUnitHom_coe _ t
  have add {a b} (ne : a + b ≠ 0) : φ (a + b) = φ a + φ b := by
    obtain rfl | ⟨a, rfl⟩ := GroupWithZero.eq_zero_or_unit a
    · simp [φ.map_zero]
    obtain rfl | ⟨b, rfl⟩ := GroupWithZero.eq_zero_or_unit b
    · simp [φ.map_zero]
    obtain ⟨c, eq⟩ := ne.isUnit
    have scaled : f (a / c) + f (b / c) = 1 := one _ _ (by simp [← add_div, ← eq])
    simpa [← eq, units, mul_add, ← map_mul] using congr(f c * $scaled).symm
  refine ⟨.mk' φ.toMonoidHom fun a b => ?_, units⟩
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({-a, -(a + b)} : Finset K)
  have shifted := calc φ c + φ (a + b)
    _ = φ (c + a + b) := by rw [add_assoc, add (a := c) (by grind)]
    _ = φ c + (φ a + φ b) := by rw [add (by grind), add (by grind), add_assoc]
  exact add_left_cancel shifted
namespace WittVector
variable {p n : ℕ} [Fact p.Prime]
theorem exists_ringHom_teichmuller_mk {A : Type*} [CommRing A] (torsion : (p : A) ^ n = 0) :
    ∃ ghost : WittVector p (A ⧸ Ideal.span {(p : A)}) →+* A,
      ∀ a, ghost (teichmuller p (Ideal.Quotient.mk _ a)) = a ^ p ^ n := by
  have vanishes (a) (mem : a ∈ Ideal.span {(p : A)} ^ (n + 1)) : RingHom.id A a = 0 := by
    simpa [Ideal.span_singleton_pow, pow_succ (p : A), torsion] using mem
  exact ⟨(Ideal.Quotient.lift _ (.id A) vanishes).comp (ghostComponentModPPow n),
    by simp [← map_teichmuller]⟩
open scoped IsMulCommutative in
theorem exists_ringHom_teichmuller {K E : Type*} [Field K] [CharP K p] [PerfectRing K p]
    [Infinite K] [Ring E] (torsion : (p : E) ^ n = 0)
    (f : Kˣ →* E) (one : ∀ s t : Kˣ, (s + t : K) = 1 → (f s + f t - 1) ^ n = 0) :
    ∃ θ : WittVector p K →+* E, ∀ t : Kˣ, θ (teichmuller p t) = f t := by
  let A := Subring.closure (.range f)
  have : IsMulCommutative A := Subring.isMulCommutative_closure <| by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ -
    exact (Commute.all s t).map f
  let g : Kˣ →* A := f.codRestrict _ fun t => Subring.subset_closure ⟨t, rfl⟩
  let π := Ideal.Quotient.mk (.span {(p : A)})
  let q := p ^ n
  have power (a b : A) : π ((a + b) ^ q) = π (a ^ q) + π (b ^ q) := by
    simp [q, π, add_pow_prime_pow_eq (Fact.out : p.Prime) a b n, -map_natCast]
  obtain ⟨φ, units⟩ : ∃ φ : K →+* _, ∀ t : Kˣ, φ t = π (g t ^ q) :=
    (π.toMonoidHom.comp (g ^ q)).exists_ringHom_of_add_eq_one fun s t sum => by
      have nilpotent : (g s + g t - 1) ^ q = 0 := pow_eq_zero_of_le
        (n.lt_pow_self (Fact.out : p.Prime).one_lt).le (Subtype.ext (one s t sum))
      simpa [nilpotent, power, -map_pow] using power (g s + g t - 1) 1
  obtain ⟨ghost, value⟩ := exists_ringHom_teichmuller_mk (A := A) (Subtype.ext torsion)
  let root := (iterateFrobeniusEquiv K p (n + n)).symm
  refine ⟨(A.subtype.comp ghost).comp (map (φ.comp root)), fun t => ?_⟩
  let s : Kˣ := .map root t
  have root_pow : (s ^ q) ^ q = t := by
    rw [← pow_mul, ← pow_add]
    exact Units.ext (root.symm_apply_apply t)
  calc _ = (ghost (teichmuller p (φ s)) : E) := by simp [s]
    _ = g ((s ^ q) ^ q) := by rw [units, value, map_pow g, map_pow g]
    _ = f t := congrArg f root_pow
theorem induction_on_teichmuller {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    {P : WittVector p K → Prop} (multiple : ∀ χ, P (p ^ n * χ))
    (unit : ∀ t : Kˣ, P (teichmuller p t.1)) (add : ∀ χ ψ, P χ → P ψ → P (χ + ψ)) (χ) : P χ := by
  let N : AddSubmonoid (WittVector p K) :=
    { carrier := {χ | P χ}
      zero_mem' := (by simpa using multiple 0), add_mem' := add _ _ }
  have teichmuller_mem (t : K) : teichmuller p t ∈ N := by
    obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t
    · simp
    · exact unit t
  obtain ⟨ψ, eq⟩ := dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff χ n
  rw [eq_add_of_sub_eq eq, pow_succ, mul_assoc]
  exact add _ _ (multiple _) <| N.sum_mem fun (i : ℕ) _ => by
    simpa [mul_comm] using nsmul_mem (teichmuller_mem _) (p ^ i)
end WittVector
end

-- Lib.Valuation.LinearAlgebra.MaxValue
section
section MaxValue
variable {K Γ₀ κ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Fintype κ]
  (v : Valuation K Γ₀)
def maxValue (x : κ → K) : Γ₀ := Finset.univ.sup fun c => v (x c)
theorem le_maxValue (x : κ → K) (c : κ) : v (x c) ≤ maxValue v x :=
  Finset.le_sup (f := fun c => v (x c)) (Finset.mem_univ c)
theorem exists_eq_maxValue [Nonempty κ] (x : κ → K) : ∃ c, v (x c) = maxValue v x := by
  obtain ⟨c, -, eq⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty fun c => v (x c)
  exact ⟨c, eq.symm⟩
theorem maxValue_smul (μ : K) (x : κ → K) : maxValue v (μ • x) = v μ * maxValue v x := by
  simpa [maxValue] using! (Finset.apply_sup_eq_sup_comp_of_linearOrder (v μ * ·) mul_right_mono
    (by simp [bot_eq_zero])).symm
variable {v} {x : κ → K}
theorem maxValue_le_iff {γ : Γ₀} : maxValue v x ≤ γ ↔ ∀ c, v (x c) ≤ γ := by
  simp [maxValue]
theorem maxValue_eq_of_forall_le {o : κ} (largest : ∀ c, v (x c) ≤ v (x o)) :
    maxValue v x = v (x o) :=
  (maxValue_le_iff.2 largest).antisymm (le_maxValue v x o)
@[simp] theorem maxValue_eq_zero_iff : maxValue v x = 0 ↔ x = 0 := by
  rw [← le_zero_iff, maxValue_le_iff]
  simp [funext_iff]
variable (v) in
theorem maxValue_pos (ne : x ≠ 0) : 0 < maxValue v x := by
  simpa [zero_lt_iff] using ne
end MaxValue
namespace Valuation
variable {K : Type} {Γ κ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [Fintype κ]
  {v : Valuation K Γ} {x y z : κ → K} {j : κ}
theorem eq_maxValue_iff (ne : x j ≠ 0) : v (x j) = maxValue v x ↔ ∀ c, v (x c / x j) ≤ 1 := by
  simp [div_le_one₀ (v.pos_iff.2 ne), le_antisymm_iff, le_maxValue, maxValue_le_iff]
variable (v x y) in
def SameReduction : Prop := ∃ μ, ∀ c, v (μ * y c - x c) < maxValue v x
theorem sameReduction_refl (hx : x ≠ 0) : v.SameReduction x x :=
  ⟨1, by simp [maxValue_pos v hx]⟩
theorem SameReduction.of_smul {a b : K} (h : v.SameReduction (a • x) (b • y)) :
    v.SameReduction x y := by
  obtain ⟨μ, close⟩ := h
  refine ⟨a⁻¹ * μ * b, fun c ↦ lt_of_mul_lt_mul_left (a := v a) ?_ zero_le⟩
  have ne : a ≠ 0 := fun zero ↦ (close c).ne_zero (by simp [zero])
  simpa [maxValue_smul, ← map_mul, mul_sub, mul_assoc, ne] using close c
theorem maxValue_eq_of_sub_lt (close : ∀ c, v (y c - x c) < maxValue v x) :
    maxValue v y = maxValue v x := by
  have le : maxValue v y ≤ maxValue v x := maxValue_le_iff.2 fun c ↦ by
    simpa using v.map_add_le (close c).le (le_maxValue v x c)
  refine le.eq_of_not_lt fun lt ↦ ((Finset.sup_lt_iff lt.bot_lt).2 fun c _ ↦ ?_).false
  simpa using v.map_sub_lt ((le_maxValue v y c).trans_lt lt) (close c)
theorem SameReduction.eq_maxValue (h : v.SameReduction x y) (hx : v (x j) = maxValue v x) :
    v (y j) = maxValue v y := by
  obtain ⟨μ, close⟩ := h
  have ne : μ ≠ 0 := fun zero ↦ by simpa [zero, hx] using close j
  have entry : v (μ * y j) = maxValue v x := (v.map_eq_of_sub_lt (hx ▸ close j)).trans hx
  have size : maxValue v (μ • y) = maxValue v x := maxValue_eq_of_sub_lt close
  simpa [maxValue_smul, ne] using entry.trans size.symm
theorem SameReduction.trans_left (hy : v.SameReduction x y) (hz : v.SameReduction x z) :
    v.SameReduction y z := by
  obtain ⟨⟨μ, hy⟩, ν, hz⟩ := And.intro hy hz
  have size : maxValue v (μ • y) = maxValue v x := maxValue_eq_of_sub_lt hy
  exact .of_smul (a := μ) (b := ν) ⟨1, fun c ↦ by simpa [size] using v.map_sub_lt (hz c) (hy c)⟩
variable [Nonempty κ]
theorem sameReduction_iff_minor_lt :
    v.SameReduction x y ↔ ∀ c d, v (x c * y d - x d * y c) < maxValue v x * maxValue v y := by
  obtain ⟨j, hy⟩ := exists_eq_maxValue v y
  refine ⟨fun ⟨μ, close⟩ c d ↦ ?_, fun small ↦ ⟨x j / y j, fun c ↦ ?_⟩⟩
  ·
    have size : maxValue v (μ • y) = maxValue v x := maxValue_eq_of_sub_lt close
    have ne : y ≠ 0 := fun zero ↦ (close c).ne_zero (by simp [← size, zero])
    have term (c d) : v ((μ * y c - x c) * y d) < maxValue v x * maxValue v y := by
      grw [map_mul, le_maxValue v y]
      exact mul_lt_mul_of_pos_right (close c) (maxValue_pos v ne)
    simpa [sub_mul, mul_right_comm μ (y c)] using v.map_sub_lt (term d c) (term c d)
  ·
    have ne : y j ≠ 0 := fun zero ↦ by simpa [← hy, zero] using small j j
    simpa [← hy, div_mul_eq_mul_div, div_sub' ne, div_lt_iff₀, zero_lt_iff, ne, mul_comm (y j)]
      using small j c
theorem sameReduction_of_inertial (g : K →+* K) (inertial : ∀ a, v a ≤ 1 → v (g a - a) < 1)
    (hx : x ≠ 0) (conj : Proportional y (g ∘ x)) : v.SameReduction x y := by
  obtain ⟨μ, -, conj : g ∘ x = μ • y⟩ := conj
  obtain ⟨j, largest⟩ := exists_eq_maxValue v x
  have ne : x j ≠ 0 := v.pos_iff.1 ((maxValue_pos v hx).trans_eq largest.symm)
  have close (c) : v (g (x c / x j) - x c / x j) < 1 :=
    inertial _ ((eq_maxValue_iff ne).1 largest c)
  have same : v.SameReduction ((x j)⁻¹ • x) (g ∘ x) := by
    use (g (x j))⁻¹
    simpa [maxValue_smul, ← largest, ne, div_eq_inv_mul] using close
  exact .of_smul (conj ▸ same)
end Valuation
end

-- Lib.GeometryOfNumbers.ReducedBasis
section
open Module Submodule
open Matrix in
theorem Matrix.toLinearMap₂'_int_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (x y : ι → ℤ) : Q.toLinearMap₂' ℤ x y = (↑) ∘ x ⬝ᵥ Q *ᵥ (↑) ∘ y := by
  simp [toLinearMap₂'_apply, dotProduct, mulVec, Finset.mul_sum, mul_comm (Q _ _)]
namespace LinearMap
variable {A : Type*} [AddCommGroup A] (B : A →ₗ[ℤ] A →ₗ[ℤ] ℝ) (symm : ∀ a b, B a b = B b a)
  {ε : ℝ} (pos : 0 < ε) (long : ∀ a ≠ 0, ε ≤ B a a)
include symm pos long
theorem exists_ne_zero_abs_apply_le [Nontrivial A] : ∃ v ≠ 0, ∀ z, |B v z| ≤ B z z := by
  let values := (fun a ↦ B a a) '' {0}ᶜ
  obtain ⟨_, ⟨v, ne, rfl⟩, short⟩ : ∃ b ∈ values, b < sInf values + ε :=
    Real.lt_sInf_add_pos (.image _ (Set.nonempty_compl.2 (by simp))) pos
  have le (z) : B v z ≤ B z z := le_of_not_gt fun lt ↦ by
    have z_long : sInf values ≤ B z z :=
      csInf_le ⟨ε, Set.forall_mem_image.2 long⟩ ⟨z, by grind, rfl⟩
    have rest_long : ε ≤ B (v - z) (v - z) := long _ (by grind)
    simp only [map_sub, LinearMap.sub_apply, symm z v] at rest_long
    linarith
  exact ⟨v, ne, fun z ↦ abs_le'.2 ⟨le z, by simpa using le (-z)⟩⟩
omit symm in
theorem isTorsionFree_of_le_apply_self : IsTorsionFree ℤ A := by
  have injective : Function.Injective B := (injective_iff_map_eq_zero B).2 fun a eq ↦ by
    by_contra ne
    have positive : 0 < B a a := pos.trans_le (long a ne)
    simp [eq] at positive
  exact injective.moduleIsTorsionFree B B.map_smul
theorem exists_basis_apply_le [Module.Finite ℤ A] {n : ℕ} (rank : finrank ℤ A = n) :
    ∃ b : Basis (Fin n) ℤ A, ∀ i z, B (b i) z ≤ n * B z z := by
  induction n generalizing A ε with have := B.isTorsionFree_of_le_apply_self pos long
  | zero => exact ⟨finBasisOfFinrankEq ℤ A rank, nofun⟩
  | succ n ih =>
  have := nontrivial_of_finrank_eq_succ rank
  obtain ⟨v, ne, voronoi⟩ := B.exists_ne_zero_abs_apply_le symm pos long
  have v_pos : 0 < B v v := pos.trans_le (long v ne)
  let π := (ℤ ∙ v).mkQ
  let s (a) := B v a / B v v
  let projected := B - (B v).smulRight ((B v v)⁻¹ • B v)
  let P := projected.liftQ₂ (ℤ ∙ v) (ℤ ∙ v) (by simp [projected, v_pos.ne'])
    (by simp [projected, LinearMap.ext_iff, symm _ v, v_pos.ne'])
  have P_eq (a z) : P (π a) (π z) = B a z - s a * B v z := by simp [P, projected, π, s, field]
  have lift (c) : ∃ a, π a = c ∧ |s a| ≤ 1 / 2 := by
    obtain ⟨a, rfl⟩ := mkQ_surjective _ c
    refine ⟨a - round (s a) • v, (Submodule.Quotient.eq _).2 (by simp [smul_mem]), ?_⟩
    simpa [s, sub_div, v_pos.ne'] using abs_sub_round (s a)
  choose lift lift_eq s_le using lift
  have le_P (c z) : B (lift c) z ≤ P c (π z) + 1 / 2 * B z z := by
    have half : s (lift c) * B v z ≤ 1 / 2 * B z z := by
      grw [le_abs_self (_ * _), abs_mul, s_le, voronoi]
    linarith [lift_eq c ▸ P_eq (lift c) z]
  have P_long (c) (ne : c ≠ 0) : ε / 2 ≤ P c c := by
    grind [le_P c (lift c), long _ (ne_zero_of_map ((lift_eq c).trans_ne ne))]
  have P_symm (c d) : P c d = P d c := by
    rw [← lift_eq c, ← lift_eq d, P_eq, P_eq, symm]
    ring
  have line : finrank ℤ (ℤ ∙ v) = 1 := by
    simp [← (LinearEquiv.toSpanNonzeroSingleton ℤ A v ne).finrank_eq]
  obtain ⟨b, reduced⟩ :=
    ih P P_symm (half_pos pos) P_long (by linarith [(ℤ ∙ v).finrank_quotient_add_finrank])
  have spans : ⊤ ≤ span ℤ (.range (Matrix.vecCons v (lift ∘ b))) := by
    rw [Matrix.range_cons, span_union, top_le_iff, ← map_mkQ_eq_top, map_span, ← Set.range_comp]
    simp [Function.comp_def, π, lift_eq, -mkQ_apply]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank _ spans (by simp [rank]), fun i z ↦ ?_⟩
  have nonneg : 0 ≤ B z z := (abs_nonneg _).trans (voronoi z)
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  cases i using Fin.cases with
  | zero => exact (le_of_abs_le (voronoi z)).trans (le_mul_of_one_le_left nonneg (by simp))
  | succ i =>
    have shorter : P (π z) (π z) ≤ B z z := by
      rw [P_eq, sub_le_self_iff, div_mul_eq_mul_div, ← sq]
      positivity
    calc B (lift (b i)) z ≤ n * B z z + 1 / 2 * B z z := by grw [le_P, reduced, shorter]
      _ ≤ (n + 1 : ℕ) * B z z := by grind
end LinearMap
end

-- Lib.Lie.Root.ChevalleyGenerators
section
open Matrix Module LieModule LieSubalgebra
namespace LieAlgebra.Basis
variable {K L ι : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι] [LieRing L]
  [LieAlgebra K L] [FiniteDimensional K L] {H : LieSubalgebra K L} (b : Basis ι H)
omit [IsAlgClosed K] [FiniteDimensional K L] in
theorem mem_cartan_of_lie_eq_smul {h : H} (two : ∀ i, b.baseSupp i h = 2) {μ : K}
    (small : μ ∈ ({0, 1} : Set K)) {x : L} (eigen : ⁅h, x⁆ = μ • x) : x ∈ H := by
  have := b.isLieAbelian_cartan
  let E (S : Set K) := ⨆ μ ∈ S, genWeightSpaceOf L μ h
  have weight {χ : H → K} {S} (mem : χ h ∈ S) : rootSpace H χ ≤ E S :=
    le_iSup₂_of_le _ mem (genWeightSpace_le_genWeightSpaceOf L h χ)
  have roots : b.borelLower ⊔ b.borelUpper ≤ E {0, 1}ᶜ := by
    grw [borelLower_le_biSup, borelUpper_le_biSup]
    refine sup_le ?_ ?_ <;>
    · refine iSup₂_le fun n ne ↦ weight ?_
      have height : ∑ i, n i ≠ 0 := by simpa [funext_iff] using ne
      simp [two, ← Finset.sum_mul]
      norm_cast
      omega
  have top : H.toLieSubmodule ⊔ (b.borelLower ⊔ b.borelUpper) = ⊤ := by
    simpa [sup_assoc] using b.iSup_cartan_borelLower_borelUpper_eq_top
  have disjoint : Disjoint (E {0, 1}) (E {0, 1}ᶜ) :=
    (iSupIndep_genWeightSpaceOf K H L h).disjoint_biSup_biSup disjoint_compl_right
  have cartan : H.toLieSubmodule = E {0, 1} :=
    eq_of_le_of_inf_le_of_le_sup (b.cartan_eq.trans_le (weight (by simp)))
      (disjoint.le_bot.trans bot_le) (by grw [← roots, top, ← le_top])
  exact cartan.ge <| le_biSup (genWeightSpaceOf L · h) small <|
    (mem_genWeightSpaceOf ..).2 ⟨1, by simp [eigen]⟩
include b in
theorem eq_bot_of_disjoint_cartan {I : LieIdeal K L}
    (disjoint : Disjoint H.toSubmodule I.toSubmodule) : I = ⊥ := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ι → K, b.A.map (↑) *ᵥ c = 2 := mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 (by simpa [← Int.cast_det] using b.nondegen.det_ne_zero)) 2
  let h : H := ∑ i, c i • b.h' i
  have two (i) : b.baseSupp i h = 2 := by simpa [h, mulVec, dotProduct, mul_comm] using congr($hc i)
  have zero {x : I} {μ : K} (small : μ ∈ ({0, 1} : Set K)) (eigen : ⁅h.1, x⁆ = μ • x) : x = 0 :=
    Subtype.ext (disjoint.le_bot ⟨b.mem_cartan_of_lie_eq_smul two small congr($eigen.1), x.2⟩)
  by_contra ne
  have := (LieSubmodule.nontrivial_iff_ne_bot ..).2 ne
  obtain ⟨y, y_ne⟩ := exists_ne (0 : I)
  have bracket (j) : ⁅∑ i, b.e i, b.f j⁆ = b.h j := by
    rw [sum_lie, Fintype.sum_eq_single j (b.lie_e_f_ne · j), (b.sl2 j).lie_e_f]
  have raise (i) : ⁅h.1, b.e i⁆ = 2 • b.e i := by
    simpa [two, two_smul] using (b.baseSupp_apply_smul_e i h).symm
  have lower (i) : ⁅h.1, b.f i⁆ = -(2 • b.f i) := by
    simpa [two, two_smul] using (have eqStep1 := b.baseSupp_apply_smul_f i h; congr(-($eqStep1))).symm
  have triple : IsSl2Triple h.1 (∑ i, b.e i) (∑ i, c i • b.f i) :=
    { h_ne_zero eq := y_ne (zero (.inl rfl) (by simp [eq]))
      lie_e_f := by simp [lie_sum, bracket, h, h']
      lie_h_e_nsmul := by simp only [lie_sum, raise, Finset.smul_sum]
      lie_h_f_nsmul := by simp [lie_sum, lower, Finset.smul_sum, smul_comm 2] }
  obtain ⟨μ, x, -, primitive⟩ := triple.exists_hasPrimitiveVectorWith (R := K) (M := I)
  obtain ⟨n, rfl⟩ := primitive.exists_nat
  refine primitive.pow_toEnd_f_ne_zero_of_eq_nat rfl (n.div_le_self 2)
    (zero ?_ (primitive.lie_h_pow_toEnd_f _))
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd' <;> simp [Nat.mul_add_div]
theorem exists_lieHom_of_chevalley_relations {M : Type*} [LieRing M] [LieAlgebra K M]
    [FiniteDimensional K M] (h e f : ι → M)
    (lie_e_f : ∀ i, ⁅e i, f i⁆ = h i) (lie_e_f_ne : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0)
    (lie_h_e : ∀ i j, ⁅h j, e i⁆ = b.A i j • e i)
    (lie_h_f : ∀ i j, ⁅h j, f i⁆ = -b.A i j • f i) :
    ∃ ρ : L →ₗ⁅K⁆ M, ∀ i, ρ (b.h i) = h i ∧ ρ (b.e i) = e i ∧ ρ (b.f i) = f i := by
  have : HasUniqueDiv L := .of_isTorsionFree K L
  let s := Set.range (Function.prod b.e e) ∪ Set.range (Function.prod b.f f)
  let D := lieSpan K (L × M) s
  let p : D →ₗ⁅K⁆ L := (LieHom.fst ..).comp D.incl
  let q : D →ₗ⁅K⁆ M := (LieHom.snd ..).comp D.incl
  have ext {x y : D} (left : p x = p y) (right : q x = q y) : x = y :=
    Subtype.ext (Prod.ext left right)
  let e' (i : ι) : D := ⟨_, subset_lieSpan (.inl ⟨i, rfl⟩)⟩
  let f' (i : ι) : D := ⟨_, subset_lieSpan (.inr ⟨i, rfl⟩)⟩
  let h' (i : ι) : D := ⟨(b.h i, h i), by
    simpa [e', f', ← (b.sl2 i).lie_e_f, ← lie_e_f] using! D.lie_mem (e' i).2 (f' i).2⟩
  have bracket (i) : ⁅e' i, f' i⁆ = h' i := ext (b.sl2 i).lie_e_f (lie_e_f i)
  have raise (i j) : ⁅h' j, e' i⁆ = b.A i j • e' i := ext (b.lie_h_e i j) (lie_h_e i j)
  have lower (i j) : ⁅h' j, f' i⁆ = -b.A i j • f' i := ext (b.lie_h_f i j) (lie_h_f i j)
  have linInd : LinearIndependent K h' := .of_comp p.toLinearMap b.linInd
  let d : Basis ι (lieSpan K D (Set.range h')) :=
    { A := b.A, nondegen := b.nondegen, e := e', f := f', h := h', linInd
      cartan_eq_lieSpan := rfl
      span_ef := by
        convert lieSpan_lieSpan_coe_preimage (R := K) (s := s)
        ext x
        simp [Subtype.ext_iff, s, e', f']
      sl2 i := ⟨linInd.ne_zero i, bracket i, by simp [raise, two_smul], by simp [lower, two_smul]⟩
      lie_h_h i j := by simp [← bracket j, leibniz_lie (h' i), raise, lower]
      lie_h_e := raise
      lie_h_f := lower
      lie_e_f_ne i j ne := ext (b.lie_e_f_ne i j ne) (lie_e_f_ne i j ne) }
  have onto : p.range = ⊤ := top_unique <| b.span_ef.ge.trans <| lieSpan_le.2 <|
    Set.union_subset (Set.range_comp_subset_range e' p) (Set.range_comp_subset_range f' p)
  have injective : p.ker = ⊥ := d.eq_bot_of_disjoint_cartan <|
    d.coe_cartan_eq_span ▸ Submodule.range_ker_disjoint (f := p.toLinearMap) b.linInd
  let π : D ≃ₗ⁅K⁆ L := .ofBijective p ⟨p.ker_eq_bot.1 injective, p.range_eq_top.1 onto⟩
  have value (x : D) : q (π.symm (p x)) = q x := congrArg q (π.symm_apply_apply x)
  exact ⟨q.comp π.symm.toLieHom, fun i ↦ ⟨value (h' i), value (e' i), value (f' i)⟩⟩
end LieAlgebra.Basis
end

-- Lib.Group.PermutationIndex
section
open Function
namespace Equiv.Perm
variable {α : Type*} [Fintype α] [DecidableEq α]
theorem ncard_range_add_sum_cycleType_le {π : Perm α} {β : Type*} {f : α → β}
    (hf : ∀ a, f (π a) = f a) :
    (Set.range f).ncard + (π.cycleType.map (· - 1)).sum ≤ Fintype.card α := by
  obtain ⟨point⟩ := Basis.nonempty π
  let chosen : fixedPoints π ⊕ π.cycleFactorsFinset → α := Sum.elim (↑) point
  have subset : Set.range f ⊆ Set.range (f ∘ chosen) := by
    rintro _ ⟨a, rfl⟩
    obtain fixed | ⟨c, -, k, rfl⟩ := point.mem_fixedPoints_or_exists_zpow_eq a
    · exact ⟨.inl ⟨a, fixed⟩, rfl⟩
    · obtain ⟨k, hk⟩ := (show π.SameCycle (point c) _ from ⟨k, rfl⟩).exists_nat_pow_eq
      exact ⟨.inr c, hk ▸ congrFun (iterate_invariant (funext hf) k).symm _⟩
  have values : (Set.range f).ncard ≤ Fintype.card (fixedPoints π) + π.cycleType.card := by
    simpa [cycleType_def] using (Set.ncard_le_ncard subset).trans (Finite.card_range_le _)
  have index : (π.cycleType.map (· - 1)).sum + π.cycleType.card = π.cycleType.sum := by
    simpa using congrArg Multiset.sum <| Multiset.map_congr rfl fun k (hk : k ∈ π.cycleType) ↦
      Nat.sub_add_cancel (one_lt_of_mem_cycleType hk).le
  grind [π.card_fixedPoints, π.sum_cycleType_le]
theorem sum_cycleType_sub_one_eq_zero {π : Perm α} : (π.cycleType.map (· - 1)).sum = 0 ↔ π = 1 := by
  rw [Multiset.sum_eq_zero_iff, Multiset.forall_mem_map_iff, ← cycleType_eq_zero,
    Multiset.eq_zero_iff_forall_notMem]
  exact forall₂_congr fun k hk ↦
    iff_false_intro (Nat.sub_ne_zero_of_lt (one_lt_of_mem_cycleType hk))
end Equiv.Perm
end

-- Lib.LaurentSeries.Basic
section
open HahnSeries (single)
open scoped LaurentSeries PowerSeries
noncomputable section
namespace LaurentSeries
variable {R S F : Type*} [CommRing R] [CommRing S] [Field F]
theorem algebraMap_eq_hahnSeriesC [Algebra R S] (a : R) :
    algebraMap R S⸨X⸩ a = .C (algebraMap R S a) := by
  simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
theorem smul_eq_algebraMap_mul (a : R) (f : R⸨X⸩) : a • f = algebraMap R R⸨X⸩ a * f := by
  simp [algebraMap_eq_hahnSeriesC]
instance : SMulCommClass R R⸨X⸩ R⸨X⸩ where
  smul_comm a f g := by simp only [smul_eq_algebraMap_mul a, smul_eq_mul, mul_left_comm]
instance isScalarTower_algebra_of_tower {T : Type*} [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] : @IsScalarTower R S T⸨X⸩ _ Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq fun a ↦ by
    simp [algebraMap_eq_hahnSeriesC, IsScalarTower.algebraMap_apply R S T]
theorem le_orderTop_iff {n : ℤ} {y : R⸨X⸩} : n ≤ y.orderTop ↔ ∀ m < n, y.coeff m = 0 :=
  HahnSeries.le_orderTop_iff_forall.trans (by simp)
theorem hasSum_coeff_mul [TopologicalSpace R] (f g : R⸨X⸩) (m : ℤ) :
    HasSum (fun k ↦ f.coeff k * g.coeff (m - k)) ((f * g).coeff m) := by
  rw [HahnSeries.coeff_mul, ← Finset.sum_preimage (fun k ↦ (k, m - k)) _
    (Set.injOn_of_injective fun _ _ ↦ congrArg Prod.fst) _ (by simp; grind)]
  exact hasSum_sum_of_ne_finset_zero fun k _ ↦ by by_cases f.coeff k = 0 <;> simp_all
theorem exists_eq_single_mul_coe {f : R⸨X⸩} {m : ℤ} (hf : m ≤ f.orderTop) :
    ∃ g : R⟦X⟧, f = single m 1 * (g : R⸨X⸩) := by
  refine ⟨.mk fun n ↦ f.coeff (n + m), ?_⟩
  ext n
  simp only [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, PowerSeries.coeff_mk]
  grind [le_orderTop_iff]
theorem exists_eq_coe {f : R⸨X⸩} (hf : 0 ≤ f.orderTop) : ∃ g : R⟦X⟧, f = g := by
  simpa using exists_eq_single_mul_coe (m := 0) hf
theorem valuation_eq_exp_neg_order {f : F⸨X⸩} (hf : f ≠ 0) :
    Valued.v f = WithZero.exp (-f.order) := by
  refine eq_of_forall_ge_iff (WithZero.expRecOn · (by simp [hf]) fun m ↦ ?_)
  simp [valuation_le_iff_coeff_lt_log_eq_zero, ← HahnSeries.le_order_iff_forall hf, neg_le]
def mapRingHom (e : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := f.map e
  map_one' := HahnSeries.map_one e.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul e.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero e.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add e.toAddMonoidHom
@[simp]
theorem coeff_mapRingHom (e : R →+* S) (f : R⸨X⸩) (n : ℤ) :
    (mapRingHom e f).coeff n = e (f.coeff n) := rfl
@[simp]
theorem mapRingHom_single (e : R →+* S) (n : ℤ) (a : R) :
    mapRingHom e (single n a) = single n (e a) :=
  HahnSeries.map_single e.toAddMonoidHom.toZeroHom
theorem mapRingHom_algebraMap (e : R →+* S) (a : R) :
    mapRingHom e (algebraMap R R⸨X⸩ a) = algebraMap S S⸨X⸩ (e a) := by
  simp [algebraMap_eq_hahnSeriesC, HahnSeries.C_apply]
theorem mapRingHom_injective {e : R →+* S} (he : Function.Injective e) :
    Function.Injective (mapRingHom e) :=
  fun _ _ eq ↦ HahnSeries.ext (funext fun n ↦ he congr(($eq).coeff n))
theorem exists_mapRingHom_eq {e : R →+* S} {f : S⸨X⸩} (coeff_mem : ∀ n, f.coeff n ∈ e.range) :
    ∃ g : R⸨X⸩, mapRingHom e g = f := by
  choose c hc using coeff_mem
  refine ⟨⟨f.support.indicator c, f.isPWO_support.mono (by simp)⟩, HahnSeries.ext ?_⟩
  ext n
  by_cases hn : n ∈ f.support <;> simp_all
theorem isGreatest_valuation_coeff_mul {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation R Γ} {f g : R⸨X⸩} {a b : Γ} (ha : IsGreatest (.range (v <| f.coeff ·)) a)
    (hb : IsGreatest (.range (v <| g.coeff ·)) b) :
    IsGreatest (.range (v <| (f * g).coeff ·)) (a * b) := by
  simp only [IsGreatest, mem_upperBounds, Set.forall_mem_range] at *
  have upper (n) : v ((f * g).coeff n) ≤ a * b :=
    v.map_sum_le fun p _ ↦ (map_mul ..).trans_le (mul_le_mul' (ha.2 _) (hb.2 _))
  refine ⟨?_, upper⟩
  obtain zero | ne := eq_or_ne (a * b) 0
  · exact ⟨0, by simpa [zero] using upper 0⟩
  have first {y : R⸨X⸩} {c} (ne : c ≠ 0) (le : ∀ k, v (y.coeff k) ≤ c)
      (mem : ∃ i, v (y.coeff i) = c) : ∃ i, v (y.coeff i) = c ∧ ∀ k < i, v (y.coeff k) < c :=
    (Int.exists_least_of_bdd ⟨y.order, fun _ _ ↦ y.order_le_of_coeff_ne_zero (by grind)⟩ mem).imp
      fun _ ↦ .imp_right fun least k lt ↦ (le k).lt_of_ne (mt (least k) lt.not_ge)
  rw [mul_ne_zero_iff] at ne
  obtain ⟨⟨i, rfl, below⟩, j, rfl, below'⟩ := first ne.1 ha.2 ha.1, first ne.2 hb.2 hb.1
  refine ⟨i + j, ?_⟩
  simp only [HahnSeries.coeff_mul, ← map_mul]
  refine v.map_sum_eq_of_lt (j := (i, j)) (by simp; grind) fun p _ ↦ ?_
  rw [map_mul, map_mul]
  obtain lt | lt : p.1 < i ∨ p.2 < j := by grind [Finset.mem_antidiagonal]
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (below _ lt) (hb.2 _) zero_le ne.2.pos
  · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (ha.2 _) (below' _ lt) zero_le ne.1.pos
def twist (σ : R →+* S) (μ : Sˣ) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := ⟨fun n : ℤ ↦ ↑(μ ^ n) * σ (f.coeff n),
    f.isPWO_support.mono fun n ↦ mt (by simp +contextual)⟩
  map_one' := by
    ext
    simp +contextual [HahnSeries.coeff_one, apply_ite σ]
  map_mul' f g := by
    ext n
    let : TopologicalSpace R := ⊥
    let : TopologicalSpace S := ⊥
    have : DiscreteTopology S := ⟨rfl⟩
    refine (((hasSum_coeff_mul f g n).map σ continuous_bot).mul_left _).unique
      ((hasSum_coeff_mul ..).congr_fun fun k ↦ ?_)
    simp [mul_mul_mul_comm _ (σ _), ← Units.val_mul, ← zpow_add]
  map_zero' := by
    ext
    simp
  map_add' f g := by
    ext
    simp [mul_add]
@[simp]
theorem coeff_twist (σ : R →+* S) (μ : Sˣ) (f : R⸨X⸩) (n : ℤ) :
    (twist σ μ f).coeff n = ↑(μ ^ n) * σ (f.coeff n) := rfl
@[simp]
theorem twist_single (σ : R →+* S) (μ : Sˣ) (n : ℤ) (c : R) :
    twist σ μ (single n c) = single n (↑(μ ^ n) * σ c) := by
  ext
  simp +contextual [HahnSeries.coeff_single, apply_ite σ]
abbrev rescale (μ : Rˣ) : R⸨X⸩ →ₐ[R] R⸨X⸩ :=
  ⟨twist (.id R) μ, by simp [algebraMap_eq_hahnSeriesC, HahnSeries.C_apply]⟩
theorem derivative_coe (g : PowerSeries R) :
    derivative R (g : R⸨X⸩) = (g.derivative : PowerSeries R) := by
  ext (n | _ | n) <;> simp [PowerSeries.coeff_coe, PowerSeries.coeff_derivative, mul_comm]
  all_goals grind
open Finset in
theorem hasseDeriv_mul (n : ℕ) (f g : R⸨X⸩) :
    hasseDeriv R n (f * g) = ∑ p ∈ antidiagonal n, hasseDeriv R p.1 f * hasseDeriv R p.2 g := by
  ext l
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have term (p) (hp : p ∈ antidiagonal n) : HasSum (fun k ↦
      (Ring.choose k p.1 * Ring.choose (l + n - k) p.2) • (f.coeff k * g.coeff (l + n - k)))
      ((hasseDeriv R p.1 f * hasseDeriv R p.2 g).coeff l) := by
    obtain rfl := mem_antidiagonal.1 hp
    refine (Equiv.addRight (p.1 : ℤ)).hasSum_iff.1 ((hasSum_coeff_mul ..).congr_fun fun k ↦ ?_)
    simp [smul_smul, mul_comm, add_sub_add_comm, sub_add_eq_add_sub, -zsmul_eq_mul]
  rw [HahnSeries.coeff_sum, hasseDeriv_coeff]
  refine ((hasSum_coeff_mul ..).const_smul _).unique ((hasSum_sum term).congr_fun fun k ↦ ?_)
  rw [← sum_smul, ← Ring.add_choose_eq n (Commute.all ..), add_sub_cancel]
def derivation : Derivation R R⸨X⸩ R⸨X⸩ where
  toFun f := derivative R f
  map_add' := map_add _
  map_smul' a f := by
    rw [Algebra.smul_def, ← smul_eq_algebraMap_mul, map_smul]
    rfl
  map_one_eq_zero' := by
    simp [← HahnSeries.single_zero_one]
  leibniz' f g := by
    simpa [Finset.Nat.antidiagonal_succ, mul_comm g] using hasseDeriv_mul 1 f g
end LaurentSeries
end
end

-- Lib.Modular.Invariant
section
open UpperHalfPlane ModularForm Derivative
open scoped MatrixGroups Manifold Modular
section
namespace Modular
end Modular
open Modular
variable {f : ℍ → ℂ}
theorem Modular.analyticAt_ofComplex (hf : MDiff f) (τ : ℍ) : AnalyticAt ℂ (fun z => f (ofComplex z)) τ :=
  (UpperHalfPlane.mdifferentiable_iff.1 hf).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
theorem MDifferentiable.comp_smul (hf : MDiff f) (γ : SL(2, ℤ)) :
    MDiff fun τ : ℍ => f (γ • τ) :=
  hf.comp (mdifferentiable_smul (g := γ) (by simp))
theorem Modular.levelOne_smul {k : ℤ} (F : ModularForm 𝒮ℒ k) (g : SL(2, ℤ)) (τ : ℍ) :
    F (g • τ) = denom g τ ^ k * F τ :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) F ⟨g, rfl⟩ τ
theorem Modular.discriminant_smul (g : SL(2, ℤ)) (τ : ℍ) :
    discriminant (g • τ) = denom g τ ^ 12 * discriminant τ :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) CuspForm.discriminant ⟨g, rfl⟩ τ
noncomputable def Modular.jInvariant (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ
theorem Modular.jInvariant_mul_discriminant (τ : ℍ) : jInvariant τ * discriminant τ = E₄ τ ^ 3 :=
  div_mul_cancel₀ _ (discriminant_ne_zero τ)
theorem Modular.mdifferentiable_discriminant : MDiff discriminant :=
  CuspFormClass.holo CuspForm.discriminant
theorem Modular.mdifferentiable_jInvariant : MDiff jInvariant :=
  ((ModularFormClass.holo E₄).pow 3).div mdifferentiable_discriminant discriminant_ne_zero
theorem Modular.jInvariant_smul (g : SL(2, ℤ)) (τ : ℍ) : jInvariant (g • τ) = jInvariant τ := by
  rw [jInvariant, jInvariant, levelOne_smul, discriminant_smul, zpow_ofNat, mul_pow, ← pow_mul]
  exact mul_div_mul_left _ _ (pow_ne_zero 12 (denom_ne_zero g τ))
open EisensteinSeries in
theorem Modular.normalizedDeriv_jInvariant (τ : ℍ) :
    normalizedDerivOfComplex jInvariant τ = -(E₄ τ ^ 2 * E₆ τ / discriminant τ) := by
  have j_mul : jInvariant * discriminant = ⇑E₄ ^ 3 := funext jInvariant_mul_discriminant
  have leibniz : D jInvariant τ * discriminant τ + jInvariant τ * (E2 τ * discriminant τ) =
      3 * E₄ τ ^ 2 * (3⁻¹ * (E2 τ * E₄ τ - E₆ τ)) := by
    simpa [j_mul, normalizedDerivOfComplex_pow _ _ (ModularFormClass.holo E₄),
      normalizedDerivOfComplex_discriminant, normalizedDerivOfComplex_E₄] using
      (have eqStep1 := normalizedDerivOfComplex_mul _ _ mdifferentiable_jInvariant
        mdifferentiable_discriminant; congr(($eqStep1) τ)).symm
  rw [← neg_div, eq_div_iff (discriminant_ne_zero τ)]
  linear_combination leibniz - E2 τ * jInvariant_mul_discriminant τ
end
end

-- Lib.Polynomial.Roots.PowerSum
section
open MvPolynomial in
theorem Finset.exists_sum_pow_ne_zero {ι K : Type*} [Field K] [CharZero K] {T : Finset ι}
    {x : ι → K} (ne : ∃ i ∈ T, x i ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ T.card ∧ ∑ i ∈ T, x i ^ m ≠ 0 := by
  classical
  contrapose! ne with sum_eq
  let S := {j ∈ T | x j ≠ 0}
  let value := eval fun j : S ↦ x j
  have power (m) (pos : 0 < m) (le : m ≤ S.card) : value (psum S K m) = 0 := by
    simpa [value, psum, sum_attach S (x · ^ m)] using
      (sum_filter_of_ne (by simp [pos.ne'])).trans (sum_eq m pos (le.trans (card_filter_le ..)))
  have newton : value (S.card * esymm S K S.card) = 0 := by
    rw [mul_esymm_eq_sum, map_mul, map_sum, sum_eq_zero fun a mem ↦ ?_, mul_zero]
    have exponent : a.1 + a.2 = S.card ∧ a.1 < S.card := by simpa using mem
    simp [power a.2 (by lia) (by lia)]
  rw [esymm, univ_eq_attach, ← S.card_attach, powersetCard_self] at newton
  simpa [value, prod_eq_zero_iff, S, and_assoc] using newton
open Polynomial in
theorem Valuation.map_eval_derivative_mul_le {L Γ κ : Type*} [CommRing L] [IsDomain L]
    [LinearOrderedCommGroupWithZero Γ] [Fintype κ] (v : Valuation L Γ) {a f : κ → L} {P : L[X]}
    (a_le : ∀ i, v (a i) ≤ 1) (coeff_le : ∀ k : ℕ, v (P.coeff k) ≤ 1) (distinct : a.Injective)
    (root : ∀ i, P.IsRoot (a i)) {γ : Γ}
    (sums : ∀ k < Fintype.card κ, v (∑ i, a i ^ k * f i) ≤ γ) (i : κ) :
    v (P.derivative.eval (a i) * f i) ≤ γ := by
  classical
  let O := v.integer
  lift a to κ → O using a_le
  obtain ⟨P, rfl⟩ : P ∈ lifts O.subtype :=
    (lifts_iff_coeff_lifts P).2 fun k ↦ ⟨⟨_, coeff_le k⟩, rfl⟩
  replace root (j) : P.IsRoot (a j) := (isRoot_map_iff O.subtype_injective).1 (root j)
  obtain ⟨G, rfl⟩ := dvd_iff_isRoot.2 (root i)
  have others (j) (ne : j ≠ i) : G.eval (a j) = 0 := by
    simpa [sub_eq_zero, distinct.of_comp.ne ne] using root j
  let H := G %ₘ Lagrange.nodal .univ a
  have same (j) : H.eval (a j) = G.eval (a j) :=
    eval₂_modByMonic_eq_self_of_root (Lagrange.eval_nodal_at_node (Finset.mem_univ j))
  have low : H ∈ degreeLT O (Fintype.card κ) := mem_degreeLT.2 <|
    (degree_modByMonic_lt G Lagrange.nodal_monic).trans_eq Lagrange.degree_nodal
  let T := ∑ j, (leval (a j)).smulRight (f j)
  have maps : degreeLT O (Fintype.card κ) ≤ (v.leSubmodule γ).comap T := by
    simpa [degreeLT_eq_span_X_pow, Submodule.span_le, Set.subset_def, T] using! sums
  have value : (G.map O.subtype).eval ↑(a i) = G.eval (a i) := eval_map_apply ..
  calc _ = v (T H) := by
        simp +contextual [T, value, same, others, Fintype.sum_eq_single i, Subring.smul_def]
    _ ≤ γ := maps low
end

-- Definitions.Variety.GenericPoint
section
namespace FunctionField
open MvPolynomial NumberField IsDedekindDomain
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {ι ρ : Type*}
variable (k) in
def IsProjectiveSpecialization (x : ι → K) {F : Type*} [Field F] [Algebra k F] (y : ι → F) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial ι k) (e : ℕ), G.IsHomogeneous e → aeval x G = 0 → aeval y G = 0
def commonZeroValuations {R : Type*} [CommRing R] [Algebra R K] (x : ι → K)
    (B : ρ → MvPolynomial ι R) (e : ρ → ℕ) : Set (ValuationSubring K) :=
  {O | ∀ j, ∃ b, O.valuation (aeval x (B j)) < O.valuation (x b) ^ e j}
noncomputable def boundaryPrimeSum {R F : Type*} [CommRing R] [Field F] [NumberField F]
    [Algebra R F] (y : ι → F) (B : ρ → MvPolynomial ι R) (e : ρ → ℕ) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : (v.valuation F).valuationSubring ∈ commonZeroValuations y B e),
      Real.log (Ideal.absNorm v.asIdeal)
end FunctionField
end

-- Lib.NumberField.Ideal.Generators
section
open Module Finset IsDedekindDomain
namespace NumberField
variable {F : Type*} [Field F] [NumberField F] {l : ℕ}
theorem exists_label_injOn_primesOver (hl : finrank ℚ F ≤ 2 ^ l) (p : Ideal ℤ)
    (prime : p.IsPrime) :
    ∃ label : Ideal (𝓞 F) → Finset (Fin l), Set.InjOn label (p.primesOver (𝓞 F)) := by
  have := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 F) p).fintype
  have card_le := calc Fintype.card (p.primesOver (𝓞 F))
    _ ≤ ∑ q : p.primesOver (𝓞 F), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
        rw [Fintype.card_eq_sum_ones]
        exact sum_le_sum fun q _ => mul_pos (Ideal.ramificationIdx_pos ..) (Ideal.inertiaDeg_pos ..)
    _ ≤ 2 ^ l := by rwa [Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]
  obtain ⟨f⟩ : Nonempty (p.primesOver (𝓞 F) ↪ Finset (Fin l)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_finset, Fintype.card_fin])
  exact Set.exists_injOn_iff_injective.2 ⟨f, f.injective⟩
variable (hl : finrank ℚ F ≤ 2 ^ l) {I : Ideal (𝓞 F)} (hI : I ≠ 0)
include hl hI
theorem exists_generators_mod_radical : ∃ g : Fin (l + 1) → 𝓞 F,
    ∀ x, ∃ r ∈ Algebra.adjoin ℤ (Set.range g), x - r ∈ I.radical := by
  let S := I.minimalPrimes
  have : Finite S := I.finite_minimalPrimes_of_isNoetherianRing
  have (v : S) : v.1.IsMaximal := v.2.isPrime.isMaximal (ne_bot_of_le_ne_bot hI v.2.le)
  let _ (v : S) := Ideal.Quotient.field v.1
  choose θ primitive using fun v : S => IsCyclic.exists_monoid_generator (α := (𝓞 F ⧸ v.1)ˣ)
  choose! labels injective using exists_label_injOn_primesOver hl
  let label (v : S) := labels (v.1.under ℤ) v
  choose g hg using fun j : Fin (l + 1) => Ideal.pi_quotient_surjective
    (fun v w ne => Ideal.isCoprime_of_isMaximal (Subtype.coe_ne_coe.2 ne))
    fun v : S => j.cases (θ v) fun j => if j ∈ label v then 0 else 1
  have bit_iff (v : S) (j : Fin l) : j ∈ label v ↔ g j.succ ∈ v.1 := by
    simp [← Ideal.Quotient.eq_zero_iff_mem, hg]
  let R := Algebra.adjoin ℤ (Set.range g)
  have g_mem (j) : g j ∈ R := Algebra.subset_adjoin (by simp)
  have : Algebra.IsIntegral R (𝓞 F) := .tower_top ℤ
  have coprime (v w : S) (ne : v ≠ w) : IsCoprime (v.1.under R) (w.1.under R) := by
    refine Ideal.isCoprime_of_isMaximal fun eq => ne (Subtype.ext ?_)
    have under_eq : v.1.under ℤ = w.1.under ℤ := by
      simpa only [Ideal.under_under] using congr(Ideal.under ℤ $eq)
    have label_eq : label v = label w := Finset.ext fun j => by
      rw [bit_iff, bit_iff]
      exact SetLike.ext_iff.1 eq ⟨g j.succ, g_mem _⟩
    exact injective _ (w.2.isPrime.under ℤ _) ⟨v.2.isPrime, ⟨under_eq.symm⟩⟩ ⟨w.2.isPrime, ⟨rfl⟩⟩
      (by simpa only [label, under_eq] using label_eq)
  refine ⟨g, fun x => ?_⟩
  have onto (v : S) : ∃ r : R, x - r ∈ v.1 := by
    by_cases hx : x ∈ v.1
    · exact ⟨0, by simpa⟩
    obtain ⟨n, hn⟩ := primitive v (.mk0 _ (mt Ideal.Quotient.eq_zero_iff_mem.1 hx))
    refine ⟨⟨g 0, g_mem 0⟩ ^ n, Ideal.Quotient.eq.1 ?_⟩
    simpa [hg] using congrArg Units.val hn.symm
  choose r hr using onto
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : R, ∀ v, r₀ - r v ∈ v.1.under R :=
    Ideal.exists_forall_sub_mem_ideal coprime r
  refine ⟨r₀, r₀.2, I.sInf_minimalPrimes.le (Ideal.mem_sInf.2 fun v hv => ?_)⟩
  simpa using sub_mem (hr ⟨v, hv⟩) (hr₀ ⟨v, hv⟩)
theorem exists_generators_mod_ideal :
    ∃ g : Fin (l + 2) → 𝓞 F, ∀ x, ∃ r ∈ Algebra.adjoin ℤ (Set.range g), x - r ∈ I := by
  obtain ⟨g, onto⟩ := exists_generators_mod_radical hl hI
  obtain ⟨ϖ, radical_eq⟩ : ∃ ϖ, I ⊔ Ideal.span {ϖ} = I.radical :=
    exists_sup_span_eq Ideal.le_radical hI
  refine ⟨Fin.cons ϖ g, fun x => ?_⟩
  set R := Algebra.adjoin ℤ (Set.range (Fin.cons ϖ g))
  have ϖ_mem : ϖ ∈ R := Algebra.subset_adjoin (by simp)
  have expand (k : ℕ) : ∃ r ∈ R, ∃ y, x - r - y * ϖ ^ k ∈ I := by
    induction k with
    | zero => exact ⟨0, zero_mem R, x, by simp⟩
    | succ k ih =>
      obtain ⟨r, hr, y, rest⟩ := ih
      obtain ⟨s, hs, near⟩ := onto y
      obtain ⟨y', z, hz, digit⟩ : ∃ y', ∃ z ∈ I, y' * ϖ + z = y - s := by
        rwa [← Ideal.mem_span_singleton_sup, sup_comm, radical_eq]
      have s_mem : s ∈ R := Algebra.adjoin_mono (by simp) hs
      refine ⟨r + s * ϖ ^ k, add_mem hr (mul_mem s_mem (pow_mem ϖ_mem k)), y', ?_⟩
      convert add_mem rest (I.mul_mem_left (ϖ ^ k) hz) using 1
      linear_combination -ϖ ^ k * digit
  obtain ⟨k, nilpotent⟩ : ϖ ∈ I.radical :=
    radical_eq.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self ϖ))
  obtain ⟨r, hr, y, rest⟩ := expand k
  exact ⟨r, hr, by simpa using add_mem rest (I.mul_mem_left y nilpotent)⟩
end NumberField
end

-- Lib.LinearAlgebra.Determinant.Block
section
open Matrix
variable {R : Type*} [CommRing R]
theorem Matrix.det_of_cons_smul_add_vecMul {N : ℕ} (x : Fin (N + 1) → R)
    (M : Fin (N + 1) → Fin N → R) (a : R) (b : Fin N → R) (A : Matrix (Fin N) (Fin N) R) :
    (of fun i => Fin.cons (x i * a) (x i • b + M i ᵥ* A) : Matrix _ (Fin (N + 1)) R).det =
      (of fun i => Fin.cons (x i) (M i) : Matrix _ (Fin (N + 1)) R).det * (a * A.det) := by
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
    of (Fin.cons (Fin.cons a b) fun q => Fin.cons 0 (A q))
  have det_B : B.det = a * A.det := by
    have minor : B.submatrix Fin.succ Fin.succ = A := rfl
    simp [det_succ_column_zero, Fin.sum_univ_succ, minor, show B 0 0 = a from rfl,
      show ∀ q : Fin N, B q.succ 0 = 0 from fun _ => rfl]
  rw [← det_B, ← det_mul]
  congr 1
  ext i p
  cases p using Fin.cases <;> simp [B, Matrix.mul_apply, Fin.sum_univ_succ, vecMul, dotProduct]
end

-- Lib.Analysis.Integral.Tonelli
section
open scoped ENNReal
theorem MeasureTheory.lintegral_fin_prod {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {n : ℕ} {f : Fin n → α → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂.pi (fun _ ↦ μ) = ∏ i, ∫⁻ a, f i a ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (measurePreserving_piFinSuccAbove _ 0).symm.lintegral_comp (by fun_prop),
      Fin.prod_univ_succ, ← ih (hf ·.succ),
      ← lintegral_prod_mul (hf 0).aemeasurable (Measurable.aemeasurable (by fun_prop))]
    simp [Fin.prod_univ_succ]
open MeasureTheory in
theorem ENNReal.tsum_pi_prod {ι α : Type*} [Fintype ι] [Countable α] (g : ι → α → ℝ≥0∞) :
    ∑' b : ι → α, ∏ l, g l (b l) = ∏ l, ∑' a, g l a := by
  let e := (Fintype.equivFin ι).symm
  let _ : MeasurableSpace α := ⊤
  rw [← (e.arrowCongr (.refl α)).tsum_eq]
  simpa [lintegral_countable', ← e.prod_comp] using
    lintegral_fin_prod .count (f := fun i ↦ g (e i)) fun _ ↦ .of_discrete
open Real
open ENNReal (ofReal)
theorem HasSum.tsum_ofReal_eq {σ : Type*} {f : σ → ℝ} {S : ℝ} (series : HasSum f S)
    (nonneg : ∀ n, 0 ≤ f n) : ∑' n, ofReal (f n) = ofReal S := by
  rw [← ENNReal.ofReal_tsum_of_nonneg nonneg series.summable, series.tsum_eq]
theorem Real.one_sub_exp_neg_div_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 - exp (-a)) / (1 - exp (-b)) ≤ a / b * exp (max (b - a) 0) := by
  have slope {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (le : x ≤ y) :
      (exp x - 1) / x ≤ (exp y - 1) / y := by
    simpa using convexOn_exp.secant_mono (a := 0) trivial trivial trivial hx hy le
  rw [div_le_iff₀ (by simpa)]
  obtain le | le := le_total a b
  · simpa [le, exp_neg, exp_sub, field, sub_mul, mul_comm b] using slope ha.ne' hb.ne' le
  · have reflected := slope (x := -a) (y := -b) (by grind) (by grind) (neg_le_neg le)
    simp [le, field] at reflected ⊢
    linarith
noncomputable def geometricProb (t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (1 - ofReal (exp (-t))) * ofReal (exp (-t)) ^ n
section One
variable {t k : ℝ} (ht : 0 < t)
include ht
theorem tsum_ite_geometricProb_eq (n : ℕ) :
    ∑' s, (if n ≤ s then geometricProb t s else 0) = ofReal (exp (-t)) ^ n := by
  have ratio_lt : ofReal (exp (-t)) < 1 := by simpa
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := n), Finset.sum_eq_zero (by grind)]
  simp [geometricProb, pow_add, ← mul_assoc, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left,
    ENNReal.mul_inv_cancel (tsub_pos_of_lt ratio_lt).ne']
theorem tsum_ite_geometricProb_le (x : ℝ) :
    ∑' n : ℕ, (if x ≤ n then geometricProb t n else 0) ≤ ofReal (exp (-(t * x))) := by
  let N := ⌈x⌉₊
  calc _ = ofReal (exp (-t)) ^ N := by simp only [← Nat.ceil_le, tsum_ite_geometricProb_eq ht, N]
    _ = ofReal (exp (-(t * N))) := by
        rw [← ENNReal.ofReal_pow (exp_nonneg _), ← exp_nat_mul, mul_neg, mul_comm]
    _ ≤ _ := by grw [← Nat.le_ceil x]
theorem tsum_geometricProb_mul_exp_le (hk : 0 < t + k) :
    ∑' n, geometricProb t n * ofReal (exp (-(k * n))) ≤ ofReal (t / (t + k) * exp (max k 0)) := by
  let z := exp (-(t + k))
  have term_eq (n : ℕ) :
      geometricProb t n * ofReal (exp (-(k * n))) = (1 - ofReal (exp (-t))) * ofReal z ^ n := by
    simp [geometricProb, z, ← ENNReal.ofReal_pow, exp_nonneg, ← exp_nat_mul, mul_assoc,
      ← ENNReal.ofReal_mul, ← exp_add, mul_add, mul_comm k, add_comm]
  calc _ = ofReal ((1 - exp (-t)) / (1 - z)) := by
        rw [ENNReal.ofReal_div_of_pos (by simpa [z] using by linarith)]
        simp [term_eq, ENNReal.tsum_mul_left, ENNReal.ofReal_sub, z, exp_nonneg, div_eq_mul_inv]
    _ ≤ _ := by grw [one_sub_exp_neg_div_le ht hk, add_sub_cancel_left]
end One
variable {σ : Type*} [Fintype σ]
theorem tsum_prod_le_exp {q : σ → ℕ → ℝ≥0∞} {k g : σ → ℝ}
    (mean_le : ∀ v, ∑' n, q v n * ofReal (exp (-(k v * n))) ≤ ofReal (exp (g v))) {x : ℝ}
    {T : Set (σ →₀ ℕ)} (le : ∀ a ∈ T, ∑ v, k v * a v ≤ x) :
    ∑' a : T, ∏ v, q v (a.1 v) ≤ ofReal (exp (x + ∑ v, g v)) := by
  have exp_eq (y : σ → ℝ) :
      ofReal (exp (x + ∑ v, y v)) = ofReal (exp x) * ∏ v, ofReal (exp (y v)) := by
    simp [exp_add, exp_sum, ENNReal.ofReal_mul, ENNReal.ofReal_prod_of_nonneg, exp_nonneg]
  let f (a : σ → ℕ) := (∏ v, q v (a v)) * ofReal (exp (x + ∑ v, -(k v * a v)))
  calc _ ≤ ∑' a : T, f a.1 :=
        tsum_le_tsum fun a ↦ le_mul_of_one_le_right' (by simpa using le a a.2)
    _ ≤ ∑' a, f a :=
        tsum_comp_le_tsum_of_injective (DFunLike.coe_injective.comp Subtype.val_injective) f
    _ = ofReal (exp x) * ∏ v, ∑' n, q v n * ofReal (exp (-(k v * n))) := by
        simp only [f, exp_eq, ← ENNReal.tsum_pi_prod, ← ENNReal.tsum_mul_left,
          Finset.prod_mul_distrib, mul_left_comm]
    _ ≤ _ := by grw [mean_le, exp_eq]
end

-- Lib.Analysis.Calculus.MountainPass
section
open Filter Metric Set Topology unitInterval NNReal
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E}
  {φ : E → ℝ} {c : ℝ} (smooth : ContDiffOn ℝ 1 φ U) (isOpen : IsOpen U)
include smooth isOpen
theorem ContDiffOn.exists_uphill_field :
    ∃ V : C(U, E), ∀ z : U, fderiv ℝ φ z ≠ 0 → 0 < fderiv ℝ φ z (V z) := by
  let b := Module.finBasis ℝ E
  have : Continuous fun z : U ↦ fderiv ℝ φ z :=
    (smooth.continuousOn_fderiv_of_isOpen isOpen le_rfl).domRestrict
  refine ⟨⟨fun z ↦ ∑ i, fderiv ℝ φ z (b i) • b i, by fun_prop⟩, fun z regular ↦ ?_⟩
  have ne : ¬∀ i, fderiv ℝ φ z (b i) = 0 :=
    fun zero ↦ regular (ContinuousLinearMap.coe_injective (b.ext zero))
  simpa [Finset.sum_pos_iff_of_nonneg, mul_self_nonneg] using ne
variable (critical : ∀ z ∈ U, HasFDerivAt φ (0 : E →L[ℝ] ℝ) z → φ z < c)
include critical
theorem ContDiffOn.exists_descent {K : Set U} (compact : IsCompact K) : ∃ V : C(U, E),
    ∀ᶠ d : ℝ≥0 in 𝓝 0, ∀ z ∈ K, z - √d • V z ∈ U ∧ φ (z - √d • V z) ≤ max c (φ z - d) := by
  obtain ⟨V, uphill⟩ := smooth.exists_uphill_field isOpen
  refine ⟨V, compact.eventually_forall_of_forall_eventually fun z _ ↦ ?_⟩
  have smooth_at : ContDiffAt ℝ 1 φ z := smooth.contDiffAt (isOpen.mem_nhds z.2)
  let step (q : ℝ≥0 × U) : E := q.2 - √q.1 • V q.2
  have tendsto : Tendsto step (𝓝 (0, z)) (𝓝 z) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp [step])
  have stays : ∀ᶠ q in 𝓝 (0, z), step q ∈ U := tendsto.eventually (isOpen.mem_nhds z.2)
  obtain below | above := lt_or_ge (φ z) c
  · filter_upwards [stays, tendsto.eventually (smooth_at.continuousAt.eventually_lt_const below)]
      with q mem (lt : φ (step q) < c)
    exact ⟨mem, le_max_of_le_left lt.le⟩
  have derivative := smooth_at.hasStrictFDerivAt_fderiv one_ne_zero
  have regular : fderiv ℝ φ z ≠ 0 := fun zero ↦
    above.not_gt (critical z z.2 (derivative.hasFDerivAt.congr_fderiv zero))
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (uphill z regular) ‖V z‖
  have slope : ∀ᶠ q : ℝ≥0 × U in 𝓝 (0, z), ‖V q.2‖ * ε < fderiv ℝ φ z (V q.2) - √q.1 :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using small)
  have taylor : ∀ᶠ q in 𝓝 (0, z),
      ‖φ (step q) - φ q.2 - fderiv ℝ φ z (step q - q.2)‖ ≤ ε * ‖step q - q.2‖ :=
    (tendsto.prodMk_nhds continuous_snd.subtype_val.continuousAt).eventually
      (derivative.isLittleO.def pos)
  filter_upwards [stays, slope, taylor] with ⟨d, y⟩ mem slope taylor
  have increment : φ (y - √d • V y) - φ y + √d * fderiv ℝ φ z (V y) ≤ ε * (√d * ‖V y‖) := by
    simpa [step, norm_smul, abs_of_nonneg] using (le_abs_self _).trans taylor
  exact ⟨mem, le_max_of_le_right
    (by linear_combination increment + √d * slope.le - Real.mul_self_sqrt d.coe_nonneg)⟩
variable (proper : ∀ t, IsCompact {z ∈ U | φ z ≤ t})
include proper
theorem ContDiffOn.exists_homotopicRel_sublevel {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (f : C(A, U)) : ∃ g : C(A, U), (∀ a, φ (g a) ≤ c) ∧ f.HomotopicRel g {a | φ (f a) ≤ c} := by
  let level : C(U, ℝ) := ⟨_, smooth.continuousOn.domRestrict⟩
  obtain ⟨t, ht⟩ : ∃ t, ∀ a, φ (f a) ≤ t := by
    simpa [bddAbove_def] using! (isCompact_range (level.comp f).continuous).bddAbove
  obtain ⟨V, descent⟩ := smooth.exists_descent isOpen critical
    (IsInducing.subtypeVal.isCompact_preimage' (proper (max c t)) (by simp))
  obtain ⟨η, pos : (0 : ℝ) < η, short⟩ := nhds_bot_basis_Iic.eventually_iff.1 descent
  suffices ∀ k : ℕ, ∃ g : C(A, U), (∀ a, φ (g a) ≤ max c (t - k * η)) ∧
      f.HomotopicRel g {a | φ (f a) ≤ c} by
    obtain ⟨n, large⟩ := exists_lt_nsmul pos (t - c)
    simpa only [max_eq_left (sub_lt_comm.1 large).le, ← nsmul_eq_mul] using this n
  intro k
  induction k with
  | zero => exact ⟨f, by simp [ht], .refl f⟩
  | succ k ih =>
  obtain ⟨g, le, homotopic⟩ := ih
  let h : C(A, ℝ) := level.comp g - .const A c
  let d : C(I × A, ℝ≥0) := ⟨fun q ↦ (min (q.1 * η : ℝ) (h q.2)).toNNReal, by fun_prop⟩
  have d_le (q) : d q ≤ η :=
    Real.toNNReal_le_iff_le_coe.2 (by grw [min_le_left, le_one q.1, one_mul])
  have below (a) : φ (g a) ≤ max c t := by grw [le, sub_le_self t (by positivity)]
  choose mem lower using fun q ↦ short (d_le q) (g q.2) ⟨(g q.2).2, below q.2⟩
  let H : C(I × A, U) := ⟨fun q ↦ ⟨g q.2 - √(d q) • V (g q.2), mem q⟩, by fun_prop⟩
  have low (a) := calc φ (H (1, a))
    _ ≤ max c (φ (g a) - d (1, a)) := lower (1, a)
    _ ≤ max c (φ (g a) - min ↑η (φ (g a) - c)) := by
      gcongr
      simp [d, h, level]
    _ ≤ max c (t - ↑(k + 1) * η) := by grind [le a]
  have start (a) : H (0, a) = g a := by simp [H, d]
  have fixed (s a) (low : φ (f a) ≤ c) : H (s, a) = g a := by
    simp [H, d, h, level, ← homotopic.fst_eq_snd low, low]
  exact ⟨H.curry 1, low, homotopic.trans ⟨⟨H, start, fun _ ↦ rfl⟩, fixed⟩⟩
theorem ContDiffOn.exists_mem_connectedComponentIn {z : E} (hz : z ∈ U) :
    ∃ x ∈ connectedComponentIn U z, φ x ≤ c := by
  obtain ⟨g, low, ⟨H⟩⟩ :=
    smooth.exists_homotopicRel_sublevel isOpen critical proper (.const Unit ⟨z, hz⟩)
  have joined : g () ∈ connectedComponent ⟨z, hz⟩ := pathComponent_subset_component _ ⟨H.evalAt ()⟩
  exact ⟨g (), connectedComponentIn_eq_image hz ▸ mem_image_of_mem _ joined, low ()⟩
theorem IsCoveringMap.joinedIn_sublevel [TopologicalSpace Y] [PathConnectedSpace Y] {p : Y → U}
    (hp : IsCoveringMap p) {x x' : Y} (hx : φ (p x) ≤ c) (hx' : φ (p x') ≤ c) :
    JoinedIn {y | φ (p y) ≤ c} x x' := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined x x'
  obtain ⟨g, low, ⟨H⟩⟩ := smooth.exists_homotopicRel_sublevel isOpen critical proper
    (.comp ⟨p, hp.continuous⟩ γ.1)
  obtain ⟨Γ, lifts, source⟩ : ∃ Γ : C(I, Y), p ∘ Γ = g ∧ Γ 0 = x :=
    hp.exists_path_lifts g x (by simp [← H.fst_eq_snd, hx])
  have target : γ 1 = Γ 1 :=
    (hp.liftHomotopyRel H ⟨0, by simpa, by simp [source]⟩ rfl lifts).fst_eq_snd (by simpa)
  exact ⟨⟨Γ, source, by simp [← target]⟩, fun s ↦ congr(φ ($lifts s)).trans_le (low s)⟩
end

-- Lib.Derivation.Wronskian
section
section
namespace Derivation
end Derivation
open Derivation
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {D : Derivation R A A} {n : ℕ}
theorem Derivation.iterate_apply_mul (n : ℕ) (a b : A) :
    D^[n] (a * b) = ∑ i ∈ Finset.range (n + 1), n.choose i * D^[n - i] a * D^[i] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [mul_assoc] at ih ⊢
    rw [Finset.sum_choose_succ_mul fun i j ↦ D^[j] a * D^[i] b, ← Finset.sum_add_distrib,
      Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [Nat.succ_sub (Finset.mem_range_succ_iff.1 hi), Function.iterate_succ_apply',
      -Function.iterate_succ]
    ring
def Derivation.iterateWronskian (D : Derivation R A A) (φ : Fin n → A) : A :=
  (Matrix.of fun j : Fin n ↦ fun i ↦ D^[j] (φ i)).det
theorem Derivation.iterateWronskian_mul (g : A) (φ : Fin n → A) :
    D.iterateWronskian (fun i ↦ g * φ i) = g ^ n * D.iterateWronskian φ := by
  let L : Matrix (Fin n) (Fin n) A := .of fun j l ↦ (j : ℕ).choose l * D^[j - l] g
  have triangular : L.BlockTriangular OrderDual.toDual := fun j l (lt : (j : ℕ) < l) ↦ by
    simp [L, Nat.choose_eq_zero_of_lt lt]
  have leibniz : (.of fun j i ↦ D^[j] (g * φ i)) =
      L * .of fun j i ↦ D^[j] (φ i) := by
    ext j i
    calc D^[j] (g * φ i)
        = ∑ l ∈ Finset.range n, (j : ℕ).choose l * D^[j - l] g * D^[l] (φ i) := by
          rw [iterate_apply_mul]
          exact Finset.sum_subset (by grind) fun l _ hl ↦ by
            simp [Nat.choose_eq_zero_of_lt (show j < l by grind)]
      _ = _ := Finset.sum_range _
  rw [iterateWronskian, leibniz, Matrix.det_mul, Matrix.det_of_isLowerTriangular L triangular]
  simp [L, iterateWronskian]
variable {k E : Type*} [Field k] [Field E] [Algebra k E] {D : Derivation k E E}
theorem Derivation.iterateWronskian_succ {φ : Fin (n + 1) → E} (ne : φ 0 ≠ 0) :
    D.iterateWronskian φ =
      φ 0 ^ (n + 1) * D.iterateWronskian fun i : Fin n ↦ D (φ i.succ / φ 0) := by
  calc _ = φ 0 ^ (n + 1) * D.iterateWronskian fun i ↦ φ i / φ 0 := by
        simp only [← iterateWronskian_mul, mul_div_cancel₀ _ ne]
    _ = _ := by
        rw [iterateWronskian, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        simp [iterateWronskian, ne, Matrix.submatrix]
theorem linearIndependent_iff_succAbove {φ : Fin (n + 1) → E} (b : Fin (n + 1)) :
    LinearIndependent k φ ↔ LinearIndependent k (φ <| b.succAbove ·) ∧
      φ b ∉ Submodule.span k (Set.range (φ <| b.succAbove ·)) :=
  (linearIndependent_equiv (finSuccEquiv' b).symm).symm.trans linearIndependent_option
theorem Derivation.linearIndependent_apply_div (hker : ∀ z, D z = 0 → z ∈ (algebraMap k E).range)
    {φ : Fin (n + 1) → E} (hφ : LinearIndependent k φ) (b : Fin (n + 1)) :
    LinearIndependent k fun i ↦ D (φ (b.succAbove i) / φ b) := by
  obtain ⟨others, notMem⟩ := (linearIndependent_iff_succAbove b).1 hφ
  simp only [div_eq_mul_inv]
  refine others.map (f := D.toLinearMap ∘ₗ .mulRight k (φ b)⁻¹)
    ((Submodule.disjoint_span_singleton_of_notMem notMem).mono_right fun u zero ↦ ?_)
  obtain ⟨c, hc⟩ := hker _ zero
  exact Submodule.mem_span_singleton.2 ⟨c, by simp [Algebra.smul_def, hc, hφ.ne_zero b]⟩
theorem Derivation.iterateWronskian_ne_zero (hker : ∀ z, D z = 0 → z ∈ (algebraMap k E).range)
    {φ : Fin n → E} (hφ : LinearIndependent k φ) : D.iterateWronskian φ ≠ 0 := by
  induction n with
  | zero => simp [iterateWronskian]
  | succ n ih =>
    rw [iterateWronskian_succ (hφ.ne_zero 0)]
    exact mul_ne_zero (pow_ne_zero _ (hφ.ne_zero 0)) (ih (linearIndependent_apply_div hker hφ 0))
end
end

-- Lib.Padic.Interpolation
alias Up0612_smul_pow := smul_pow
section
open Finset Module Polynomial
theorem Polynomial.pow_dvd_eval {A κ : Type} [CommRing A] [IsDomain A] {F : A[X]} {c π x : A}
    (ne : c ≠ 0) {y : κ → A} (near : ∀ k, π ∣ x - y k) {T : Finset κ}
    (apart : (T : Set κ).Pairwise fun k l ↦ y k - y l ∣ c)
    (small : ∀ k ∈ T, (c * π) ^ #T ∣ F.eval (y k)) : π ^ #T ∣ F.eval x := by
  induction T using Finset.cons_induction generalizing F with
  | empty => simp
  | cons l T notMem ih =>
    obtain ⟨G, factor⟩ := F.X_sub_C_dvd_sub_C_eval (a := y l)
    have quotient (t) : F.eval t - F.eval (y l) = (t - y l) * G.eval t := by
      simpa using congr(($factor).eval t)
    rw [card_cons] at small ⊢
    obtain ⟨first, others⟩ := (forall_mem_cons ..).1 small
    have next (k) (hk : k ∈ T) : (c * π) ^ #T ∣ G.eval (y k) := (mul_dvd_mul_iff_left ne).1 <|
      calc c * (c * π) ^ #T ∣ (c * π) ^ (#T + 1) := ⟨π, by ring⟩
        _ ∣ (y k - y l) * G.eval (y k) := quotient _ ▸ (others k hk).sub first
        _ ∣ c * G.eval (y k) :=
          mul_dvd_mul_right (apart (by simp [hk]) (by simp) (ne_of_mem_of_not_mem hk notMem)) _
    rw [← dvd_sub_left ((pow_dvd_pow_of_dvd (dvd_mul_left π c) _).trans first), quotient, pow_succ']
    exact mul_dvd_mul (near l) (ih (apart.mono (by simp)) next)
variable {p : ℕ} [Fact p.Prime]
theorem PadicInt.intCast_dvd_pow {x : ℤ} {a : ℕ} (not_dvd : ¬ (p : ℤ) ^ a ∣ x) :
    (x : ℤ_[p]) ∣ p ^ a :=
  (ValuationRing.dvd_total ..).resolve_right (mt (pow_p_dvd_int_iff ..).1 not_dvd)
theorem PadicInt.exists_forall_dvd {κ : Type} [Nonempty κ] (z : κ → ℤ_[p]) :
    ∃ i, ∀ j, z i ∣ z j :=
  let v := IsDiscreteValuationRing.addVal _ ∘ z
  ⟨v.argmin, fun j ↦ IsDiscreteValuationRing.addVal_le_iff_dvd.1 (v.argmin_le j)⟩
theorem PadicInt.exists_eval_eq_choose (j : ℕ) : ∃ r : ℤ_[p][X], ∀ k : ℕ,
    r.eval ((p : ℤ_[p]) * k) = (p ^ 2) ^ j * k.choose j := by
  let e := (dividedPowers p).dpow j p
  have e_eq : j.factorial * e = p ^ j :=
    (dividedPowers p).factorial_mul_dpow_eq_pow (Ideal.mem_span_singleton_self _)
  refine ⟨C e * (descPochhammer ℤ_[p] j).scaleRoots p, fun k ↦ ?_⟩
  simp only [eval_C_mul, scaleRoots_eval_mul, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, descPochhammer_natDegree, Nat.cast_mul]
  linear_combination (k.choose j * p ^ j) * e_eq
variable {V : Type} [AddCommGroup V] {ψ : V →ₗ[ℤ] ℤ_[p]}
theorem Module.End.dvd_apply_aeval {T : End ℤ V} {x : V} {c : ℤ_[p]} {q : ℤ[X]}
    (dvd : ∀ k ≤ q.natDegree, c ∣ ψ ((T ^ k) x)) : c ∣ ψ (aeval T q x) := by
  simp only [aeval_eq_sum_range, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
  exact dvd_sum fun k hk ↦ dvd_smul_of_dvd _ (dvd k (mem_range_succ_iff.1 hk))
variable [Free ℤ V] [Module.Finite ℤ V]
theorem Module.End.exists_apply_pow_dvd (Z : End ℤ V) (x : V) :
    ∃ i ≤ finrank ℤ V, ∀ j : ℕ, ψ ((Z ^ i) x) ∣ ψ ((Z ^ j) x) := by
  obtain ⟨i, dvd⟩ := PadicInt.exists_forall_dvd fun i : Set.Iic (finrank ℤ V) ↦ ψ ((Z ^ i.1) x)
  refine ⟨i, i.2, fun j : ℕ ↦ ?_⟩
  have degree : (X ^ j %ₘ Z.charpoly).natDegree ≤ finrank ℤ V := by
    grw [natDegree_modByMonic_le _ Z.charpoly_monic, Z.charpoly_natDegree]
  rw [Z.pow_eq_aeval_mod_charpoly j]
  exact dvd_apply_aeval fun k le ↦ dvd ⟨k, le.trans degree⟩
theorem Module.End.card_lt_of_mul_pow_dvd {Z : End ℤ V} {x : V} (ne : ψ x ≠ 0) {s a : ℕ}
    (lt : 2 * finrank ℤ V < s) {S : Finset ℕ} (apart : (S : Set ℕ).Pairwise (¬ · ≡ · [MOD p ^ a]))
    (small : ∀ k ∈ S, ψ x * p ^ ((a + 2) * s) ∣ ψ (((p ^ 2 • Z + 1) ^ k) x)) : #S < s := by
  by_contra! many
  obtain ⟨T, subset, rfl⟩ := exists_subset_card_eq many
  obtain ⟨i, i_le, dvd⟩ := Z.exists_apply_pow_dvd (ψ := ψ) x
  set ε := ψ ((Z ^ i) x)
  have ε_dvd : ε ∣ ψ x := dvd 0
  have ε_ne : ε ≠ 0 := ne_zero_of_dvd_ne_zero ne ε_dvd
  suffices all : ∀ m : ℕ, ε * p ^ #T ∣ ψ (((p ^ 2 • Z + 1) ^ m) x) by
    have difference : ε * p ^ #T ∣ ψ (aeval (p ^ 2 • Z + 1) ((X - 1 : ℤ[X]) ^ i) x) :=
      dvd_apply_aeval fun m _ ↦ all m
    have pow_dvd : ε * p ^ #T ∣ ε * p ^ (2 * i) := by
      simpa [Up0612_smul_pow, -nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← pow_mul, mul_comm]
        using difference
    rw [mul_dvd_mul_iff_left ε_ne, pow_dvd_pow_iff (NeZero.ne _) PadicInt.prime_p.not_isUnit]
      at pow_dvd
    omega
  intro m
  obtain ⟨J, hJ⟩ := (insert m T).exists_le
  choose z hz using dvd
  choose r hr using PadicInt.exists_eval_eq_choose (p := p)
  let F := ∑ j ∈ range (J + 1), C (z j) * r j
  have value (k) (le : k ≤ J) : ψ (((p ^ 2 • Z + 1) ^ k) x) = ε * F.eval ((p : ℤ_[p]) * k) :=
    calc
      _ = ∑ j ∈ range (k + 1), (p ^ 2) ^ j • k.choose j • ψ ((Z ^ j) x) := by
        simp [(Commute.one_right (p ^ 2 • Z)).add_pow, Up0612_smul_pow, -nsmul_eq_mul]
      _ = ∑ j ∈ range (J + 1), (p ^ 2) ^ j • k.choose j • ψ ((Z ^ j) x) :=
        sum_subset (range_mono (Nat.succ_le_succ le))
          (by simp +contextual [Nat.choose_eq_zero_of_lt])
      _ = _ := by simp [F, eval_finsetSum, hr, hz, mul_sum, mul_assoc, mul_comm, mul_left_comm]
  have nodes : (T : Set ℕ).Pairwise fun k l ↦ (p * k - p * l : ℤ_[p]) ∣ p ^ (a + 1) :=
    fun k hk l hl ne ↦ by
    have not_dvd : ¬ (p : ℤ) ^ a ∣ k - l :=
      mod_cast Nat.modEq_iff_dvd.not.1 (apart (subset hl) (subset hk) ne.symm)
    simpa [mul_sub, pow_succ'] using mul_dvd_mul_left ↑p (PadicInt.intCast_dvd_pow not_dvd)
  have values (k) (hk : k ∈ T) : ((p : ℤ_[p]) ^ (a + 1) * p) ^ #T ∣ F.eval (p * k : ℤ_[p]) := by
    rw [← mul_dvd_mul_iff_left ε_ne, ← value k (hJ k (by simp [hk])), ← pow_succ, ← pow_mul]
    exact (mul_dvd_mul_right ε_dvd _).trans (small k (subset hk))
  rw [value m (hJ m (by simp))]
  exact mul_dvd_mul_left ε (pow_dvd_eval (NeZero.ne _) (by simp [← mul_sub]) nodes values)
end

-- Lib.PowerSeries.Bounded
section
open PowerSeries
noncomputable section
theorem le_of_forall_mul_pow_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ]
    {c x y : Γ} (ne : c ≠ 0) (le : ∀ n : ℕ, c * x ^ n ≤ y ^ n) : x ≤ y := by
  by_contra! lt
  have pos := zero_le.trans_lt lt
  obtain ⟨n, small : (y / x) ^ n < c⟩ := exists_pow_lt₀ ((div_lt_one₀ pos).2 lt) (.mk0 c ne)
  rw [div_pow, div_lt_iff₀ (pow_pos pos n)] at small
  exact small.not_ge (le n)
namespace Valuation
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {ρ : Γ}
  {g h : K⟦X⟧}
variable (v ρ) in
def boundedSeries : Subring K⟦X⟧ where
  carrier := {g | ∀ n : ℕ, v (coeff n g) ≤ ρ ^ n}; add_mem' hf hg n := by simpa using v.map_add_le (hf n) (hg n)
  mul_mem' hf hg n := by
    rw [coeff_mul]
    refine v.map_sum_le fun x mem ↦ ?_
    grw [map_mul, hf x.1, hg x.2, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 mem]
  zero_mem' := by simp
  one_mem' n := by cases n <;> simp [coeff_one]
  neg_mem' := by simp
theorem C_mem_boundedSeries {a : K} (le : v a ≤ 1) : C a ∈ v.boundedSeries ρ :=
  fun m ↦ by cases m <;> simp [le]
theorem boundedSeries_mono {ρ' : Γ} (le : ρ ≤ ρ') : v.boundedSeries ρ ≤ v.boundedSeries ρ' :=
  fun _ hg n ↦ (hg n).trans (pow_le_pow_left' le n)
theorem coeff_one_le_of_mul_pow_mem [MulArchimedean Γ] (ne : constantCoeff h ≠ 0)
    (powers : ∀ k : ℕ, h * g ^ k ∈ v.boundedSeries ρ) : v (coeff 1 g) ≤ ρ := by
  have le : v (constantCoeff g) ≤ 1 :=
    le_of_forall_mul_pow_le (v.ne_zero_iff.2 ne) fun n ↦ by simpa using powers n 0
  refine le_of_forall_mul_pow_le (v.ne_zero_iff.2 ne) fun n ↦ ?_
  let z := g - C (constantCoeff g)
  have bounded : h * z ^ n ∈ v.boundedSeries ρ := by
    simp only [z, sub_eq_add_neg, add_pow, Finset.mul_sum, ← mul_assoc]
    exact sum_mem fun k _ ↦ mul_mem (mul_mem (powers k)
      (pow_mem (neg_mem (C_mem_boundedSeries le)) _)) (natCast_mem _ _)
  calc v (constantCoeff h) * v (coeff 1 g) ^ n = v (coeff n (h * z ^ n)) := by
        rw [show z = X * _ from sub_const_eq_X_mul_shift _, mul_pow, mul_left_comm,
          coeff_X_pow_mul']
        simp
    _ ≤ ρ ^ n := bounded n
end Valuation
theorem Derivation.valuation_apply_le_of_isAlmostIntegral {k B K Γ : Type*} [CommRing k]
    [CommRing B] [Field K] [CharZero K] [Algebra k K] [Algebra B K] [FaithfulSMul B K]
    [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ] {v : Valuation K Γ} {ρ : Γ}
    {δ : Derivation k K K}
    (bounded : ∀ x, δ.taylorSeries (.id k K) (algebraMap B K x) ∈ v.boundedSeries ρ) {s : K}
    (almost : IsAlmostIntegral B s) : v (δ s) ≤ ρ := by
  obtain ⟨r, ne, powers⟩ := almost
  let Φ := δ.taylorSeries (.id k K)
  have := (algebraMap B K).domain_nontrivial
  have power (n) : Φ (algebraMap B K r) * Φ s ^ n ∈ v.boundedSeries ρ :=
    (powers n).elim fun t eq ↦ by simpa [eq, Algebra.smul_def] using bounded t
  have r_ne : constantCoeff (Φ (algebraMap B K r)) ≠ 0 := by
    simpa [Φ] using nonZeroDivisors.ne_zero ne
  have cauchy : v (coeff 1 (Φ s)) ≤ ρ := v.coeff_one_le_of_mul_pow_mem r_ne power
  simpa [Φ, δ.coeff_taylorSeries] using cauchy
namespace Valuation
open Finset.HasAntidiagonal
open scoped NNReal Nat
variable {Ω : Type} [Field Ω] {W : Valuation Ω ℝ≥0} {p : ℕ} (prime : p.Prime)
    (lt : W p < 1) {r ρ : ℝ≥0}
include prime lt
theorem map_factorial_succ_div_mul_le (e m : ℕ) :
    W ((m + 1) / p ^ e)! * W p ^ e ≤ W (m / p ^ e)! * W (m + 1) := by
  by_cases dvd : p ^ e ∣ m + 1
  ·
    have eq : ((m + 1) / p ^ e)! * p ^ e = (m / p ^ e)! * (m + 1) := by
      have := Nat.div_mul_cancel dvd
      grind [Nat.succ_div_of_dvd dvd, Nat.factorial_succ]
    simpa using congr(W ($eq : ℕ)).le
  have le : W p ^ e ≤ W (m + 1) :=
    mod_cast W.pow_le_map_natCast prime lt (mt (pow_dvd_pow p e.le_succ).trans dvd)
  grw [Nat.succ_div_of_not_dvd dvd, le]
variable [CharZero Ω]
theorem exists_pow_le_map_factorial (hr : r < 1) :
    ∃ e : ℕ, ∀ m : ℕ, r ^ m ≤ W (m / p ^ e)! := by
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (W.pos_iff.2 (Nat.cast_ne_zero.2 prime.ne_zero)) hr
  refine ⟨e, fun m ↦ ?_⟩
  have le : e * (m / p ^ e) ≤ m :=
    (Nat.mul_le_mul_right _ (Nat.lt_pow_self prime.one_lt).le).trans (Nat.mul_div_le ..)
  calc r ^ m ≤ (r ^ e) ^ (m / p ^ e) := by grw [← pow_mul, pow_le_pow_right_of_le_one' hr.le le]
    _ ≤ W p ^ (m / p ^ e) := by grw [he]
    _ ≤ W (m / p ^ e)! := W.pow_le_map_factorial lt.ne _
theorem exists_subset_boundedSeries_of_ode (hρ : 1 < ρ) :
    ∃ e : ℕ, ∀ {a : Ω}, W a ≤ W (p ^ e) → ∀ S : Set Ω⟦X⟧,
    (∀ q ∈ S, W (constantCoeff q) ≤ 1) →
    (∀ q ∈ S, ∃ r ∈ Submodule.span (W.boundedSeries 1) S, q.derivative = a • r) →
    S ⊆ W.boundedSeries ρ := by
  obtain ⟨e, radius⟩ := exists_pow_le_map_factorial prime lt (inv_lt_one_of_one_lt₀ hρ)
  refine ⟨e, fun {a} small S initial solves q hq m ↦ ?_⟩
  suffices denominator : W (m / p ^ e)! * W (coeff m q) ≤ 1 by
    grw [← inv_mul_le_one₀ (pow_pos hρ.pos m), ← inv_pow, radius, denominator]
  induction m using Nat.case_strong_induction_on generalizing q with
  | zero => simpa using initial q hq
  | succ m ih =>
  obtain ⟨r, mem, flow⟩ := solves q hq
  have sum_le : W ((m / p ^ e)! * coeff m r) ≤ 1 := by
    obtain ⟨n, θ, g, rfl⟩ := Submodule.mem_span_set'.1 mem
    simp only [map_sum, Subring.smul_def, smul_eq_mul, coeff_mul, Finset.mul_sum]
    refine W.map_sum_le fun l _ ↦ W.map_sum_le fun (a, b) hab ↦ ?_
    have le : b ≤ m := antidiagonal.snd_le hab
    grw [map_mul, map_mul, (θ l).2 a, one_pow, one_mul,
      W.map_natCast_le_of_dvd (Nat.factorial_dvd_factorial (Nat.div_le_div_right le)),
      ih b le _ (g l).2]
  refine le_of_mul_le_mul_right ?_ (pow_pos (W.pos_iff.2 (Nat.cast_ne_zero.2 prime.ne_zero)) e)
  calc _ ≤ W (m / p ^ e)! * W (m + 1) * W (coeff (m + 1) q) := by
        grw [mul_right_comm, map_factorial_succ_div_mul_le prime lt]
    _ = W (m / p ^ e)! * W (coeff m q.derivative) := by
        rw [coeff_derivative, map_mul, mul_right_comm, mul_assoc]
    _ = W ((m / p ^ e)! * coeff m r) * W a := by simp [flow, mul_assoc, mul_comm (W a)]
    _ ≤ 1 * W p ^ e := by grw [sum_le, small, map_pow]
end Valuation
end
end
