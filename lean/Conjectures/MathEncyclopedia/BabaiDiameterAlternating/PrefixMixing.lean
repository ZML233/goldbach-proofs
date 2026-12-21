import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.PrefixMixingPartOne

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/PrefixMixing.lean.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
Apache License 2.0, distributed in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
Mathematics by Matija Bucić, Fankang He and Filip Kučerák,
https://hexagonmath.org/2612.04299v2 (CC BY 4.0).

Modified for this contribution. Ported to Mathlib 4.36, with reorganized
modules, revised declarations and proofs, and condensed documentation.
-/
namespace BabaiDiameter

section

namespace LowDegree
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {V X G : Type*}

def uniformWeight (G : Type*) [Fintype G] (_ : G) : ℝ := (Fintype.card G : ℝ)⁻¹

def centeredWeight [Fintype G] (w : G → ℝ) (g : G) : ℝ :=
  w g - uniformWeight G g

theorem uniformWeight_sum [Fintype G] [Nonempty G] :
    (∑ g : G, uniformWeight G g) = 1 := by
  have h : (Fintype.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [uniformWeight, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]

variable [Fintype G] [Fintype X]

theorem walk_sum (w : G → ℝ) (a : G → Equiv.Perm X) (f : Rows X) :
    walk w a f = ∑ g, w g • pull (a g) f := by
  ext x
  let ev : Rows X →ₗ[ℝ] ℝ :=
    { toFun := fun u => u x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  change (∑ g, w g * f (a g x)) = ev (∑ g, w g • pull (a g) f)
  rw [map_sum]
  rfl

theorem pull_isometry (p : Equiv.Perm X) (f : Rows X) : ‖pull p f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp p (fun x => ‖f x‖ ^ 2)

theorem probability_contraction (w : G → ℝ)
    (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (f : Rows X) : ‖walk w a f‖ ≤ ‖f‖ := by
  rw [walk_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ = ∑ g, w g * ‖f‖ := by
      apply sum_congr rfl
      intro g _
      rw [norm_smul, pull_isometry, Real.norm_of_nonneg (hw g)]
    _ ≤ ‖f‖ := by rw [← sum_mul, hone, one_mul]

theorem walk_preserves_sum (w : G → ℝ) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (f : Rows X) :
    (∑ x, walk w a f x) = ∑ x, f x := by
  simp only [walk_apply]
  rw [sum_comm]
  simp only [← mul_sum, Equiv.sum_comp, ← sum_mul, hone, one_mul]

variable [Group G]

theorem uniform_invariant (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g*h) x = a g (a h x)) (f : Rows X) (k : G) (x : X) :
    walk (uniformWeight G) a f (a k x) = walk (uniformWeight G) a f x := by
  rw [walk_apply, walk_apply]
  apply Fintype.sum_equiv (Equiv.mulRight k)
  intro g
  change uniformWeight G g * f (a g (a k x)) = uniformWeight G (g*k) * f (a (g*k) x)
  rw [ha]
  rfl

theorem uniform_absorb (w : G → ℝ) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (ha : ∀ g h x, a (g*h) x = a g (a h x))
    (f : Rows X) : walk w a (walk (uniformWeight G) a f) = walk (uniformWeight G) a f := by
  ext x
  rw [walk_apply]
  simp only [uniform_invariant a ha, ← sum_mul, hone, one_mul]

theorem uniform_residual (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g*h) x = a g (a h x)) (ha1 : ∀ x, a 1 x = x)
    (f : Rows X) : ‖f - walk (uniformWeight G) a f‖ ≤ ‖f‖ := by
  have hs : (walk (uniformWeight G) a).IsSymmetric := by
    apply walk_symmetric _ _ (Equiv.inv G) (fun _ => rfl)
    intro g x
    change a g⁻¹ (a g x) = x
    rw [← ha, inv_mul_cancel, ha1]
  have he := hs f (walk (uniformWeight G) a f)
  rw [uniform_absorb _ uniformWeight_sum a ha, real_inner_self_eq_norm_sq] at he
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, ← he]
  linarith only [sq_nonneg ‖walk (uniformWeight G) a f‖]

theorem centered_eq (w : G → ℝ) (hone : ∑ g, w g = 1)
    (a : G → Equiv.Perm X) (ha : ∀ g h x, a (g*h) x = a g (a h x))
    (f : Rows X) :
    walk (centeredWeight w) a f = walk w a (f - walk (uniformWeight G) a f) := by
  rw [map_sub, uniform_absorb _ hone a ha]
  ext x
  change (∑ g, (w g - uniformWeight G g) * f (a g x)) =
    (∑ g, w g * f (a g x)) - ∑ g, uniformWeight G g * f (a g x)
  simp only [sub_mul, sum_sub_distrib]

theorem centered_contraction (w : G → ℝ) (hw : ∀ g, 0 ≤ w g)
    (hone : ∑ g, w g = 1) (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g*h) x = a g (a h x)) (ha1 : ∀ x, a 1 x = x)
    (f : Rows X) : ‖walk (centeredWeight w) a f‖ ≤ ‖f‖ := by
  rw [centered_eq _ hone a ha]
  exact (probability_contraction w hw hone a _).trans (uniform_residual a ha ha1 f)

theorem centered_of_mean_zero (w : G → ℝ)
    (hone : ∑ g, w g = 1) (a : G → Equiv.Perm X)
    (ha : ∀ g h x, a (g*h) x = a g (a h x)) (ha1 : ∀ x, a 1 x = x)
    {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows X, (∑ x, u x) = 0 → ‖walk w a u‖ ≤ ξ * ‖u‖)
    (f : Rows X) : ‖walk (centeredWeight w) a f‖ ≤ ξ * ‖f‖ := by
  rw [centered_eq _ hone a ha]
  have h0 : (∑ x, (f - walk (uniformWeight G) a f) x) = 0 := by
    change (∑ x, (f x - walk (uniformWeight G) a f x)) = 0
    rw [sum_sub_distrib, walk_preserves_sum _ uniformWeight_sum, sub_self]
  exact (hmix _ h0).trans (mul_le_mul_of_nonneg_left (uniform_residual a ha ha1 f) hξ)

theorem onTuple_mul (D : ℕ) (g h : Equiv.Perm V) (z : Tuple V D) :
    onTuple D (g*h) z = onTuple D g (onTuple D h z) :=
  Function.Embedding.ext fun _ => rfl

theorem onTuple_one (D : ℕ) (z : Tuple V D) :
    onTuple D (1 : Equiv.Perm V) z = z :=
  Function.Embedding.ext fun _ => rfl

theorem onEntry_mul (i s : ℕ) (g h : Equiv.Perm V) (z : Entry V i s) :
    onEntry i s (g*h) z = onEntry i s g (onEntry i s h z) := by
  apply Prod.ext
  · apply Subtype.ext
    change z.1.val.map (g*h).toEmbedding =
      (z.1.val.map h.toEmbedding).map g.toEmbedding
    rw [map_map]
    rfl
  · exact Prod.ext (onTuple_mul s g h _) (onTuple_mul s g h _)

theorem onEntry_one (i s : ℕ) (z : Entry V i s) :
    onEntry i s (1 : Equiv.Perm V) z = z := by
  apply Prod.ext
  · apply Subtype.ext
    change z.1.val.map (1 : Equiv.Perm V).toEmbedding = z.1.val
    ext x
    rw [mem_map]
    constructor
    · rintro ⟨y,hy,h⟩
      exact (show y = x from h) ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  · exact Prod.ext (onTuple_one s _) (onTuple_one s _)

variable [Fintype V] [DecidableEq V]

theorem centered_field_contraction (i s : ℕ)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (f : Rows (Entry V i s)) :
    ‖walk (centeredWeight w) (onEntry i s) f‖ ≤ ‖f‖ :=
  centered_contraction w hw hone _ (onEntry_mul i s) (onEntry_one i s) f

theorem centered_tuple_contraction (D : ℕ)
    (w : Equiv.Perm V → ℝ) (hone : ∑ g, w g = 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖) (f : Rows (Tuple V D)) :
    ‖walk (centeredWeight w) (onTuple D) f‖ ≤ ξ * ‖f‖ :=
  centered_of_mean_zero w hone _ (onTuple_mul D) (onTuple_one D) hξ hmix f

theorem probability_layer_bound {t s D i m : ℕ}
    (hd : t + 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (hinv : ∀ g, w g⁻¹ = w g)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hB : ∀ x, walk (centeredWeight w) (onEntry i s) (B x) =
      B (walk (centeredWeight w) (onEntry m s) x))
    (hL : ∀ x, walk (centeredWeight w) (onEntry t s) (L x) =
      L (walk (centeredWeight w) (onEntry m s) x))
    {ξ β : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖)
    (havg : ∀ x, ‖B x‖ ≤ ‖x‖)
    (hhigh : ∀ x, L x = 0 → ‖B x‖ ≤ β * ‖x‖)
    (f : Rows (Entry V m s)) :
    ‖walk (centeredWeight w) (onEntry i s) (B f)‖ ≤ max ξ β * ‖f‖ := by
  have hw' (g : Equiv.Perm V) : centeredWeight w g⁻¹ = centeredWeight w g := by
    simp only [centeredWeight, uniformWeight, hinv]
  exact field_layer_bound hd hn (centeredWeight w) id (Equiv.inv _) hw'
    (fun g x => g.symm_apply_apply x) B L hB hL hξ
    (centered_tuple_contraction D w hone hξ hmix)
    (centered_field_contraction i s w hw hone) havg hhigh f

end
end LowDegree

end

section

namespace LayerNorm
open LowDegree Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {i m s t : ℕ}

def count (V : Type*) [Fintype V] (m : ℕ) : ℝ :=
  ((univ : Finset V).powersetCard m).card

def scale (V : Type*) [Fintype V] (m i : ℕ) : ℝ :=
  Real.sqrt (count V m / count V i)

def beta (m i t : ℕ) : ℝ :=
  Real.sqrt (max (1 - ((t+1 : ℕ) : ℝ) / m) 0 ^ (m-i))

def field (x : Rows (Entry V m s)) (p : Tuple V s × Tuple V s) (S : Finset V) : ℝ :=
  if h : S.card = m then x (⟨S,h⟩,p) else 0

omit [Fintype V] [DecidableEq V] in
@[simp] theorem field_apply (x : Rows (Entry V m s)) (p : Tuple V s × Tuple V s)
    (S : Layer V m) : field x p S.val = x (S,p) := by
  unfold field
  rw [dite_eq_left S.property]

omit [DecidableEq V] in
theorem count_nonneg (V : Type*) [Fintype V] (m : ℕ) : 0 ≤ count V m := Nat.cast_nonneg _

omit [DecidableEq V] in
theorem count_pos (hm : m ≤ Fintype.card V) : 0 < count V m := by
  unfold count
  apply Nat.cast_pos.mpr
  rw [card_pos, powersetCard_nonempty, card_univ]
  exact hm

omit [DecidableEq V] in
theorem scale_sq (V : Type*) [Fintype V] (m i : ℕ) :
    (scale V m i)^2 = count V m / count V i :=
  Real.sq_sqrt (div_nonneg (count_nonneg _ _) (count_nonneg _ _))

theorem beta_sq (m i t : ℕ) :
    (beta m i t)^2 = max (1 - ((t+1 : ℕ) : ℝ) / m) 0 ^ (m-i) :=
  Real.sq_sqrt (pow_nonneg (le_max_right _ _) _)

theorem beta_nonneg (m i t : ℕ) : 0 ≤ beta m i t := Real.sqrt_nonneg _

theorem beta_min (m i t : ℕ) : beta m i (min m t) = beta m i t := by
  by_cases hm : m = 0
  · subst m
    simp [beta]
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz (r : ℕ) (hr : m ≤ r) : max (1 - ((r+1 : ℕ) : ℝ) / m) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr ((one_le_div hp).mpr (Nat.cast_le.mpr (by omega))))
  rcases le_total t m with ht | ht
  · rw [min_eq_right ht]
  · unfold beta
    rw [min_eq_left ht, hz m le_rfl, hz t ht]

omit [DecidableEq V] in
private lemma layer_sum (j : ℕ) (g : Layer V j → ℝ) (f : Finset V → ℝ)
    (h : ∀ S, g S = f S.val) :
    (∑ S, g S) = ∑ S ∈ (univ : Finset V).powersetCard j, f S := by
  refine sum_bij' (fun S _ => S.val) (fun S hS => ⟨S,(mem_powersetCard.mp hS).2⟩)
    (fun S _ => mem_powersetCard.mpr ⟨subset_univ _,S.property⟩)
    (fun _ _ => mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun S _ => h S)

omit [DecidableEq V] in
private lemma count_mul_energy (j : ℕ) (f : Finset V → ℝ) :
    count V j * DeletionStep.energy univ j f =
      ∑ S ∈ (univ : Finset V).powersetCard j, f S ^ 2 := by
  unfold count DeletionStep.energy
  by_cases hc : ((univ : Finset V).powersetCard j).card = 0
  · rw [card_eq_zero.mp hc]
    simp
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hc)

omit [DecidableEq V] in

theorem norm_formula (y : Rows (Entry V i s)) (a : ℝ)
    (F : Tuple V s × Tuple V s → Finset V → ℝ)
    (h : ∀ e : Entry V i s, y e = a * F e.2 e.1.val) :
    ‖y‖ ^ 2 = count V i * (a^2 * ∑ p, DeletionStep.energy univ i (F p)) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type, sum_comm]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← mul_assoc, mul_comm _ (a^2), mul_assoc, count_mul_energy, mul_sum]
  apply layer_sum
  intro S
  rw [Real.inner_apply, h]
  ring

omit [DecidableEq V] in

theorem norm_sq (x : Rows (Entry V m s)) :
    ‖x‖ ^ 2 = count V m * ∑ p, DeletionStep.energy univ m (field x p) := by
  have h := norm_formula x 1 (field x) (by
    rintro ⟨S,p⟩
    rw [one_mul]
    exact (field_apply x p S).symm)
  simpa only [one_pow, one_mul] using h

theorem average_norm_sq (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (hb : ∀ x (e : Entry V i s),
      B x e = scale V m i * HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) :
    ‖B x‖ ^ 2 = count V m *
      ∑ p, DeletionStep.energy univ i (HighDegree.average univ m (field x p)) := by
  rw [norm_formula (B x) (scale V m i)
    (fun p => HighDegree.average univ m (field x p)) (hb x)]
  rw [scale_sq, ← mul_assoc, mul_div_cancel₀ _ (count_pos (hi.trans hm)).ne']

theorem havg (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (hb : ∀ x (e : Entry V i s),
      B x e = scale V m i * HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) : ‖B x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [average_norm_sq hi hm B hb x, norm_sq x]
  apply mul_le_mul_of_nonneg_left _ (count_nonneg _ _)
  exact sum_le_sum fun p _ => HighDegree.contraction hi (by rw [card_univ]; exact hm) (field x p)

theorem high_of_kernel (hm : m ≤ Fintype.card V) (ht : t ≤ m)
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hl : ∀ x (e : Entry V t s),
      L x e = HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) (hz : L x = 0) (p : Tuple V s × Tuple V s) :
    HighDegree.High univ m (t+1) (field x p) := by
  apply (HighDegree.high_iff_average_zero ht (by rw [card_univ]; exact hm) (field x p)).mpr
  intro S hS
  let e : Entry V t s := (⟨S,(mem_powersetCard.mp hS).2⟩,p)
  change HighDegree.average univ m (field x e.2) e.1.val = 0
  rw [← hl x e, hz]
  rfl

theorem hhigh (hi : i ≤ m) (hm : m ≤ Fintype.card V) (ht : t ≤ m)
    (B : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s))
    (L : Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V t s))
    (hb : ∀ x (e : Entry V i s),
      B x e = scale V m i * HighDegree.average univ m (field x e.2) e.1.val)
    (hl : ∀ x (e : Entry V t s),
      L x e = HighDegree.average univ m (field x e.2) e.1.val)
    (x : Rows (Entry V m s)) (hz : L x = 0) : ‖B x‖ ≤ beta m i t * ‖x‖ := by
  have hβ := beta_nonneg m i t
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hβ (norm_nonneg _))).mp
  rw [average_norm_sq hi hm B hb x, mul_pow, beta_sq, norm_sq x, mul_left_comm _ (count V m)]
  apply mul_le_mul_of_nonneg_left _ (count_nonneg _ _)
  exact HighDegree.vector_contraction univ hi (by rw [card_univ]; exact hm)
    (field x) (fun p _ => high_of_kernel hm ht L hl x hz p)

end
end LayerNorm

end

section

open Finset BoundaryDecay HarmonicFill

namespace PatternDecay

abbrev Layer (α : Type*) [Fintype α] (s : ℕ) :=
  ↥((univ : Finset α).powersetCard s)

variable {α κ Ω O : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  [Fintype Ω] [Fintype O]

omit [DecidableEq α] in
lemma layer_nonempty {s : ℕ} (h : s ≤ Fintype.card α) : Nonempty (Layer α s) := by
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr (show s ≤ (univ : Finset α).card by simpa)
  exact ⟨⟨A,hA⟩⟩

omit [DecidableEq α] in
lemma layer_card {s : ℕ} (A : Layer α s) : A.val.card = s :=
  (mem_powersetCard.mp A.property).2

lemma boundary_le {s : ℕ} (w : Equiv.Perm α) (A : Layer α s) :
    (boundary w A.val).card ≤ s :=
  (card_le_card sdiff_subset).trans (card_image_le.trans (layer_card A).le)

theorem ordered_weight_le (w : Equiv.Perm α) (s : ℕ)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * s ≤ Fintype.card α) :
    (∑ p : Layer α s × O, weight w p.1.val) ≤
      (Fintype.card (Layer α s × O) : ℝ) * (4/5)^s := by
  have base : (∑ A : Layer α s, weight w A.val) ≤
      (Fintype.card (Layer α s) : ℝ) * (4/5)^s := by
    have h := boundary_decay w s hfix hsize
    rw [← sum_attach _ (weight w)] at h
    simpa only [Layer, Fintype.card_coe, univ_eq_attach] using h
  rw [Fintype.sum_prod_type_right]
  change (∑ _ : O, ∑ A : Layer α s, weight w A.val) ≤ _
  rw [sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card (Layer α s) : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left base (by positivity)

abbrev Slots (κ : Type*) [Fintype κ] (k : ℕ) :=
  Fin (Fintype.card κ - k) ⊕ Fin k

theorem reindexed_decay [Nonempty O] (w : Equiv.Perm α)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * Fintype.card κ ≤ Fintype.card α)
    (e : Ω ≃ Layer α (Fintype.card κ) × O) (k : Ω → ℕ)
    (hk : ∀ a, k a = (boundary w (e a).1.val).card)
    (inp out : ∀ a, Slots κ (k a) ≃ κ)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ x, f x ≠ 0 → Function.Injective x) :
    (∑ x : κ ↪ α, ((∑ a, pattern (inp a) (out a) f x) / (Fintype.card Ω : ℝ)) ^ 2) ≤
      ((4/5 : ℝ)^Fintype.card κ)^2 * ∑ x : κ ↪ α, f x ^ 2 := by
  have hs : Nonempty (Layer α (Fintype.card κ)) := layer_nonempty (by omega)
  have hne : (univ : Finset Ω).Nonempty := by
    obtain ⟨A⟩ := hs
    exact ⟨e.symm (A, Classical.arbitrary O), mem_univ _⟩
  have hm (a : Ω) (_ : a ∈ (univ : Finset Ω)) : 3 * k a ≤ Fintype.card α - Fintype.card κ := by
    rw [hk]
    have h := boundary_le w (e a).1
    omega
  have hw : (∑ a, (1/2 : ℝ)^k a) ≤
      ((univ : Finset Ω).card : ℝ) * (4/5)^Fintype.card κ := by
    rw [card_univ, Fintype.card_congr e]
    refine le_trans ?_ (ordered_weight_le (O := O) w _ hfix hsize)
    rw [← e.sum_comp (fun p => weight w p.1.val)]
    exact le_of_eq (sum_congr rfl (fun a _ => by rw [hk]; rfl))
  have bound := averaged_patterns_sq_le hf hz univ hne k inp out hm _ hw
  rw [card_univ] at bound
  exact restrict_sq_le f (fun x => (∑ a, pattern (inp a) (out a) f x) /
    (Fintype.card Ω : ℝ)) _ hz bound

omit [DecidableEq α] [DecidableEq κ] in
noncomputable def enumerate (A : Layer α (Fintype.card κ)) : κ ≃ ↥A.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, layer_card])

noncomputable def orderedTuple (p : Layer α (Fintype.card κ) × Equiv.Perm κ) :
    κ ↪ α where
  toFun i := (enumerate p.1 (p.2 i)).val
  inj' _ _ h := p.2.injective ((enumerate p.1).injective (Subtype.ext h))

def entries (a : κ ↪ α) : Finset α := univ.image a

omit [DecidableEq κ] in
lemma entries_ordered (p : Layer α (Fintype.card κ) × Equiv.Perm κ) :
    entries (orderedTuple p) = p.1.val := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact (enumerate p.1 (p.2 i)).property
  · intro ha
    let b : ↥p.1.val := ⟨a,ha⟩
    refine mem_image.mpr ⟨p.2.symm ((enumerate p.1).symm b), mem_univ _, ?_⟩
    change (enumerate p.1 (p.2 (p.2.symm ((enumerate p.1).symm b)))).val = a
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

omit [DecidableEq κ] in
lemma ordered_bijective :
    Function.Bijective (orderedTuple (κ := κ) (α := α)) := by
  constructor
  · rintro ⟨A,σ⟩ ⟨B,τ⟩ he
    have he' := congrArg entries he
    rw [entries_ordered, entries_ordered] at he'
    have hAB : A = B := Subtype.ext he'
    subst B
    have hστ : σ = τ := by
      apply Equiv.ext
      intro i
      apply (enumerate A).injective
      exact Subtype.ext (congrArg (fun a : κ ↪ α => a i) he)
    rw [hστ]
  · intro a
    let A : Layer α (Fintype.card κ) := ⟨entries a, mem_powersetCard.mpr
      ⟨subset_univ _, (card_image_of_injective _ a.injective).trans card_univ⟩⟩
    let r : κ → ↥A.val := fun i => ⟨a i, mem_image_of_mem a (mem_univ i)⟩
    let t := (enumerate A).symm ∘ r
    have ht : Function.Injective t := by
      intro i j he
      exact a.injective (congrArg Subtype.val ((enumerate A).symm.injective he))
    let σ : Equiv.Perm κ := Equiv.ofBijective t ht.bijective_of_finite
    refine ⟨(A,σ), ?_⟩
    apply Function.Embedding.ext
    intro i
    change (enumerate A ((enumerate A).symm (r i))).val = a i
    rw [Equiv.apply_symm_apply]

noncomputable def tupleEquiv :
    (κ ↪ α) ≃ Layer α (Fintype.card κ) × Equiv.Perm κ :=
  (Equiv.ofBijective orderedTuple ordered_bijective).symm

omit [DecidableEq κ] in
lemma tupleEquiv_entries (a : κ ↪ α) :
    entries a = (tupleEquiv a).1.val := by
  have h : orderedTuple (tupleEquiv a) = a := tupleEquiv.symm_apply_apply a
  exact (congrArg entries h).symm.trans (entries_ordered _)

theorem embedding_decay (w : Equiv.Perm α)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * Fintype.card κ ≤ Fintype.card α)
    (inp out : ∀ X : κ ↪ α, Slots κ (boundary w (entries X)).card ≃ κ)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ x, f x ≠ 0 → Function.Injective x) :
    (∑ x : κ ↪ α, ((∑ X, pattern (inp X) (out X) f x) /
      (Fintype.card (κ ↪ α) : ℝ)) ^ 2) ≤
      ((4/5 : ℝ)^Fintype.card κ)^2 * ∑ x : κ ↪ α, f x ^ 2 := by
  refine reindexed_decay w hfix hsize tupleEquiv
    (fun X => (boundary w (entries X)).card) ?_ inp out hf hz
  intro X
  rw [tupleEquiv_entries]

omit [Fintype α] in
private theorem order_prefix (X : κ ↪ α) {k : ℕ} (hk : k ≤ Fintype.card κ)
    {D : Finset α} (hD : D ⊆ entries X)
    (e : Fin (Fintype.card κ - k) ≃ ↥D) :
    ∃ p : Slots κ k ≃ κ, ∀ j, X (p (.inl j)) = (e j).val := by
  have ex (j : Fin (Fintype.card κ - k)) : ∃ i, X i = (e j).val := by
    obtain ⟨i, _, he⟩ := mem_image.mp (hD (e j).property)
    exact ⟨i,he⟩
  choose a ha using ex
  have ia : Function.Injective a := by
    intro i j he
    exact e.injective (Subtype.ext ((ha i).symm.trans ((congrArg X he).trans (ha j))))
  let C := (univ.image a)ᶜ
  have hc : C.card = k := by
    unfold C
    rw [card_compl, card_image_of_injective _ ia, card_univ, Fintype.card_fin]
    omega
  let b : Fin k ≃ ↥C := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hc])
  let p : Slots κ k → κ := Sum.elim a (fun j => (b j).val)
  have hne (i : Fin (Fintype.card κ - k)) (j : Fin k) : a i ≠ (b j).val := by
    intro h
    exact mem_compl.mp (b j).property (mem_image.mpr ⟨i,mem_univ _,h⟩)
  have hp : Function.Bijective p := by
    apply (Fintype.bijective_iff_injective_and_card p).mpr
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (ia h)
      · exact False.elim (hne i j h)
      · exact False.elim (hne j i h.symm)
      · exact congrArg Sum.inr (b.injective (Subtype.ext h))
    · simp only [Slots, Fintype.card_sum, Fintype.card_fin]
      omega
  exact ⟨Equiv.ofBijective p hp,ha⟩

omit [Fintype α] in

theorem overlap_orderings (w : Equiv.Perm α) (X : κ ↪ α) :
    ∃ inp out : Slots κ (boundary w (entries X)).card ≃ κ,
      (∀ j, X (inp (.inl j)) = w (X (out (.inl j)))) ∧
      (∀ j, w (X (out (.inr j))) ∉ entries X) := by
  let Z : κ ↪ α := X.trans w.toEmbedding
  let D := entries Z ∩ entries X
  let k := (boundary w (entries X)).card
  have him : entries Z = (entries X).image w := by
    unfold entries
    rw [image_image]
    rfl
  have hc : k + D.card = Fintype.card κ := by
    unfold k boundary D
    rw [← him, card_sdiff_add_card_inter, entries, card_image_of_injective _ Z.injective, card_univ]
  have hk : k ≤ Fintype.card κ := by omega
  let e : Fin (Fintype.card κ - k) ≃ ↥D := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe]; omega)
  obtain ⟨inp,hi⟩ := order_prefix X hk inter_subset_right e
  obtain ⟨out,ho⟩ := order_prefix Z hk inter_subset_left e
  refine ⟨inp,out,fun j => (hi j).trans (ho j).symm,?_⟩
  intro j hj
  have hm : Z (out (.inr j)) ∈ D :=
    mem_inter.mpr ⟨mem_image_of_mem Z (mem_univ _),hj⟩
  obtain ⟨i, he⟩ := e.surjective ⟨_,hm⟩
  have h : Z (out (.inl i)) = Z (out (.inr j)) := (ho i).trans (congrArg Subtype.val he)
  exact Sum.inl_ne_inr (out.injective (Z.injective h))

end PatternDecay

end

section

open Finset PatternDecay BoundaryDecay HarmonicFill

namespace Conjugation

def Balanced {A B : Type*} (p : A → B) : Prop :=
  ∀ b c, ∃ e : Equiv.Perm A, ∀ a, p a = b ↔ p (e a) = c

theorem sum_balanced {A B : Type*} [Fintype A] [Fintype B] {p : A → B}
    (hp : Balanced p) (f : B → ℝ) :
    (∑ a, f (p a)) = (Fintype.card A : ℝ) * ((∑ b, f b) / (Fintype.card B : ℝ)) := by
  classical
  cases isEmpty_or_nonempty A with
  | inl h => simp
  | inr h =>
    let b₀ := p (Classical.arbitrary A)
    let c := Fintype.card {a // p a = b₀}
    have card (b : B) : Fintype.card {a // p a = b} = c := by
      obtain ⟨e, he⟩ := hp b b₀
      exact Fintype.card_congr (e.subtypeEquiv he)
    have eq (g : B → ℝ) : (∑ a, g (p a)) = (c : ℝ) * ∑ b, g b := by
      rw [← Fintype.sum_fiberwise' p g, mul_sum]
      apply sum_congr rfl
      intro b _
      rw [sum_const, card_univ, nsmul_eq_mul, card b]
    have count := eq (fun _ => 1)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at count
    have hb : 0 < (Fintype.card B : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty B from ⟨b₀⟩)
    rw [eq, count, mul_assoc, ← mul_div_assoc, mul_comm (Fintype.card B : ℝ),
        mul_div_cancel_right₀ _ hb.ne']

variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

def imageTuple (x : κ ↪ α) (h : Equiv.Perm α) : κ ↪ α := x.trans h.toEmbedding

omit [DecidableEq α] [DecidableEq κ] in
theorem image_balanced (x : κ ↪ α) : Balanced (imageTuple x) := by
  intro X Y
  obtain ⟨p,hp⟩ := ExtendTuples.extend X Y
  let e : Equiv.Perm (Equiv.Perm α) :=
    { toFun := fun h => h.trans p
      invFun := fun h => h.trans p.symm
      left_inv := by intro h; ext; simp
      right_inv := by intro h; ext; simp }
  refine ⟨e, fun h => ?_⟩
  constructor
  · intro he
    apply Function.Embedding.ext
    intro i
    change p (imageTuple x h i) = Y i
    rw [he, hp]
  · intro he
    apply Function.Embedding.ext
    intro i
    apply p.injective
    rw [hp]
    exact congrArg (fun z : κ ↪ α => z i) he

abbrev Fiber (x X : κ ↪ α) := {h : Equiv.Perm α // imageTuple x h = X}

omit [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] in
lemma fiber_apply {x X : κ ↪ α} (h : Fiber x X) (i : κ) : h.val (x i) = X i :=
  congrArg (fun y : κ ↪ α => y i) h.property

def rightChange (x X : κ ↪ α) (p : Equiv.Perm α) (hp : ∀ i, p (x i) = x i) :
    Equiv.Perm (Fiber x X) where
  toFun h := ⟨p.symm.trans h.val, by
    apply Function.Embedding.ext
    intro i
    change h.val (p.symm (x i)) = X i
    rw [show p.symm (x i) = x i from p.symm_apply_eq.mpr (hp i).symm, fiber_apply]⟩
  invFun h := ⟨p.trans h.val, by
    apply Function.Embedding.ext
    intro i
    change h.val (p (x i)) = X i
    rw [hp, fiber_apply]⟩
  left_inv h := by apply Subtype.ext; ext; simp
  right_inv h := by apply Subtype.ext; ext; simp

section Free

variable {ι : Type*}

def free (x X : κ ↪ α) (u : ι ↪ α) (hu : ∀ i, u i ∉ entries X) (h : Fiber x X) :
    ι ↪ ↥(entries x)ᶜ where
  toFun i := ⟨h.val.symm (u i), by
    apply mem_compl.mpr
    intro hm
    obtain ⟨j, _, hj⟩ := mem_image.mp hm
    apply hu i
    refine mem_image.mpr ⟨j,mem_univ _,?_⟩
    rw [← fiber_apply h j, hj, Equiv.apply_symm_apply]⟩
  inj' i j he := u.injective (h.val.symm.injective (congrArg Subtype.val he))

omit [DecidableEq κ] in
theorem free_balanced [Fintype ι] (x X : κ ↪ α) (u : ι ↪ α)
    (hu : ∀ i, u i ∉ entries X) : Balanced (free x X u hu) := by
  intro y z
  obtain ⟨p, hfix, hp⟩ := ExtendTuples.extend_away (entries x) y z
  let e := rightChange x X p (fun i => hfix _ (mem_image_of_mem x (mem_univ i)))
  refine ⟨e, fun h => ?_⟩
  have he (i : ι) : (free x X u hu (e h) i).val = p (free x X u hu h i).val := rfl
  constructor
  · intro eq
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    rw [he, eq, hp]
  · intro eq
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    apply p.injective
    rw [← he, eq, hp]

end Free

def conjugate (w h : Equiv.Perm α) (x : κ ↪ α) : κ → α :=
  fun i => h.symm (w (h (x i)))

section Conditional
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

omit [DecidableEq κ] [DecidableEq J] in

theorem fiber_sum (w : Equiv.Perm α) (x X : κ ↪ α) (inp out : J ⊕ ι ≃ κ)
    (hfixed : ∀ j, X (inp (.inl j)) = w (X (out (.inl j))))
    (hfree : ∀ i, w (X (out (.inr i))) ∉ entries X)
    {f : (κ → α) → ℝ} (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    (∑ h : Fiber x X, f (conjugate w h.val x)) =
      (Fintype.card (Fiber x X) : ℝ) * pattern inp out f x := by
  let u : ι ↪ α := ⟨fun i => w (X (out (.inr i))), fun _ _ h =>
    Sum.inr.inj (out.injective (X.injective (w.injective h)))⟩
  have hu : ∀ i, u i ∉ entries X := hfree
  let F (z : ι ↪ ↥(entries x)ᶜ) :=
    row out f (splitTuple inp α x).1 (fun i => (z i).val)
  rw [pattern_eq_average hz inp out x x.injective]
  refine Eq.trans ?_ (sum_balanced (free_balanced x X u hu) F)
  apply sum_congr rfl
  intro h _
  apply congrArg f
  apply (splitTuple out α).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    change h.val.symm (w (h.val (x (out (.inl j))))) = x (inp (.inl j))
    rw [fiber_apply, ← hfixed, ← fiber_apply h (inp (.inl j)), Equiv.symm_apply_apply]
  · funext i
    change h.val.symm (w (h.val (x (out (.inr i))))) =
      h.val.symm (w (X (out (.inr i))))
    rw [fiber_apply]

end Conditional

noncomputable def conjugateMean (w : Equiv.Perm α) (f : (κ → α) → ℝ) (x : κ ↪ α) : ℝ :=
  (∑ h : Equiv.Perm α, f (conjugate w h x)) / (Fintype.card (Equiv.Perm α) : ℝ)

omit [DecidableEq κ] in

theorem mean_eq (w : Equiv.Perm α) (x : κ ↪ α)
    (inp out : ∀ X : κ ↪ α, Slots κ (boundary w (entries X)).card ≃ κ)
    (hord : ∀ X, (∀ j, X (inp X (.inl j)) = w (X (out X (.inl j)))) ∧
      (∀ j, w (X (out X (.inr j))) ∉ entries X))
    {f : (κ → α) → ℝ} (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    conjugateMean w f x =
    (∑ X, pattern (inp X) (out X) f x) / (Fintype.card (κ ↪ α) : ℝ) := by
  let G (X : κ ↪ α) := pattern (inp X) (out X) f x
  have hs : (∑ h : Equiv.Perm α, f (conjugate w h x)) = ∑ h, G (imageTuple x h) := by
    rw [← Fintype.sum_fiberwise (imageTuple x) (fun h => f (conjugate w h x)),
        ← Fintype.sum_fiberwise' (imageTuple x) G]
    apply sum_congr rfl
    intro X _
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact fiber_sum w x X (inp X) (out X) (hord X).1 (hord X).2 hz
  have hpos : (Fintype.card (Equiv.Perm α) : ℝ) ≠ 0 := by positivity
  rw [conjugateMean, hs, sum_balanced (image_balanced x) G, mul_comm, mul_div_cancel_right₀ _ hpos]

theorem conjugation_sq_le (w : Equiv.Perm α)
    (hfix : 2 * (fixed w).card ≤ Fintype.card α)
    (hsize : 100 * Fintype.card κ ≤ Fintype.card α)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    (∑ x : κ ↪ α, (conjugateMean w f x) ^ 2) ≤
      ((4/5 : ℝ) ^ Fintype.card κ) ^ 2 * ∑ x : κ ↪ α, f x ^ 2 := by
  choose inp out hord using (overlap_orderings (κ := κ) w)
  refine le_trans ?_ (embedding_decay w hfix hsize inp out hf hz)
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  rw [mean_eq w x inp out hord hz]

def replaceEntry (x : κ ↪ α) (i : κ) (a : ↥(available x i)) : κ ↪ α where
  toFun := Function.update x i a.val
  inj' := by
    have hne (j : κ) (hji : j ≠ i) : x j ≠ a.val := fun h =>
      mem_compl.mp a.property (mem_image.mpr ⟨j, mem_erase.mpr ⟨hji, mem_univ _⟩, h⟩)
    intro j k h
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · exact hk.symm
      · simp [hk, (hne k hk).symm] at h
    · by_cases hk : k = i
      · subst k
        simp [hj, hne j hj] at h
      · apply x.injective
        simpa [hj,hk] using h

def TupleHarmonic (f : (κ ↪ α) → ℝ) : Prop :=
  ∀ (x : κ ↪ α) (i : κ), ∑ a : ↥(available x i), f (replaceEntry x i a) = 0

noncomputable def zeroExtend (f : (κ ↪ α) → ℝ) (z : κ → α) : ℝ := by
  classical
  exact if h : Function.Injective z then f ⟨z,h⟩ else 0

omit [Fintype α] [DecidableEq κ] in
lemma extend_apply (f : (κ ↪ α) → ℝ) (x : κ ↪ α) : zeroExtend f x = f x := by
  simp [zeroExtend,x.injective]

def conjugateInput (w h : Equiv.Perm α) (x : κ ↪ α) : κ ↪ α :=
  ((x.trans h.toEmbedding).trans w.symm.toEmbedding).trans h.symm.toEmbedding

noncomputable def avgAction (w : Equiv.Perm α) (f : (κ ↪ α) → ℝ) (x : κ ↪ α) : ℝ :=
  (∑ h : Equiv.Perm α, f (conjugateInput w h x)) / (Fintype.card (Equiv.Perm α) : ℝ)

end Conjugation

end

end BabaiDiameter

namespace BabaiDiameter

section

open Finset LowDegree
namespace SupersetMap

variable {V : Type*} [Fintype V] [DecidableEq V] {m i : ℕ}

theorem count_supersets (hi : i ≤ m) (A : Layer V i) :
    (((univ : Finset V).powersetCard m).filter (fun S => A.val ⊆ S)).card =
      (Fintype.card V - i).choose (m-i) := by
  have hc : ((univ : Finset V) \ A.val).card = Fintype.card V - i := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, A.property]
  rw [← hc, ← card_powersetCard]
  refine card_bij' (fun S _ => S \ A.val) (fun R _ => R ∪ A.val) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h, ha⟩ := mem_filter.mp hS
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    · rw [card_sdiff_of_subset ha, (mem_powersetCard.mp h).2, A.property]
  · intro R hR
    obtain ⟨hr, hcard⟩ := mem_powersetCard.mp hR
    have hd : Disjoint R A.val :=
      disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hr hx)).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hd, hcard, A.property, Nat.sub_add_cancel hi]
  · intro S hS
    exact sdiff_union_of_subset (mem_filter.mp hS).2
  · intro R hR
    have hr := (mem_powersetCard.mp hR).1
    ext x
    rw [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,
      fun hx => ⟨Or.inl hx, (mem_sdiff.mp (hr hx)).2⟩⟩

end SupersetMap

end

section

open Finset
namespace PrefixMixing
variable {A G C I J α : Type*} [Fintype A]

lemma exceptional {c p δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (E : A → ℝ)
    (h0 : ∀ x, 0 ≤ E x) (hE : c * ∑ x, E x ≤ p * δ^2) :
    c * (∑ x, if δ^2 < E x then (1 : ℝ) else 0) ≤ p := by
  apply le_of_mul_le_mul_right _ (pow_pos hδ 2)
  rw [mul_assoc, sum_mul]
  apply le_trans _ hE
  apply mul_le_mul_of_nonneg_left _ hc
  apply sum_le_sum
  intro x _
  split
  · rw [one_mul]; exact le_of_lt ‹_›
  · rw [zero_mul]; exact h0 x

variable [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α] [Fintype G] [Fintype C]

theorem harmonic_mixing (W : Walk G A (I → α)) (D : Cells W C)
    (X : A → J → α) (w : G → Equiv.Perm α)
    (hprefix : ∀ g x j, X (W.p g x) j = w g (X x j))
    (hs : ∀ g z, W.s g z = postperm I (w g) z)
    (Z : A → (I → α) → (I → α) → ℝ)
    (c p δ lam r R : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : A, c) = 1)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hrate : lam + δ ≤ r^2)
    (hE : c * ∑ x, frobSq (D.matrix (fun g => postperm I (w g)) x - Z x) ≤ p * δ^2)
    (hZ : ∀ x (v : (I → α) → ℝ), harmonic X x v → form (Z x) v ≤ lam * sq v)
    (q : ℕ) {f : A → (I → α) → ℝ} (hf : Walk.GoodTest (harmonic X) f)
    (hf1 : ∀ x z, |f x z| ≤ 1) (hf2 : ∀ x, sq (f x) ≤ R^2)
    (μ : A → (I → α) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z) (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |(W.step^[q] f) x z|) ≤
      (∑ x, |(∑ z, μ x z) - c|) / 2 + (q : ℝ) * p + r^q * R := by
  let s := fun g => postperm I (w g)
  let E := fun x => frobSq (D.matrix s x - Z x)
  let bad := fun x => δ^2 < E x
  let _ : DecidablePred bad := fun x => inferInstanceAs (Decidable (δ^2 < E x))
  have h0 (x : A) : 0 ≤ E x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsmall (x : A) (hx : ¬ bad x) (v : (I → α) → ℝ) (hv : harmonic X x v) :
      ∑ t, D.wt x t * sq (D.action s x v t) ≤ r^2 * sq v := by
    change D.energy s x v ≤ _
    rw [D.energy_eq_form]
    have hb := form_bound (D.matrix s x - Z x) v δ hδ.le (le_of_not_gt hx)
    rw [form_sub] at hb
    have h := mul_le_mul_of_nonneg_right hrate
      (show 0 ≤ sq v from sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [hb, h, hZ x v hv]
  have hwalk := W.mean_test_bound bad (harmonic X) (harmonic_zero X)
    (harmonic_step W X w hprefix hs) D.wt D.Y (D.action s) D.wt_nonneg D.wt_one
    (D.pairing s hs) r R hr hR hsmall q hf hf1 hf2 μ hμ hprob c hc hc1
  apply hwalk.trans
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (exceptional hc hδ E h0 hE) (Nat.cast_nonneg q))) le_rfl

end PrefixMixing

end

section

open Finset Conjugation BoundaryDecay HarmonicFill

namespace Mixture

variable {α κ Ω : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]

theorem bound (w : Ω → Equiv.Perm α) (b : Ω → ℝ) (hb : ∀ j, 0 ≤ b j)
    (ht : ∑ j, b j ≤ 1)
    (hfix : ∀ j, b j ≠ 0 → 2 * (fixed (w j)).card ≤ Fintype.card α)
    (hsize : 100 * Fintype.card κ ≤ Fintype.card α)
    {f : (κ → α) → ℝ} (hf : Harmonic f) (hz : ∀ z, f z ≠ 0 → Function.Injective z) :
    (∑ j, b j * (∑ z : κ ↪ α, f z * conjugateMean (w j) f z)) ≤
      (4/5 : ℝ) ^ Fintype.card κ * ∑ z : κ ↪ α, f z ^ 2 := by
  let E := ∑ z : κ ↪ α, f z ^ 2
  let a := (4/5 : ℝ) ^ Fintype.card κ
  have hE : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ a := by unfold a; positivity
  have hright := mul_nonneg ha hE
  calc
    _ ≤ ∑ j, b j * (a * E) := by
      apply sum_le_sum
      intro j _
      by_cases hj : b j = 0
      · simp [hj]
      apply mul_le_mul_of_nonneg_left _ (hb j)
      have hs : (∑ z : κ ↪ α, f z * conjugateMean (w j) f z)^2 ≤ (a * E)^2 := by
        calc
          _ ≤ E * ∑ z : κ ↪ α, (conjugateMean (w j) f z)^2 :=
            sum_mul_sq_le_sq_mul_sq univ (fun z : κ ↪ α => f z) (conjugateMean (w j) f)
          _ ≤ E * (a^2 * E) :=
            mul_le_mul_of_nonneg_left (conjugation_sq_le (w j) (hfix j hj) hsize hf hz) hE
          _ = _ := by ring
      exact (le_abs_self _).trans ((sq_le_sq.mp hs).trans_eq (abs_of_nonneg hright))
    _ = (∑ j, b j) * (a * E) := (sum_mul _ _ _).symm
    _ ≤ 1 * (a * E) := mul_le_mul_of_nonneg_right ht hright
    _ = _ := one_mul _

end Mixture

end

section

namespace Complement
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {i s : ℕ}

def outside (x : Fin i ↪ V) : Finset V := (univ.image x)ᶜ

def restrict (x : Fin i ↪ V) (f : (Fin s → V) → ℝ)
    (z : Fin s → ↥(outside x)) : ℝ := f (fun a => (z a).val)

theorem card (x : Fin i ↪ V) : Fintype.card ↥(outside x) = Fintype.card V - i := by
  rw [Fintype.card_coe, outside, card_compl, card_image_of_injective _ x.injective,
    card_univ, Fintype.card_fin]

theorem mem_outside {x : Fin i ↪ V} {a : V} :
    a ∈ outside x ↔ ∀ j, a ≠ x j := by
  simp [outside, eq_comm]

variable {x : Fin i ↪ V} {f : (Fin s → V) → ℝ}

omit [DecidableEq V] in
private theorem valid_of_ne
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f)
    {z : Fin s → V} (hz : f z ≠ 0) : PrefixMixing.valid x z := by
  by_contra h
  exact hz (hf.1 _ h)

theorem support
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f) :
    ∀ z, restrict x f z ≠ 0 → Function.Injective z := by
  intro z hz a b hab
  have h := valid_of_ne hf (z := fun t => (z t).val) hz
  exact h.1 (congrArg Subtype.val hab)

theorem harmonic
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f) :
    HarmonicFill.Harmonic (restrict x f) := by
  intro j z
  let u : Fin s → V := fun t => (z t).val
  calc
    _ = ∑ a ∈ outside x, f (Function.update u j a) := by
      refine sum_bij' (fun a _ => a.val) (fun a ha => ⟨a,ha⟩)
        (fun a _ => a.property) (fun _ _ => mem_univ _) (fun _ _ => rfl)
        (fun _ _ => rfl) ?_
      intro a _
      unfold restrict
      apply congrArg f
      funext t
      by_cases h : t = j <;> simp [h, u]
    _ = ∑ a, f (Function.update u j a) := by
      apply sum_subset (subset_univ _)
      intro a _ ha
      by_contra hne
      apply ha
      apply mem_outside.mpr
      intro k
      simpa only [Function.update_self] using (valid_of_ne hf hne).2 j k
    _ = 0 := hf.2 u j

theorem sq_eq
    (hf : PrefixMixing.harmonic (fun x : Fin i ↪ V => (x : Fin i → V)) x f) :
    (∑ z : Fin s ↪ ↥(outside x), restrict x f z ^ 2) = PrefixMixing.sq f := by
  classical
  let lift (z : Fin s ↪ ↥(outside x)) : Fin s → V := fun k => (z k).val
  let S := univ.image lift
  have hS : (∑ z ∈ S, f z ^ 2) = ∑ z : Fin s ↪ ↥(outside x), restrict x f z ^ 2 := by
    unfold S
    rw [sum_image]
    · rfl
    · intro a _ b _ h
      exact Function.Embedding.ext fun k => Subtype.ext (congrFun h k)
  rw [← hS, PrefixMixing.sq]
  apply sum_subset (subset_univ _)
  intro z _ hz
  have h0 : f z = 0 := by
    by_contra hne
    have hv := valid_of_ne hf hne
    let v : Fin s ↪ ↥(outside x) :=
      ⟨fun k => ⟨z k, mem_outside.mpr (hv.2 k)⟩,
        fun _ _ h => hv.1 (congrArg Subtype.val h)⟩
    exact hz (mem_image.mpr ⟨v, mem_univ _, rfl⟩)
  rw [h0, zero_pow (by decide : 2 ≠ 0)]

end
end Complement

end

section

open Finset LowDegree LayerNorm
namespace SupersetMap
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {m i s : ℕ}

def avg (V : Type*) [Fintype V] [DecidableEq V] (m i s : ℕ) (b : ℝ) :
    Rows (Entry V m s) →ₗ[ℝ] Rows (Entry V i s) where
  toFun f := WithLp.toLp 2 (fun e =>
    (b / (Fintype.card V - i).choose (m-i)) *
      ∑ P : Layer V m, if e.1.val ⊆ P.val then f (P,e.2) else 0)
  map_add' x y := by
    ext e
    simp only [PiLp.add_apply, ← mul_add, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro P _
    split <;> simp
  map_smul' r x := by
    ext e
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    rw [mul_left_comm r]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro P _
    split <;> simp

theorem commutes {G : Type*} [Fintype G] (w : G → ℝ) (a : G → Equiv.Perm V)
    (b : ℝ) (x : Rows (Entry V m s)) :
    walk w (fun g => onEntry i s (a g)) (avg V m i s b x) =
      avg V m i s b (walk w (fun g => onEntry m s (a g)) x) :=
  supersets_intertwine w a _ (b / (Fintype.card V - i).choose (m-i)) (fun _ _ => rfl) x

theorem avg_apply (hi : i ≤ m) (b : ℝ) (x : Rows (Entry V m s)) (e : Entry V i s) :
    avg V m i s b x e = b * HighDegree.average univ m (field x e.2) e.1.val := by
  change (b / (Fintype.card V - i).choose (m-i)) *
    (∑ P : Layer V m, if e.1.val ⊆ P.val then x (P,e.2) else 0) = _
  unfold HighDegree.average
  dsimp only
  rw [count_supersets hi e.1, sum_filter, div_mul_eq_mul_div, ← mul_div_assoc]
  congr 2
  symm
  apply sum_bij (fun S hS => (⟨S,(mem_powersetCard.mp hS).2⟩ : Layer V m))
  · exact fun _ _ => mem_univ _
  · exact fun _ _ _ _ h => congrArg Subtype.val h
  · exact fun P _ => ⟨P.val,mem_powersetCard.mpr ⟨subset_univ _, P.property⟩,rfl⟩
  · intro S hS
    rw [field, dite_eq_left (mem_powersetCard.mp hS).2]

theorem unscaled (hi : i ≤ m) (x : Rows (Entry V m s)) (e : Entry V i s) :
    avg V m i s 1 x e = HighDegree.average univ m (field x e.2) e.1.val := by
  rw [avg_apply hi, one_mul]

theorem avg_smul (hi : i ≤ m) (b : ℝ) (f : Rows (Entry V m s)) :
    avg V m i s b f = b • avg V m i s 1 f := by
  ext e
  rw [avg_apply hi, PiLp.smul_apply, unscaled hi]
  rfl

theorem scaled_bound {D : ℕ} (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hs : 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (hinv : ∀ g, w g⁻¹ = w g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖)
    (f : Rows (Entry V m s)) :
    ‖walk (centeredWeight w) (onEntry i s) (avg V m i s (scale V m i) f)‖ ≤
        max ξ (beta m i (D-2*s)) * ‖f‖ := by
  let t := min m (D-2*s)
  have ht : t ≤ m := min_le_left _ _
  have hd : t + 2*s ≤ D := by unfold t; omega
  let B := avg V m i s (scale V m i)
  let L := avg V m t s 1
  have h1 := havg hi hm B (avg_apply hi _)
  have h2 := hhigh hi hm ht B L (avg_apply hi _) (unscaled ht)
  rw [← beta_min m i (D-2*s)]
  exact probability_layer_bound hd hn w hw hone hinv B L
    (commutes (centeredWeight w) id _) (commutes (centeredWeight w) id _)
    hξ hmix h1 h2 f

def meanSq {j : ℕ} (f : Rows (Entry V j s)) : ℝ := ‖f‖^2 / count V j

theorem lemma_six {D : ℕ} (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hs : 2*s ≤ D) (hn : D ≤ Fintype.card V)
    (w : Equiv.Perm V → ℝ) (hw : ∀ g, 0 ≤ w g) (hone : ∑ g, w g = 1)
    (hinv : ∀ g, w g⁻¹ = w g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk w (onTuple D) u‖ ≤ ξ * ‖u‖)
    (f : Rows (Entry V m s)) :
    meanSq (walk (centeredWeight w) (onEntry i s) (avg V m i s 1 f)) ≤
        (max ξ (beta m i (D-2*s)))^2 * meanSq f := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (scaled_bound hi hm hs hn w hw hone hinv hξ hmix f) 2
  rw [avg_smul hi, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    scale_sq, mul_pow, div_mul_eq_mul_div, mul_div_assoc] at h
  unfold meanSq
  rw [← mul_div_assoc, le_div_iff₀ (count_pos hm), mul_comm _ (count V m)]
  exact h

end
end SupersetMap

end

section

open Finset LowDegree LayerNorm SupersetMap PrefixMixing

namespace MatrixTransfer
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {i s m D : ℕ}

def layerEquiv (V : Type*) [Fintype V] (i : ℕ) :
    PatternDecay.Layer V (Fintype.card (Fin i)) ≃ Layer V i where
  toFun S := ⟨S.val, (PatternDecay.layer_card S).trans (Fintype.card_fin i)⟩
  invFun S := ⟨S.val,mem_powersetCard.mpr ⟨subset_univ _,
    S.property.trans (Fintype.card_fin i).symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def ord (V : Type*) [Fintype V] [DecidableEq V] (i : ℕ) :
    Tuple V i ≃ Layer V i × Equiv.Perm (Fin i) :=
  PatternDecay.tupleEquiv.trans ((layerEquiv V i).prodCongr (Equiv.refl _))

def index (x : Tuple V i) : Layer V i := (ord V i x).1

theorem index_val (x : Tuple V i) : (index x).val = univ.image x :=
  (PatternDecay.tupleEquiv_entries x).symm

omit [DecidableEq V] in
lemma card_layer : (Fintype.card (Layer V i) : ℝ) = count V i := by
  rw [← Fintype.card_congr (layerEquiv V i)]
  simp [PatternDecay.Layer,count]

lemma mean_index (c : ℝ) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (f : Layer V i → ℝ) :
    c * ∑ x : Tuple V i, f (index x) = (∑ S, f S) / count V i := by
  have hc : (Fintype.card (Equiv.Perm (Fin i)) : ℝ) * c * count V i = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_congr (ord V i),
      Fintype.card_prod, Nat.cast_mul, card_layer] at hc1
    exact Eq.trans (by ring) hc1
  have hn : count V i ≠ 0 := by intro he; rw [he, mul_zero] at hc; exact zero_ne_one hc
  unfold index
  rw [Equiv.sum_comp (ord V i) (fun p => f p.1), Fintype.sum_prod_type_right]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  apply (eq_div_iff hn).mpr
  calc
    _ = ((Fintype.card (Equiv.Perm (Fin i)) : ℝ) * c * count V i) * ∑ S, f S := by ring
    _ = _ := by rw [hc,one_mul]

def block (E : Rows (Entry V i s)) (S : Layer V i) (z t : Fin s → V) : ℝ :=
  if hz : Function.Injective z then
    if ht : Function.Injective t then E (S,⟨z,hz⟩,⟨t,ht⟩) else 0
  else 0

lemma inj_sum (f : (Fin s → V) → ℝ) (g : Tuple V s → ℝ)
    (hi : ∀ z : Tuple V s, f z = g z)
    (hz : ∀ z, ¬ Function.Injective z → f z = 0) :
    (∑ z, f z) = ∑ z, g z := by
  let u := fun z : Tuple V s => (z : Fin s → V)
  have he : (∑ z ∈ univ.image u, f z) = ∑ z, g z := by
    rw [sum_image]
    · exact sum_congr rfl fun z _ => hi z
    · exact fun _ _ _ _ h => Function.Embedding.ext (congrFun h)
  rw [← he]
  symm
  apply sum_subset (subset_univ _)
  intro z _ hn
  exact hz z (fun h => hn (mem_image.mpr ⟨⟨z,h⟩,mem_univ _,rfl⟩))

lemma block_norm (E : Rows (Entry V i s)) :
    (∑ S, frobSq (block E S)) = ‖E‖^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro S _
  rw [Fintype.sum_prod_type]
  unfold frobSq
  apply inj_sum
  · intro z
    apply inj_sum
    · intro t
      simp [block,z.injective,t.injective,pow_two]
    · intro t ht
      simp [block,ht]
  · intro z hz
    simp [block,hz]

theorem mean_block (E : Rows (Entry V i s)) (c : ℝ)
    (hc1 : (∑ _x : Tuple V i, c) = 1) :
    c * ∑ x : Tuple V i, frobSq (block E (index x)) = meanSq E := by
  rw [mean_index c hc1 (fun S => frobSq (block E S)), block_norm]
  rfl

def relabel (i : ℕ) (σ : Equiv.Perm V → ℝ) (M : Rows (Entry V m s)) :=
  walk σ (onEntry i s) (avg V m i s 1 M)

theorem centered_entry (σ : Equiv.Perm V → ℝ) (M : Rows (Entry V m s)) (e : Entry V i s) :
    relabel i (centeredWeight σ) M e =
      relabel i σ M e - relabel i (uniformWeight _) M e := by
  simp only [relabel,walk_apply,centeredWeight,sub_mul,sum_sub_distrib]

def prefixRow (x : Tuple V i) : Fin i → V := x

theorem form_congr (x : Tuple V i) (v : (Fin s → V) → ℝ) (hv : harmonic prefixRow x v)
    (M N : (Fin s → V) → (Fin s → V) → ℝ)
    (h : ∀ z t : Tuple V s, M z t = N z t) : form M v = form N v := by
  unfold form
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro t _
  by_cases hz : Function.Injective z
  · by_cases ht : Function.Injective t
    · rw [show M z t = N z t from h ⟨z,hz⟩ ⟨t,ht⟩]
    · simp [hv.1 t (fun h => ht h.1)]
  · simp [hv.1 z (fun h => hz h.1)]

variable {G C : Type*} [Fintype G] [Fintype C]

theorem field_mixing (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2*s ≤ D)
    (hn : D ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (M : Rows (Entry V m s))
    (W : Walk G (Tuple V i) (Fin s → V)) (J : Cells W C) (w : G → Equiv.Perm V)
    (hpref : ∀ g x j, W.p g x j = w g (x j))
    (hsuf : ∀ g z, W.s g z = postperm (Fin s) (w g) z)
    (hmat : ∀ x (z t : Tuple V s), J.matrix (fun g => postperm (Fin s) (w g)) x z t =
        relabel i σ M (index x,z,t))
    (c p δ lam r R : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hrate : lam + δ ≤ r^2)
    (hnum : (max ξ (beta m i (D-2*s)))^2 * meanSq M ≤ p * δ^2)
    (hZ : ∀ x : Tuple V i, ∀ v : (Fin s → V) → ℝ, harmonic prefixRow x v →
      form (block (relabel i (uniformWeight _) M) (index x)) v ≤ lam * PrefixMixing.sq v)
    (q : ℕ) {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1) (hf2 : ∀ x, PrefixMixing.sq (f x) ≤ R^2)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z) (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |(W.step^[q] f) x z|) ≤
      (∑ x, |(∑ z, μ x z) - c|) / 2 + (q : ℝ) * p + r^q * R := by
  let R₁ := J.matrix (fun g => postperm (Fin s) (w g))
  let E := relabel i (centeredWeight σ) M
  let Z := fun x : Tuple V i => R₁ x - block E (index x)
  refine harmonic_mixing W J prefixRow w hpref hsuf Z c p δ lam r R hc hc1 hδ hr hR hrate
    ?_ ?_ q hf hf1 hf2 μ hμ hprob
  · change c * ∑ x, frobSq (R₁ x - (R₁ x - block E (index x))) ≤ _
    simp only [sub_sub_cancel]
    rw [mean_block E c hc1]
    exact (lemma_six hi hm hs hn σ hσ hone hinv hξ hmix M).trans hnum
  · intro x v hv
    apply le_trans _ (hZ x v hv)
    apply le_of_eq
    apply form_congr x v hv
    intro z t
    simp only [Z,R₁,Pi.sub_apply,hmat,block,z.injective,t.injective,↓reduceDIte,
      E,centered_entry]
    exact sub_sub_cancel (relabel i σ M (index x,z,t)) (relabel i (uniformWeight _) M (index x,z,t))

end
end MatrixTransfer

end

section

open Finset LowDegree LayerNorm SupersetMap PrefixMixing MatrixTransfer
open BoundaryDecay Conjugation

namespace ConditionalMixing
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {i s m D : ℕ}
variable {G C Ω : Type*} [Fintype G] [Fintype C] [Fintype Ω]

structure Quotients (Ω : Type*) [Fintype Ω] (Z : Rows (Entry V i s)) (a : ℝ) where
  diag : Tuple V i → ℝ
  diagonal : ∀ x, diag x ≤ a
  perm : ∀ x : Tuple V i, Ω → Equiv.Perm ↥(Complement.outside x)
  mass : Tuple V i → Ω → ℝ
  nonneg : ∀ x j, 0 ≤ mass x j
  total : ∀ x, ∑ j, mass x j ≤ 1
  few : ∀ x j, mass x j ≠ 0 → 2 * (fixed (perm x j)).card ≤ Fintype.card V - i
  expansion : ∀ x : Tuple V i, ∀ v : (Fin s → V) → ℝ, harmonic prefixRow x v →
    form (block Z (index x)) v = diag x * PrefixMixing.sq v +
      ∑ j, mass x j * ∑ z : Fin s ↪ ↥(Complement.outside x),
        Complement.restrict x v z * conjugateMean (perm x j) (Complement.restrict x v) z

theorem invariant_bound {a : ℝ} {Z : Rows (Entry V i s)}
    (Q : Quotients Ω Z a) (hsize : 100*s ≤ Fintype.card V - i)
    (x : Tuple V i) (v : (Fin s → V) → ℝ) (hv : harmonic prefixRow x v) :
    form (block Z (index x)) v ≤ (a + (4/5 : ℝ)^s) * PrefixMixing.sq v := by
  have hb := Mixture.bound (Q.perm x) (Q.mass x) (Q.nonneg x) (Q.total x)
    (fun j hj => by rw [Complement.card]; exact Q.few x j hj)
    (by rw [Fintype.card_fin, Complement.card]; exact hsize)
    (Complement.harmonic hv) (Complement.support hv)
  rw [Fintype.card_fin, Complement.sq_eq hv] at hb
  rw [Q.expansion x v hv, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Q.diagonal x)
    (sum_nonneg fun _ _ => sq_nonneg _)) hb

omit [DecidableEq V] in
theorem bounded_sq {f : (Fin s → V) → ℝ} (hf : ∀ z, |f z| ≤ 1) :
    PrefixMixing.sq f ≤ (Fintype.card V : ℝ)^s := by
  calc
    _ ≤ ∑ _z : Fin s → V, (1 : ℝ) := by
      apply sum_le_sum
      intro z _
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf z) 2
    _ = _ := by simp

omit [DecidableEq V] in

theorem stochastic_sq (M : Rows (Entry V m s))
    (hm : m ≤ Fintype.card V)
    (hpos : ∀ S z t, 0 ≤ M (S,z,t)) (hrow : ∀ S z, ∑ t, M (S,z,t) = 1) :
    meanSq M ≤ (Fintype.card V : ℝ)^s := by
  have hb (S : Layer V m) (z : Tuple V s) : ∑ t, (M (S,z,t))^2 ≤ 1 := by
    rw [← hrow S z]
    apply sum_le_sum
    intro t ht
    rw [pow_two]
    apply mul_le_of_le_one_right (hpos S z t)
    exact (single_le_sum (f := fun a => M (S,z,a)) (fun a _ => hpos S z a) ht).trans_eq
      (hrow S z)
  have hcount : (Fintype.card (Tuple V s) : ℝ) ≤ (Fintype.card V : ℝ)^s := by
    have le := Fintype.card_le_of_injective (fun z : Tuple V s => (z : Fin s → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    rw [Fintype.card_fun, Fintype.card_fin] at le
    exact_mod_cast le
  unfold meanSq
  rw [div_le_iff₀ (count_pos hm), ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _S : Layer V m, ∑ _z : Tuple V s, (1 : ℝ) := by
      apply sum_le_sum
      intro S _
      rw [Fintype.sum_prod_type]
      apply sum_le_sum
      intro z _
      simpa only [Real.inner_apply, pow_two] using hb S z
    _ = (Fintype.card (Tuple V s) : ℝ) * count V m := by
      rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul,
        mul_one, card_layer, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (count_nonneg _ _)

theorem mean_test (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2*s ≤ D)
    (hn : D ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (M : Rows (Entry V m s))
    (W : Walk G (Tuple V i) (Fin s → V)) (J : Cells W C) (w : G → Equiv.Perm V)
    (hpref : ∀ g x j, W.p g x j = w g (x j))
    (hsuf : ∀ g z, W.s g z = postperm (Fin s) (w g) z)
    (hmat : ∀ x (z t : Tuple V s), J.matrix (fun g => postperm (Fin s) (w g)) x z t =
        relabel i σ M (index x,z,t))
    (c p δ a r : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hrate : a + (4/5 : ℝ)^s + δ ≤ r^2)
    (hnum : (max ξ (beta m i (D-2*s)))^2 * (Fintype.card V : ℝ)^s ≤ p * δ^2)
    (hpos : ∀ S z t, 0 ≤ M (S,z,t)) (hrow : ∀ S z, ∑ t, M (S,z,t) = 1)
    (Q : Quotients Ω (relabel i (uniformWeight _) M) a)
    (hsize : 100*s ≤ Fintype.card V - i)
    (q : ℕ) {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z) (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |(W.step^[q] f) x z|) ≤
      (∑ x, |(∑ z, μ x z) - c|) / 2 + (q : ℝ) * p + r^q * Real.sqrt ((Fintype.card V : ℝ)^s) := by
  apply field_mixing hi hm hs hn σ hσ hone hinv hξ hmix M W J w hpref hsuf hmat
    c p δ (a + (4/5 : ℝ)^s) r _ hc hc1 hδ hr (Real.sqrt_nonneg _) hrate
    _ (invariant_bound Q hsize) q hf hf1 _ μ hμ hprob
  · exact (mul_le_mul_of_nonneg_left (stochastic_sq M hm hpos hrow) (sq_nonneg _)).trans hnum
  · intro x
    rw [Real.sq_sqrt (by positivity)]
    exact bounded_sq (hf1 x)

end
end ConditionalMixing

end

section

namespace CentralizerGraph
open Finset

variable {V : Type*} [DecidableEq V] {b m : ℕ}

def leaving (E : Finset (V × V)) (v : V) := E.filter fun e => e.1 = v
def entering (E : Finset (V × V)) (v : V) := E.filter fun e => e.2 = v

def outside (E : Finset (V × V)) (A : Finset V) :=
  ((A.biUnion (leaving E)).image Prod.snd) \ A

end CentralizerGraph

end

section

open Finset
namespace RotationBound

variable {d k : ℕ}
abbrev Family (k d : ℕ) := Fin k → Fin d → Fin d → ℝ

def Orthonormal (A : Family k d) : Prop :=
  ∀ i j, (∑ a, ∑ b, A i a b * A j a b) = if i = j then 1 else 0

def rows (A : Family k d) (i j : Fin k) (a c : Fin d) :=
  ∑ b, A i a b * A j c b

def cols (A : Family k d) (i j : Fin k) (a c : Fin d) :=
  ∑ e, A j e a * A i e c

def energy (A : Family k d) :=
  ∑ i, ∑ j, ∑ a, ∑ c, (rows A i j a c - cols A i j a c)^2

private def P (A : Family k d) (a c b e : Fin d) :=
  ∑ i, A i a b * A i e c

private def gram (A : Family k d) (b e : Fin d) :=
  ∑ i, ∑ a, A i a b * A i a e

end RotationBound

end

section

open Finset
namespace HarmonicSwap

variable {ι α : Type*} [DecidableEq ι]

noncomputable def diff (T : Finset ι) (F : Finset ι → ℝ) : ℝ :=
  ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * F R

lemma diff_insert {i : ι} {T : Finset ι} (hi : i ∉ T) (F : Finset ι → ℝ) :
    diff (insert i T) F = diff T (fun R => F (insert i R)) - diff T F := by
  unfold diff
  rw [sum_powerset_insert hi, card_insert_of_notMem hi, sub_eq_add_neg, add_comm,
      ← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro R hR
    have hiR : i ∉ R := notMem_mono (mem_powerset.mp hR) hi
    rw [card_insert_of_notMem hiR, Nat.add_sub_add_right]
  · apply sum_congr rfl
    intro R hR
    have hRT := card_le_card (mem_powerset.mp hR)
    rw [show T.card + 1 - R.card = T.card - R.card + 1 by omega, pow_succ,
        mul_neg_one, neg_mul]

theorem sum_diff (A : Finset ι) (F : Finset ι → ℝ) :
    ∑ T ∈ A.powerset, diff T F = F A := by
  induction A using Finset.induction_on generalizing F with
  | empty => simp [diff]
  | @insert i A hi ih =>
    rw [sum_powerset_insert hi]
    have h : (∑ T ∈ A.powerset, diff (insert i T) F) =
        ∑ T ∈ A.powerset, (diff T (fun R => F (insert i R)) - diff T F) := by
      apply sum_congr rfl
      intro T hT
      exact diff_insert (notMem_mono (mem_powerset.mp hT) hi) F
    rw [h, sum_sub_distrib, ih, ih, add_sub_cancel]

def mix (x y : ι → α) (R : Finset ι) : ι → α :=
  fun i => if i ∈ R then x i else y i

theorem sum_mixed (A : Finset ι) (f : (ι → α) → ℝ) (x y : ι → α) :
    ∑ T ∈ A.powerset, diff T (fun R => f (mix x y R)) = f (mix x y A) :=
  sum_diff A _

theorem sum_masked [Fintype ι] (A : Finset ι) (f : (ι → α) → ℝ) (x y : ι → α) :
    (∑ T ∈ (univ : Finset ι).powerset,
      if T ⊆ A then diff T (fun R => f (mix x y R)) else 0) =
    f (mix x y A) := by
  have eq : (univ : Finset ι).powerset.filter (fun T => T ⊆ A) = A.powerset := by
    ext T
    simp
  rw [← sum_filter, eq, sum_mixed]

omit [DecidableEq ι] in
private lemma diff_congr {T : Finset ι} {F G : Finset ι → ℝ}
    (h : ∀ R ⊆ T, F R = G R) : diff T F = diff T G := by
  apply sum_congr rfl
  intro R hR
  rw [h R (mem_powerset.mp hR)]

theorem diff_swap {T : Finset ι} {i : ι} (hi : i ∈ T)
    (f : (ι → α) → ℝ) (x y : ι → α) :
    diff T (fun R => f (mix (Function.update x i (y i)) (Function.update y i (x i)) R)) =
      -diff T (fun R => f (mix x y R)) := by
  let F := fun R => f (mix x y R)
  let G := fun R => f (mix (Function.update x i (y i)) (Function.update y i (x i)) R)
  have left : diff (T.erase i) (fun R => G (insert i R)) = diff (T.erase i) F := by
    apply diff_congr
    intro R hR
    have h : i ∉ R := notMem_mono hR (notMem_erase i T)
    apply congrArg f
    funext j
    by_cases hj : j = i
    · subst j; simp [mix, h]
    · simp [mix, hj]
  have right : diff (T.erase i) G = diff (T.erase i) (fun R => F (insert i R)) := by
    apply diff_congr
    intro R hR
    have h : i ∉ R := notMem_mono hR (notMem_erase i T)
    apply congrArg f
    funext j
    by_cases hj : j = i
    · subst j; simp [mix, h]
    · simp [mix, hj]
  change diff T G = -diff T F
  rw [← insert_erase hi, diff_insert (notMem_erase i T), diff_insert (notMem_erase i T),
    left, right, neg_sub]

def swapEntry (i : ι) (p : α × (ι → α)) : α × (ι → α) :=
  (p.2 i, Function.update p.2 i p.1)

lemma swapEntry_twice (i : ι) (p : α × (ι → α)) : swapEntry i (swapEntry i p) = p := by
  simp [swapEntry, Function.update_idem]

def Allowed (T : Finset ι) (i : ι) (x : ι → α) (p : α × (ι → α)) : Prop :=
  Function.Injective p.2 ∧
  (∀ j ∈ T, j ≠ i → p.1 ≠ x j) ∧
  (∀ j ∈ T, ∀ k, Function.update x i p.1 j ≠ p.2 k)

lemma swapEntry_allowed {T : Finset ι} {i : ι} (hi : i ∈ T)
    {x : ι → α} {p : α × (ι → α)} (hp : Allowed T i x p) :
    Allowed T i x (swapEntry i p) := by
  obtain ⟨hY, hx, hd⟩ := hp
  have ha (k : ι) : p.1 ≠ p.2 k := by simpa using hd i hi k
  have hb (j : ι) (hj : j ∈ T) (hji : j ≠ i) (k : ι) : x j ≠ p.2 k := by
    simpa [hji] using hd j hj k
  unfold Allowed swapEntry
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro j k he
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i
      · exact hki.symm
      · exact False.elim (ha k (by simpa [hki] using he))
    · by_cases hki : k = i
      · subst k
        exact False.elim (ha j (by simpa [hji] using he.symm))
      · exact hY (by simpa [hji, hki] using he)
  · intro j hj hji
    exact (hb j hj hji i).symm
  · intro j hj k
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i
      · subst k; simpa using (ha i).symm
      · simpa [hki] using (show p.2 i ≠ p.2 k from fun he => hki (hY he.symm))
    · by_cases hki : k = i
      · subst k; simpa [hji] using (hx j hj hji).symm
      · simpa [hji, hki] using hb j hj hji k

variable [Fintype ι] [Fintype α]

noncomputable def pairs (T : Finset ι) (i : ι) (x : ι → α) :
    Finset (α × (ι → α)) := by
  classical
  exact univ.filter (Allowed T i x)

theorem sum_swap_zero {T : Finset ι} {i : ι} (hi : i ∈ T)
    (f : (ι → α) → ℝ) (x : ι → α) :
    ∑ p ∈ pairs T i x, diff T (fun R => f (mix (Function.update x i p.1) p.2 R)) = 0 := by
  classical
  have mem (p : α × (ι → α)) : p ∈ pairs T i x ↔ Allowed T i x p := by
    simp [pairs]
  refine sum_involution (fun p _ => swapEntry i p) ?_ ?_ ?_ ?_
  · intro p _
    have h := diff_swap hi f (Function.update x i p.1) p.2
    simp only [Function.update_self, Function.update_idem] at h
    simp only [swapEntry, h, add_neg_cancel]
  · intro p hp _ he
    have h := (mem p |>.mp hp).2.2 i hi i
    rw [Function.update_self] at h
    exact h (congrArg Prod.fst he).symm
  · intro p hp
    exact (mem _).mpr (swapEntry_allowed hi ((mem _).mp hp))
  · intro p _
    exact swapEntry_twice i p

end HarmonicSwap

end

section

namespace ClassField
open LowDegree Finset
variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L] {m s : ℕ}

noncomputable def field (s : ℕ) (a : A → Equiv.Perm V)
    (u : Layer V m → L → A → ℝ) : Rows (Entry V m s) :=
  WithLp.toLp 2 (fun e => ∑ l, ∑ b, ∑ c,
    if onTuple s (a b) e.2.1 = onTuple s (a c) e.2.2 then
      u e.1 l b * u e.1 l c / (∑ k, u e.1 l k) else 0)

omit [Fintype V] in
theorem field_apply (s : ℕ) (a : A → Equiv.Perm V)
    (u : Layer V m → L → A → ℝ) (Q : Layer V m) (z t : Tuple V s) :
    field s a u (Q,z,t) = ∑ l, ∑ b, ∑ c,
      if onTuple s (a b) z = onTuple s (a c) t then
        u Q l b * u Q l c / (∑ k, u Q l k) else 0 := rfl

omit [Fintype V] in
theorem nonneg (s : ℕ) (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (hu : ∀ Q l b, 0 ≤ u Q l b) (Q : Layer V m) (z t : Tuple V s) :
    0 ≤ field s a u (Q,z,t) := by
  rw [field_apply]
  refine sum_nonneg fun l _ => sum_nonneg fun b _ => sum_nonneg fun c _ => ?_
  split
  · exact div_nonneg (mul_nonneg (hu _ _ _) (hu _ _ _))
      (sum_nonneg fun _ _ => hu _ _ _)
  · exact le_rfl

theorem class_mass (v : A → ℝ) :
    (∑ b, ∑ c, v b * v c / (∑ k, v k)) = ∑ k, v k := by
  simp only [← sum_div, ← mul_sum, ← sum_mul]
  by_cases h : (∑ k, v k) = 0
  · simp [h]
  · exact mul_div_cancel_right₀ _ h

theorem row (s : ℕ) (a : A → Equiv.Perm V) (u : Layer V m → L → A → ℝ)
    (hu : ∀ Q l b, 0 ≤ u Q l b) (h1 : ∀ Q, ∑ l, ∑ b, u Q l b = 1)
    (Q : Layer V m) (z : Tuple V s) :
    ∑ t, field s a u (Q,z,t) = 1 := by
  have _ := hu
  simp only [field_apply]
  rw [sum_comm, ← h1 Q]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  refine Eq.trans ?_ (class_mass (u Q l))
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [Equiv.sum_comp (onTuple s (a c))
    (fun y => if onTuple s (a b) z = y then
      u Q l b * u Q l c / (∑ k, u Q l k) else 0)]
  simp

theorem diagonal_mass (v : L → A → ℝ)
    (hv : ∀ l b, v l b = 0 ∨ v l b = 1 / (Fintype.card A : ℝ)) :
    (∑ l, ∑ b, v l b * v l b / (∑ k, v l k)) =
      ((univ.filter (fun l => (∑ k, v l k) ≠ 0)).card : ℝ) / Fintype.card A := by
  classical
  let c := (1 : ℝ) / (Fintype.card A : ℝ)
  let M (l : L) := ∑ k, v l k
  have hmul (l : L) (b : A) : v l b * v l b = c * v l b := by
    rcases hv l b with h | h
    · simp only [h, mul_zero]
    · rw [h]
  have hdiag (l : L) :
      (∑ b, v l b * v l b / (∑ k, v l k)) = if M l ≠ 0 then c else 0 := by
    simp only [hmul, ← sum_div, ← mul_sum]
    change c * M l / M l = _
    by_cases h : M l = 0
    · simp [h]
    · rw [ite_eq_left h, mul_div_cancel_right₀ _ h]
  simp only [hdiag, ← sum_filter, sum_const, nsmul_eq_mul, c, M, ← mul_div_assoc, mul_one]

theorem diagonal_mass_le (v : L → A → ℝ)
    (hv : ∀ l b, v l b = 0 ∨ v l b = 1 / (Fintype.card A : ℝ)) :
    (∑ l, ∑ b, v l b * v l b / (∑ k, v l k)) ≤
      (Fintype.card L : ℝ) / Fintype.card A := by
  rw [diagonal_mass v hv]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)

end ClassField

end

section

namespace ClassWalk
open LowDegree Finset PrefixMixing

variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L]
  {i m s : ℕ}

def move (a : A → Equiv.Perm V) (g : Equiv.Perm V × A) : Equiv.Perm V :=
  g.1.trans (a g.2)

noncomputable def coeff (i m : ℕ) (σ : Equiv.Perm V → ℝ) (x : Tuple V i)
    (h : Equiv.Perm V) (Q : Layer V m) :=
  if (onLayer i h (MatrixTransfer.index x)).val ⊆ Q.val then
    σ h / (Fintype.card V - i).choose (m-i)
  else 0

noncomputable def mass (i : ℕ) (σ : Equiv.Perm V → ℝ) (u : Layer V m → L → A → ℝ)
    (x : Tuple V i) (t : Equiv.Perm V × Layer V m × L) (g : Equiv.Perm V × A) : ℝ :=
  if t.1 = g.1 then coeff i m σ x t.1 t.2.1 * u t.2.1 t.2.2 g.2 else 0

noncomputable def walk (i s : ℕ) (a : A → Equiv.Perm V)
    (σ : Equiv.Perm V → ℝ) (μ : A → ℝ)
    (hσ : ∀ h, 0 ≤ σ h) (hσ1 : ∑ h, σ h = 1)
    (hμ : ∀ b, 0 ≤ μ b) (hμ1 : ∑ b, μ b = 1) :
    Walk (Equiv.Perm V × A) (Tuple V i) (Fin s → V) where
  w g := σ g.1 * μ g.2
  nonneg g := mul_nonneg (hσ _) (hμ _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, hμ1, mul_one, hσ1]
  p g := onTuple i (move a g)
  s g := postperm (Fin s) (move a g)

theorem coeff_nonneg (σ : Equiv.Perm V → ℝ) (hσ : ∀ h, 0 ≤ σ h)
    (x : Tuple V i) (h : Equiv.Perm V) (Q : Layer V m) : 0 ≤ coeff i m σ x h Q := by
  unfold coeff
  split
  · exact div_nonneg (hσ h) (Nat.cast_nonneg _)
  · exact le_rfl

theorem coeff_sum (hi : i ≤ m) (hm : m ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ)
    (x : Tuple V i) (h : Equiv.Perm V) : (∑ Q, coeff i m σ x h Q) = σ h := by
  let P := onLayer i h (MatrixTransfer.index x)
  have hc : ((univ : Finset (Layer V m)).filter (fun Q => P.val ⊆ Q.val)).card =
      (Fintype.card V - i).choose (m-i) := by
    rw [← SupersetMap.count_supersets hi P]
    refine card_bij' (fun Q _ => Q.val)
      (fun S hs => ⟨S,(mem_powersetCard.mp (mem_filter.mp hs).1).2⟩) ?_ ?_ ?_ ?_
    · intro Q hQ
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, Q.property⟩,
        (mem_filter.mp hQ).2⟩
    · intro S hs
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have hp : 0 < (((Fintype.card V - i).choose (m-i)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  unfold coeff
  rw [← sum_filter, sum_const, nsmul_eq_mul, hc, mul_div_cancel₀ _ hp.ne']

omit [Fintype A] in
theorem mass_sum (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (σ : Equiv.Perm V → ℝ) (μ : A → ℝ) (u : Layer V m → L → A → ℝ)
    (hu1 : ∀ Q b, ∑ l, u Q l b = μ b)
    (x : Tuple V i) (g : Equiv.Perm V × A) :
    (∑ t, mass i σ u x t g) = σ g.1 * μ g.2 := by
  rw [Fintype.sum_prod_type_right]
  simp only [mass, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, hu1, ← sum_mul, coeff_sum hi hm]

omit [Fintype A] [Fintype L] in
private lemma mass_info (σ : Equiv.Perm V → ℝ) (u : Layer V m → L → A → ℝ)
    (x : Tuple V i) (t : Equiv.Perm V × Layer V m × L) (g : Equiv.Perm V × A)
    (hg : mass i σ u x t g ≠ 0) :
    t.1 = g.1 ∧ (onLayer i t.1 (MatrixTransfer.index x)).val ⊆ t.2.1.val ∧
      u t.2.1 t.2.2 g.2 ≠ 0 := by
  unfold mass coeff at hg
  split at hg
  · rename_i he
    split at hg
    · rename_i hsub
      exact ⟨he,hsub,fun hz => hg (by rw [hz,mul_zero])⟩
    · simp at hg
  · exact (hg rfl).elim

omit [Fintype A] [Fintype L] in

theorem output_exists (a : A → Equiv.Perm V) (σ : Equiv.Perm V → ℝ)
    (u : Layer V m → L → A → ℝ)
    (ha : ∀ Q l b c, u Q l b ≠ 0 → u Q l c ≠ 0 → ∀ v ∈ Q.val, a b v = a c v)
    (x : Tuple V i) (t : Equiv.Perm V × Layer V m × L) :
    ∃ y : Tuple V i, ∀ g, mass i σ u x t g ≠ 0 → onTuple i (move a g) x = y := by
  by_cases h : ∃ g, mass i σ u x t g ≠ 0
  · obtain ⟨g₀,h₀⟩ := h
    refine ⟨onTuple i (move a g₀) x, fun g hg => ?_⟩
    obtain ⟨he,hsub,hu⟩ := mass_info σ u x t g hg
    obtain ⟨he₀,_,hu₀⟩ := mass_info σ u x t g₀ h₀
    apply Function.Embedding.ext
    intro j
    change a g.2 (g.1 (x j)) = a g₀.2 (g₀.1 (x j))
    rw [← he, ← he₀]
    apply ha _ _ _ _ hu hu₀
    apply hsub
    change t.1 (x j) ∈ (MatrixTransfer.index x).val.map t.1.toEmbedding
    rw [MatrixTransfer.index_val]
    exact mem_map.mpr ⟨x j,mem_image_of_mem _ (mem_univ j),rfl⟩
  · exact ⟨x,fun g hg => (h ⟨g,hg⟩).elim⟩

noncomputable def cells (i m s : ℕ) (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (a : A → Equiv.Perm V) (σ : Equiv.Perm V → ℝ) (μ : A → ℝ)
    (hσ : ∀ h, 0 ≤ σ h) (hσ1 : ∑ h, σ h = 1)
    (hμ : ∀ b, 0 ≤ μ b) (hμ1 : ∑ b, μ b = 1)
    (u : Layer V m → L → A → ℝ) (hu : ∀ Q l b, 0 ≤ u Q l b)
    (hu1 : ∀ Q b, ∑ l, u Q l b = μ b)
    (ha : ∀ Q l b c, u Q l b ≠ 0 → u Q l c ≠ 0 → ∀ v ∈ Q.val, a b v = a c v) :
    Cells (walk i s a σ μ hσ hσ1 hμ hμ1) (Equiv.Perm V × Layer V m × L) where
  mass := mass i σ u
  nonneg x t g := by
    unfold mass
    split
    · exact mul_nonneg (coeff_nonneg σ hσ x _ _) (hu _ _ _)
    · exact le_rfl
  split_mass := mass_sum hi hm σ μ u hu1
  Y x t := Classical.choose (output_exists a σ u ha x t)
  agree x t := Classical.choose_spec (output_exists a σ u ha x t)

end ClassWalk

end

section

open Finset LowDegree PrefixMixing MatrixTransfer ClassWalk
namespace ClassMatrix
noncomputable section

variable {V A L : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L] {i m s : ℕ}

lemma scaled (p x y r : ℝ) : (p*x)*(p*y)/(p*r) = p * (x*y/r) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [show (p*x)*(p*y) = p*(p*(x*y)) by ring, mul_div_mul_left _ _ hp, mul_div_assoc]

variable (a : A → Equiv.Perm V) (σ : Equiv.Perm V → ℝ) (u : Layer V m → L → A → ℝ)
    {W : Walk (Equiv.Perm V × A) (Tuple V i) (Fin s → V)}
    (J : Cells W (Equiv.Perm V × Layer V m × L))
    (hj : J.mass = mass i σ u)

include hj in
lemma weight (x : Tuple V i) (h : Equiv.Perm V) (Q : Layer V m) (l : L) :
    J.wt x (h,Q,l) = coeff i m σ x h Q * ∑ b, u Q l b := by
  unfold Cells.wt
  rw [Fintype.sum_prod_type,hj,sum_eq_single h]
  · simp [mass,mul_sum]
  · intro k _ hk
    simp [mass,Ne.symm hk]
  · simp

omit [Fintype V] [DecidableEq V] [Fintype A] in
lemma same_image (h : Equiv.Perm V) (b c : A) (z t : Tuple V s) :
    postperm (Fin s) (move a (h,b)) z = postperm (Fin s) (move a (h,c)) t ↔
    onTuple s (a b) (onTuple s h z) = onTuple s (a c) (onTuple s h t) :=
  ⟨fun he => Function.Embedding.ext (congrFun he),
   fun he => congrArg (fun u : Tuple V s => (u : Fin s → V)) he⟩

lemma delta_sum {X Y : Type*} [Fintype X] [Fintype Y] (x : X)
    (f : X × Y → ℝ) (hz : ∀ p : X × Y, x ≠ p.1 → f p = 0) :
    ∑ p, f p = ∑ y, f (x,y) := by
  rw [Fintype.sum_prod_type, sum_eq_single x]
  · exact fun _ _ h => sum_eq_zero fun _ _ => hz _ (Ne.symm h)
  · simp

include hj in
lemma class_pair (x : Tuple V i) (h : Equiv.Perm V) (Q : Layer V m) (l : L)
    (z t : Tuple V s) :
    (∑ g, ∑ g', if postperm (Fin s) (move a g) z = postperm (Fin s) (move a g') t then
      J.mass x (h,Q,l) g * J.mass x (h,Q,l) g' / J.wt x (h,Q,l) else 0) =
    coeff i m σ x h Q * ∑ b, ∑ c,
      if onTuple s (a b) (onTuple s h z) = onTuple s (a c) (onTuple s h t) then
        u Q l b * u Q l c / (∑ k, u Q l k) else 0 := by
  rw [delta_sum h, mul_sum]
  case hz => intro p hp; simp [hj,mass,hp]
  apply sum_congr rfl
  intro b _
  rw [delta_sum h, mul_sum]
  case hz => intro p hp; simp [hj,mass,hp]
  apply sum_congr rfl
  intro c _
  rw [weight σ u J hj, hj]
  by_cases he : onTuple s (a b) (onTuple s h z) = onTuple s (a c) (onTuple s h t)
  · rw [ite_eq_left ((same_image a h b c z t).mpr he), ite_eq_left he]
    simp only [mass, ↓reduceIte, scaled]
  · rw [ite_eq_right (mt (same_image a h b c z t).mp he), ite_eq_right he, mul_zero]

include hj in
theorem matrix_eq (x : Tuple V i) (z t : Tuple V s) :
    J.matrix (fun g => postperm (Fin s) (move a g)) x z t =
      relabel i σ (ClassField.field s a u) (index x,z,t) := by
  unfold Cells.matrix relabel
  rw [Fintype.sum_prod_type,walk_apply]
  apply sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type]
  change _ = σ h * (1 / ((Fintype.card V - i).choose (m-i) : ℝ) *
    ∑ Q : Layer V m, if (onLayer i h (index x)).val ⊆ Q.val then
      ClassField.field s a u (Q,onTuple s h z,onTuple s h t) else 0)
  rw [← mul_assoc, mul_one_div, mul_sum]
  apply sum_congr rfl
  intro Q _
  simp only [class_pair a σ u J hj, ← mul_sum]
  unfold coeff
  split
  · rfl
  · rw [zero_mul,mul_zero]

end
end ClassMatrix

end

section

open Finset LowDegree LayerNorm PrefixMixing MatrixTransfer ConditionalMixing
namespace BallMixing
noncomputable section
variable {V A L Ω : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype L]
    [Fintype Ω] {i m s D : ℕ}

def weights (label : Layer V m → A → L) [DecidableEq L] (ν : A → ℝ)
    (Q : Layer V m) (l : L) (b : A) : ℝ := if label Q b = l then ν b else 0

theorem mean_test [DecidableEq L] (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2*s ≤ D)
    (hn : D ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (a : A → Equiv.Perm V) (ν : A → ℝ) (hν : ∀ b, 0 ≤ ν b) (ht : ∑ b, ν b = 1)
    (label : Layer V m → A → L)
    (ha : ∀ Q b d, label Q b = label Q d → ∀ v ∈ Q.val, a b v = a d v)
    (c p δ α r : ℝ) (hc : 0 ≤ c) (hc1 : (∑ _x : Tuple V i, c) = 1)
    (hδ : 0 < δ) (hr : 0 ≤ r) (hrate : α + (4/5 : ℝ)^s + δ ≤ r^2)
    (hnum : (max ξ (beta m i (D-2*s)))^2 * (Fintype.card V : ℝ)^s ≤ p * δ^2)
    (Q : Quotients Ω (relabel i (uniformWeight _)
         (ClassField.field s a (weights label ν))) α)
    (hsize : 100*s ≤ Fintype.card V - i)
    (q : ℕ) {f : Tuple V i → (Fin s → V) → ℝ} (hf : Walk.GoodTest (harmonic prefixRow) f)
    (hf1 : ∀ x z, |f x z| ≤ 1)
    (μ : Tuple V i → (Fin s → V) → ℝ) (hμ : ∀ x z, 0 ≤ μ x z) (hprob : (∑ x, ∑ z, μ x z) = 1) :
    (∑ x, ∑ z, μ x z * |((ClassWalk.walk i s a σ ν hσ hone hν ht).step^[q] f) x z|) ≤
      (∑ x, |(∑ z, μ x z) - c|) / 2 + (q : ℝ) * p + r^q * Real.sqrt ((Fintype.card V : ℝ)^s) := by
  let u := weights label ν
  have hu (P : Layer V m) (l : L) (b : A) : 0 ≤ u P l b := by
    unfold u weights
    split
    · exact hν _
    · exact le_rfl
  have hu1 (P : Layer V m) (b : A) : ∑ l, u P l b = ν b := by simp [u,weights]
  have hu2 (P : Layer V m) : ∑ l, ∑ b, u P l b = 1 := by
    rw [sum_comm]
    simp only [hu1,ht]
  have hag (P : Layer V m) (l : L) (b d : A) (hb : u P l b ≠ 0) (hd : u P l d ≠ 0) :
      ∀ v ∈ P.val, a b v = a d v := by
    have he (j : A) (hj : u P l j ≠ 0) : label P j = l := by
      by_contra hne
      simp [u,weights,hne] at hj
    exact ha P b d ((he b hb).trans (he d hd).symm)
  let J := ClassWalk.cells i m s hi hm a σ ν hσ hone hν ht u hu hu1 hag
  exact ConditionalMixing.mean_test hi hm hs hn σ hσ hone hinv hξ hmix (ClassField.field s a u)
    _ J (ClassWalk.move a) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (ClassMatrix.matrix_eq a σ u J rfl) c p δ α r hc hc1 hδ hr hrate hnum
    (ClassField.nonneg s a u hu) (ClassField.row s a u hu hu2) Q hsize q hf hf1 μ hμ hprob

end
end BallMixing

end

section

open Finset Conjugation LowDegree
namespace InvariantMixture
noncomputable section
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω] {s : ℕ}

def kernel (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V) (z t : Tuple V s) : ℝ :=
  (if z = t then d else 0) + ∑ j, if onTuple s (w j) z = t then b j else 0

theorem row (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V)
    (v : (Fin s → V) → ℝ) (z : Tuple V s) (h : Equiv.Perm V) :
    (∑ t : Tuple V s, kernel d b w (onTuple s h z) (onTuple s h t) * (v z * v t)) =
      d * v z ^ 2 + ∑ j, b j * (v z * v (conjugate (w j) h z)) := by
  have he (j : Ω) (t : Tuple V s) :
      onTuple s (w j) (onTuple s h z) = onTuple s h t ↔
        (onTuple s h).symm (onTuple s (w j) (onTuple s h z)) = t :=
    ((onTuple s h).symm_apply_eq).symm
  simp only [kernel, Equiv.apply_eq_iff_eq, he, add_mul, sum_add_distrib, sum_mul,
    ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [sum_comm, pow_two]
  simp only [sum_ite_eq,mem_univ,↓reduceIte]
  rfl

theorem average (d : ℝ) (b : Ω → ℝ) (w : Ω → Equiv.Perm V)
    (v : (Fin s → V) → ℝ)
    (hi : ∀ h : Equiv.Perm V, ∀ z t : Tuple V s,
      kernel d b w (onTuple s h z) (onTuple s h t) = kernel d b w z t) :
    (∑ z : Tuple V s, ∑ t, kernel d b w z t * (v z * v t)) =
      d * (∑ z : Tuple V s, v z ^ 2) +
        ∑ j, b j * (∑ z : Tuple V s, v z * conjugateMean (w j) v z) := by
  have he (z : Tuple V s) :
      (∑ t, kernel d b w z t * (v z * v t)) =
        d * v z ^ 2 + ∑ j, b j * (v z * conjugateMean (w j) v z) := by
    let T := ∑ t, kernel d b w z t * (v z * v t)
    have hT (h : Equiv.Perm V) : T - d * v z ^ 2 =
        ∑ j, b j * (v z * v (conjugate (w j) h z)) := by
      have hr := row d b w v z h
      simp only [hi] at hr
      exact sub_eq_iff_eq_add'.mpr hr
    have hsum := sum_congr (s₁ := univ) rfl (fun h _ => hT h)
    rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hsum
    have hpos : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    apply sub_eq_iff_eq_add'.mp
    apply mul_left_cancel₀ hpos
    rw [show (∑ t, kernel d b w z t * (v z * v t)) = T from rfl, hsum, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, ← mul_sum, conjugateMean, ← mul_div_assoc, ← mul_div_assoc,
      mul_div_cancel₀ _ hpos]
  simp only [he, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm]

end
end InvariantMixture

end

end BabaiDiameter
