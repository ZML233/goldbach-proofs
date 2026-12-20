import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Common
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Basis
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Valuation

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired

namespace HeightContradiction

open MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Fields

/- Use the top subfield of the function field for LogJac. This keeps the
two differential coordinates independent of the ambient ultrafield. -/
abbrev Plane := (⊤ : IntermediateField ℚ K)

def pair : Fin 2 → Plane := ![⟨XX, by simp [Plane]⟩, ⟨YY, by simp [Plane]⟩]

theorem pair_basis : IsTranscendenceBasis ℚ pair := by
  have hi : AlgebraicIndependent ℚ pair := xy_top_independent
  apply hi.isTranscendenceBasis_iff_isAlgebraic.mpr
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  rw [show IntermediateField.adjoin ℚ (Set.range pair) = ⊤ from xy_top_generate]
  infer_instance

abbrev db : Module.Basis (Fin 2) Plane Ω[Plane⁄ℚ] := kaehlerBasis pair_basis

theorem db_coord (D : Derivation ℚ K K) (i : Fin 2)
    (hD : ∀ j : Fin 2, D (pair j) = if j = i then 1 else 0) (p : Plane) :
    (db.repr (KaehlerDifferential.D ℚ Plane p) i : K) = D p := by
  have he : (Algebra.linearMap Plane K).comp (db.coord i) =
      (D.compAlgebraMap Plane).liftKaehlerDifferential := by
    apply db.ext
    intro j
    rw [LinearMap.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
      Algebra.linearMap_apply, show db j = _ from kaehlerBasis_apply pair_basis j,
      Derivation.liftKaehlerDifferential_comp_D, Derivation.compAlgebraMap_apply]
    change algebraMap Plane K _ = D (pair j)
    rw [hD]
    split <;> simp
  have h := LinearMap.congr_fun he (KaehlerDifferential.D ℚ Plane p)
  rw [LinearMap.comp_apply, Module.Basis.coord_apply, Algebra.linearMap_apply,
    Derivation.liftKaehlerDifferential_comp_D, Derivation.compAlgebraMap_apply] at h
  exact h

theorem dlog_coord (D : Derivation ℚ K K) (i : Fin 2)
    (hD : ∀ j : Fin 2, D (pair j) = if j = i then 1 else 0) (p : Plane) :
    (db.repr (dlog ℚ p) i : K) = (p : K)⁻¹ * D p := by
  rw [dlog, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [IntermediateField.coe_mul, IntermediateField.coe_inv, db_coord D i hD]

def coords (z : K × K) : Fin 2 → Plane :=
  ![⟨z.1, by simp [Plane]⟩, ⟨z.2, by simp [Plane]⟩]

theorem log_jac (D₀ D₁ : Derivation ℚ K K) (hD : Standard D₀ D₁ XX YY) (z : K × K) :
    (db.det (fun i => dlog ℚ (coords z i)) : K) =
      jac D₀ D₁ z.1 z.2 / (z.1 * z.2) := by
  rcases hD with ⟨hxx,hxy,hyx,hyy⟩
  have dx : ∀ j : Fin 2, D₀ (pair j) = if j = 0 then 1 else 0 := by
    intro j
    fin_cases j
    · exact hxx
    · exact hxy
  have dy : ∀ j : Fin 2, D₁ (pair j) = if j = 1 then 1 else 0 := by
    intro j
    fin_cases j
    · exact hyx
    · exact hyy
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  have sub_coe : ∀ a b : Plane, ((a - b : Plane) : K) = (a : K) - b := fun _ _ => rfl
  simp only [Module.Basis.toMatrix_apply, sub_coe, IntermediateField.coe_mul,
    dlog_coord D₀ 0 dx, dlog_coord D₁ 1 dy]
  change ((z.1)⁻¹ * D₀ z.1) * ((z.2)⁻¹ * D₁ z.2) -
    ((z.2)⁻¹ * D₀ z.2) * ((z.1)⁻¹ * D₁ z.1) = _
  rw [jac, div_eq_mul_inv, mul_inv]
  ring

section Valuations
variable {V : Type} [MeasurableSpace V] (A : GloballyValuedField K V) {τ : V → ℝ}

theorem upper (h : A.LogJac ℚ τ) (D₀ D₁ : Derivation ℚ K K)
    (hD : Standard D₀ D₁ XX YY) (T : Finset (K × K)) [Nonempty T]
    (hT : ∀ z ∈ T, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ jac D₀ D₁ z.1 z.2 ≠ 0) :
    ∫ v, (⨆ z : T, menuScore D₀ D₁ (A.abs v) (τ v) z) ∂A.μ ≤ 0 := by
  have h₁ : ∀ z : T, ∀ i, coords z i ≠ 0 := by
    intro z i hp
    have h0 := congrArg (fun p : Plane => (p : K)) hp
    fin_cases i
    · exact (hT z z.property).1 h0
    · exact (hT z z.property).2.1 h0
  have h₂ : ∀ z : T, db.det (fun i => dlog ℚ (coords z i)) ≠ 0 := by
    intro z hp
    obtain ⟨ha,hb,hc⟩ := hT z z.property
    have h0 := congrArg (fun p : Plane => (p : K)) hp
    exact (div_ne_zero hc (mul_ne_zero ha hb)) ((log_jac D₀ D₁ hD z).symm.trans h0)
  have hj := h Plane (Fin 2) pair xy_top_independent xy_top_generate db T
    (fun z => coords z) h₁ h₂
  have he (z : T) (v : V) : A.logJacAt τ db (coords z) v =
      menuScore D₀ D₁ (A.abs v) (τ v) z := by
    rw [GloballyValuedField.logJacAt, menuScore, log_jac D₀ D₁ hD]
    simp only [Fin.forall_fin_two, coords, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [he] at hj
  exact hj

theorem log_step {M : Type} [Field M] (v : AbsoluteValue M ℝ) {a : ℝ}
    (hd : ∀ x : M, Real.log (v x) ≤ 0 ∨ a ≤ Real.log (v x))
    {x : M} (hx : x ≠ 0) (hm : v x ≠ 1) : a ≤ |Real.log (v x)| := by
  rcases lt_or_gt_of_ne hm with hl|hl
  · have hn := (Real.log_neg_iff (v.pos_iff.mpr hx)).mpr hl
    have hi := hd x⁻¹
    rw [map_inv₀, Real.log_inv] at hi
    rw [abs_of_neg hn]
    exact hi.resolve_left (not_le.mpr (neg_pos.mpr hn))
  · have hp := Real.log_pos hl
    exact ((hd x).resolve_left (not_le.mpr hp)).trans (le_abs_self _)

theorem finite_max {ι : Type} [Fintype ι] [Nonempty ι] (μ : Measure V) (f : ι → V → ℝ)
    (hf : ∀ i, Integrable (f i) μ) : Integrable (fun v => ⨆ i, f i v) μ := by
  have h : Integrable (Finset.univ.sup' Finset.univ_nonempty f) μ :=
    Finset.sup'_induction Finset.univ_nonempty f (p := fun g => Integrable g μ)
      (fun _ hi _ hj => hi.sup hj) (fun i _ => hf i)
  convert h using 1
  funext v
  rw [Finset.sup'_apply, Finset.sup'_univ_eq_ciSup]

/- The penalty has integrable support in this quantitative sense, even
without any global integrability of τ. -/
theorem score_integrable (hs : A.Steps τ) (D₀ D₁ : Derivation ℚ K K)
    (z : K × K) (ha : z.1 ≠ 0) (hb : z.2 ≠ 0) :
    Integrable (fun v => menuScore D₀ D₁ (A.abs v) (τ v) z) A.μ := by
  let f := fun v => |Real.log (A.abs v z.1)| + |Real.log (A.abs v z.2)|
  have hf : Integrable f A.μ := (A.integrable _).abs.add (A.integrable _).abs
  have hf₀ (v : V) : 0 ≤ f v := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hi : Integrable (fun v => min (τ v) (f v)) A.μ := by
    apply hf.mono' (hs.meas.min hf.aemeasurable).aestronglyMeasurable
    filter_upwards [hs.nonneg] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hv (hf₀ v))]
    exact min_le_right _ _
  apply ((A.integrable (jac D₀ D₁ z.1 z.2 / (z.1 * z.2))).sub hi).congr
  filter_upwards [hs.nonneg, hs.discrete] with v hv hd
  simp only [Pi.sub_apply, menuScore]
  congr 1
  split
  · next h => simp [f, h.1, h.2, min_eq_right hv]
  · next h =>
      apply min_eq_left
      by_cases hl : A.abs v z.1 = 1
      · have hr : A.abs v z.2 ≠ 1 := fun he => h ⟨hl,he⟩
        exact (log_step (A.abs v) hd hb hr).trans (le_add_of_nonneg_left (abs_nonneg _))
      · exact (log_step (A.abs v) hd ha hl).trans (le_add_of_nonneg_right (abs_nonneg _))

def ell (x : K) (v : V) : ℝ := Real.log (A.abs v x)
def weight (x : K) : ℝ := ∫ v, |ell A x v| ∂A.μ

theorem ell_int (x : K) : Integrable (ell A x) A.μ := A.integrable x
theorem ell_zero (x : K) : ∫ v, ell A x v ∂A.μ = 0 := A.prod_eq x

theorem max_int (x : K) :
    Integrable (fun v => max (ell A x v) 0) A.μ :=
  (ell_int A x).sup (integrable_zero V ℝ A.μ)

theorem max_eq_half (x : K) :
    ∫ v, max (ell A x v) 0 ∂A.μ = weight A x / 2 := by
  have hv (r : ℝ) : max r 0 = (r + |r|) / 2 := by
    rcases le_total 0 r with h|h
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
    · rw [max_eq_right h, abs_of_nonpos h]
      ring
  simp_rw [hv]
  rw [integral_div, integral_add (ell_int A x) (ell_int A x).abs, ell_zero, zero_add]
  rfl

theorem weight_zero {x : K} (h : weight A x ≤ 0) :
    ∀ᵐ v ∂A.μ, ell A x v = 0 := by
  have hn : 0 ≤ᵐ[A.μ] (fun v => |ell A x v|) :=
    Eventually.of_forall fun _ => abs_nonneg _
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (ell_int A x).abs).mp
    (h.antisymm (integral_nonneg_of_ae hn))
  filter_upwards [hz] with v hv using abs_eq_zero.mp hv

def lower (r G U : K) (v : V) : ℝ :=
  ell A U v + max (ell A G v) 0 + max (ell A r v) 0 - |ell A r v| / 4

theorem lower_int (r G U : K) : Integrable (lower A r G U) A.μ :=
  (((ell_int A U).add (max_int A G)).add (max_int A r)).sub ((ell_int A r).abs.div_const 4)

theorem lower_eq (r G U : K) :
    ∫ v, lower A r G U v ∂A.μ = weight A G / 2 + weight A r / 4 := by
  have h₁ : Integrable (fun v => ell A U v + max (ell A G v) 0) A.μ :=
    (ell_int A U).add (max_int A G)
  have h₂ : Integrable (fun v => ell A U v + max (ell A G v) 0 + max (ell A r v) 0) A.μ :=
    h₁.add (max_int A r)
  unfold lower
  rw [integral_sub h₂ ((ell_int A r).abs.div_const 4), integral_add h₁ (max_int A r),
    integral_add (ell_int A U) (max_int A G), ell_zero, max_eq_half, max_eq_half, integral_div]
  unfold weight
  ring

theorem vanish (hs : A.Steps τ) (hj : A.LogJac ℚ τ)
    (hq : ∀ v, ∀ q : ℚ, q ≠ 0 → A.abs v q = 1)
    (D₀ D₁ : Derivation ℚ K K) (hD : Standard D₀ D₁ XX YY)
    (r G U : K) (hm : Menu D₀ D₁ r G U)
    (hr : ∀ᵐ v ∂A.μ, A.abs v r ≠ 1 → τ v ≤ |ell A r v| / 4) :
    (∀ᵐ v ∂A.μ, ell A r v = 0) ∧ (∀ᵐ v ∂A.μ, ell A G v = 0) := by
  obtain ⟨T,hne,ht,hmenu⟩ := hm
  have : Nonempty T := Finset.nonempty_coe_sort.mpr hne
  let f (z : T) (v : V) := menuScore D₀ D₁ (A.abs v) (τ v) z
  have hf (z : T) : Integrable (f z) A.μ :=
    score_integrable A hs D₀ D₁ z (ht _ z.property).1 (ht _ z.property).2.1
  have hl : lower A r G U ≤ᵐ[A.μ] (fun v => ⨆ z : T, f z v) := by
    filter_upwards [hs.nonneg, hr] with v hn hd
    obtain ⟨z,hz,h⟩ := hmenu (A.abs v) (hq v) (A.nonarch v) (τ v) hn hd
    exact Finite.le_ciSup_of_le (f := fun i : T => f i v) ⟨z,hz⟩ h
  have h0 := (integral_mono_ae (lower_int A r G U) (finite_max A.μ f hf) hl).trans
    (upper A hj D₀ D₁ hD T ht)
  rw [lower_eq] at h0
  have hr₀ : 0 ≤ weight A r := integral_nonneg fun _ => abs_nonneg _
  have hg₀ : 0 ≤ weight A G := integral_nonneg fun _ => abs_nonneg _
  exact ⟨weight_zero A (by linarith), weight_zero A (by linarith)⟩

theorem zero_of_bound {x : K} (hb : ∀ᵐ v ∂A.μ, A.abs v x ≤ 1) :
    ∀ᵐ v ∂A.μ, ell A x v = 0 := by
  have hn : 0 ≤ᵐ[A.μ] -ell A x := by
    filter_upwards [hb] with v hv
    exact neg_nonneg.mpr ((Real.log_nonpos_iff ((A.abs v).nonneg _)).mpr hv)
  have h0 : ∫ v, (-ell A x) v ∂A.μ = 0 := by
    simp only [Pi.neg_apply, integral_neg, ell_zero, neg_zero]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (ell_int A x).neg).mp h0
  filter_upwards [hz] with v hv using neg_eq_zero.mp hv

theorem bound_of_zero {x : K} (hz : ∀ᵐ v ∂A.μ, ell A x v = 0) :
    ∀ᵐ v ∂A.μ, A.abs v x ≤ 1 := by
  filter_upwards [hz] with v hv
  exact (Real.log_nonpos_iff ((A.abs v).nonneg _)).mp hv.le

/- Product formula is needed to control cancellations under addition. -/
theorem vanish_adjoin (hq : ∀ v, ∀ q : ℚ, q ≠ 0 → A.abs v q = 1)
    (r G : K) (hr : ∀ᵐ v ∂A.μ, ell A r v = 0) (hg : ∀ᵐ v ∂A.μ, ell A G v = 0)
    {x : K} (hx : x ∈ IntermediateField.adjoin ℚ {r,G}) :
    ∀ᵐ v ∂A.μ, ell A x v = 0 := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with h|h
    · exact h.symm ▸ hr
    · exact (Set.mem_singleton_iff.mp h).symm ▸ hg
  | algebraMap q =>
    apply Eventually.of_forall
    intro v
    change Real.log (A.abs v (q : K)) = 0
    by_cases h : q = 0
    · simp [h]
    · rw [hq v q h, Real.log_one]
  | add x y _ _ hx hy =>
    apply zero_of_bound
    filter_upwards [bound_of_zero A hx, bound_of_zero A hy] with v h k
    exact (A.nonarch v x y).trans (max_le h k)
  | inv x _ hx =>
    filter_upwards [hx] with v h
    unfold ell at *
    rw [map_inv₀, Real.log_inv, h, neg_zero]
  | mul x y _ _ hx hy =>
    apply zero_of_bound
    filter_upwards [bound_of_zero A hx, bound_of_zero A hy] with v h k
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right h ((A.abs v).nonneg _)).trans ((one_mul _).le.trans k)

theorem vanish_all (hq : ∀ v, ∀ q : ℚ, q ≠ 0 → A.abs v q = 1)
    (r G : K) (hi : AlgebraicIndependent ℚ ![r,G])
    (hr : ∀ᵐ v ∂A.μ, ell A r v = 0) (hg : ∀ᵐ v ∂A.μ, ell A G v = 0)
    (x : K) : ∀ᵐ v ∂A.μ, ell A x v = 0 := by
  let F := IntermediateField.adjoin ℚ ({r,G} : Set K)
  have : Countable F := Boundary.countable_field_adjoin ℚ (by simp)
  have hb : ∀ᵐ v ∂A.μ, ∀ y : F, A.abs v (algebraMap F K y) ≤ 1 :=
    ae_all_iff.mpr fun y => bound_of_zero A (vanish_adjoin A hq r G hr hg y.property)
  apply zero_of_bound
  filter_upwards [hb] with v hv using
    v_alg_real_le (A.abs v) (A.nonarch v) hv x (alg_two hi x)

end Valuations

section Height
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ}

/- The scale includes the representative of the fourth root. This gives
divergence directly and controls every generator simultaneously. -/
def scale (x y : E u) (n : ℕ) : ℝ :=
  height (x.rep n) + height (y.rep n) + height (n : ℚ)

theorem scale_top (hu : (u : Filter ℕ) ≤ atTop) (x y : E u) :
    Tendsto (scale x y) u atTop := by
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.mono_left hu)
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [hu (eventually_ge_atTop 1)] with n hn
  apply le_trans (b := height (n : ℚ))
  · have he := height_intCast ℚ (n : ℤ)
    rw [Int.cast_natCast, Int.norm_natCast, max_eq_right (show (1:ℝ) ≤ n by exact_mod_cast hn)] at he
    exact he.ge
  · exact le_add_of_nonneg_left (add_nonneg (height_nonneg _) (height_nonneg _))

def bounded (H : ℕ → ℝ) (x : E u) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in u, height (x.rep n) ≤ C * H n

theorem bounded_of_mk {x : E u} {f : ℕ → ℚ} (hf : Ultrafield.mk f = x)
    (c : ℝ) (h : ∀ᶠ n in u, height (f n) ≤ c * H n) : bounded H x := by
  refine ⟨c, ?_⟩
  filter_upwards [Ultrafield.mk_eq_iff.mp hf, h] with n he hn
  rwa [← he]

theorem bounded_const (hH : Tendsto H u atTop) (q : ℚ) :
    bounded H (algebraMap ℚ (E u) q) := by
  let ι : ℚ →+* E u := Ultrafield.mk.comp (Pi.constRingHom ℕ ℚ)
  have he : Ultrafield.mk (fun _ : ℕ => q) = algebraMap ℚ (E u) q := by
    change ι q = _
    simp
  apply bounded_of_mk he (height q)
  filter_upwards [hH.eventually (eventually_ge_atTop 1)] with n hn
  exact le_mul_of_one_le_right (height_nonneg _) hn

theorem bounded_add (hH : Tendsto H u atTop) {x y : E u} (hx : bounded H x)
    (hy : bounded H y) : bounded H (x + y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have he : Ultrafield.mk (x.rep + y.rep) = x + y := by simp
  apply bounded_of_mk he (Real.log 2 + (a + b))
  filter_upwards [ha,hb,hH.eventually (eventually_ge_atTop 1)] with n hn hm hj
  apply (height_add_le (x.rep n) (y.rep n)).trans
  rw [add_mul, add_mul]
  exact add_le_add (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hj)
    (add_le_add hn hm)

theorem bounded_mul {x y : E u} (hx : bounded H x) (hy : bounded H y) :
    bounded H (x * y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have he : Ultrafield.mk (x.rep * y.rep) = x * y := by simp
  apply bounded_of_mk he (a + b)
  filter_upwards [ha,hb] with n hn hm
  rw [add_mul]
  exact (height_mul_le (x.rep n) (y.rep n)).trans (add_le_add hn hm)

theorem bounded_inv {x : E u} (hx : bounded H x) : bounded H x⁻¹ := by
  obtain ⟨a,ha⟩ := hx
  have he : Ultrafield.mk (x.rep⁻¹) = x⁻¹ := by simp
  apply bounded_of_mk he a
  filter_upwards [ha] with n hn
  simpa only [Pi.inv_apply, height_inv] using hn

def ambient (x y : E u) := IntermediateField.adjoin ℚ ({x,y,t u} : Set (E u))

theorem ambient_height (hu : (u : Filter ℕ) ≤ atTop) (x y : E u)
    (z : E u) (hz : z ∈ ambient x y) : bounded (scale x y) z := by
  have hH := scale_top hu x y
  unfold ambient at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem z h =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl
    · refine ⟨1, Eventually.of_forall ?_⟩
      intro n
      rw [one_mul]
      exact (le_add_of_nonneg_right (height_nonneg _)).trans
        (le_add_of_nonneg_right (height_nonneg _))
    · refine ⟨1, Eventually.of_forall ?_⟩
      intro n
      rw [one_mul]
      exact (le_add_of_nonneg_left (height_nonneg _)).trans
        (le_add_of_nonneg_right (height_nonneg _))
    · apply bounded_of_mk (f := fun n : ℕ => (n : ℚ)) rfl 1
      apply Eventually.of_forall
      intro n
      rw [one_mul]
      exact le_add_of_nonneg_left (add_nonneg (height_nonneg _) (height_nonneg _))
  | algebraMap q => exact bounded_const hH q
  | add _ _ _ _ hx hy => exact bounded_add hH hx hy
  | inv _ _ hx => exact bounded_inv hx
  | mul _ _ _ _ hx hy => exact bounded_mul hx hy

theorem image_inside (φ : K →ₐ[ℚ] E u) (z : K) :
    φ z ∈ ambient (φ XX) (φ YY) := by
  have hz : z ∈ IntermediateField.adjoin ℚ (Set.range ![XX,YY]) := by
    rw [xy_generate]
    exact IntermediateField.mem_top
  induction hz using IntermediateField.adjoin_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    apply IntermediateField.subset_adjoin
    fin_cases j <;> simp
  | algebraMap q =>
    rw [AlgHom.commutes]
    exact IntermediateField.algebraMap_mem _ _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv _ _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

end Height

section Limits
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {M : Type} [Field M]
  {ι : M →+* E u} (Λ : ArithmeticLimit u H (fun _ => ℚ) ι)

theorem rational_image {F : Type} [Field F] (ι : M →+* E u) (σ : F →+* M) :
    ArithmeticLimit.RationalImage u ι σ := by
  intro x
  refine ⟨(ι (σ x)).rep, ?_⟩
  simp

theorem trivial_rat (v : Λ.V) (q : ℚ) (hq : q ≠ 0) : Λ.G.abs v (q : M) = 1 := by
  have hz {z : ℤ} (h : z ≠ 0) : Λ.G.abs v (z : M) = 1 := by
    have hn := Λ.trivial_nat v z.natAbs (Int.natAbs_ne_zero.mpr h)
    rcases Int.natAbs_eq z with he|he
    · rw [he, Int.cast_natCast]
      exact hn
    · rw [he, Int.cast_neg, (Λ.G.abs v).map_neg, Int.cast_natCast]
      exact hn
  rw [Rat.cast_def, map_div₀, hz (Rat.num_ne_zero.mpr hq), Λ.trivial_nat v _ q.den_ne_zero,
    div_one]

/- Absolute logarithms are controlled by the same majorant as the
logarithms. The weighted place sum is twice the affine height. -/
theorem vanish_limit (x : M) (f : ℕ → ℚ)
    (hf : Ultrafield.mk f = ι x)
    (hz : ∀ᵐ v ∂Λ.G.μ, Real.log (Λ.G.abs v x) = 0) :
    Tendsto (fun n => 2 * height (f n) / H n) u (𝓝 0) := by
  let c : (Σ _ : ℕ, Place ℚ) → ℝ := fun z => |Real.log (z.2.abv (f z.1))|
  have hc : ArithmeticLimit.Controlled u Λ.ρ c := by
    obtain ⟨a,ha,hc⟩ := Λ.ctrl hf
    refine ⟨a,ha,?_⟩
    filter_upwards [hc] with n hn
    intro w
    dsimp [c]
    rw [abs_abs]
    exact hn w
  obtain ⟨g,_,hg,ht⟩ := Λ.integral hc
  have he : g =ᵐ[Λ.G.μ] 0 := by
    filter_upwards [hz] with v hv
    have h₁ := (Λ.val_lim v hf).abs
    rw [hv, abs_zero] at h₁
    apply tendsto_nhds_unique (hg v)
    apply h₁.congr'
    exact Eventually.of_forall fun z => by simp only [c, abs_div, abs_of_pos (Λ.scl_pos z)]
  rw [integral_congr_ae he] at ht
  simpa only [c, ArithmeticLimit.abs_log_sum, Pi.zero_apply, integral_zero] using ht

theorem contradiction (x y : E u) (hu : (u : Filter ℕ) ≤ atTop)
    (hx : Tendsto (fun n => 2 * height (x.rep n) / scale x y n) u (𝓝 0))
    (hy : Tendsto (fun n => 2 * height (y.rep n) / scale x y n) u (𝓝 0))
    (hz : Tendsto (fun n : ℕ => 2 * height (n : ℚ) / scale x y n) u (𝓝 0)) : False := by
  have h₀ := (hx.add hy).add hz
  have h₂ : Tendsto (fun _ : ℕ => (2 : ℝ)) u (𝓝 (0 + 0 + 0)) := by
    apply h₀.congr'
    filter_upwards [(scale_top hu x y).eventually (eventually_gt_atTop 0)] with n hn
    rw [← add_div, ← add_div, ← mul_add, ← mul_add]
    exact mul_div_cancel_right₀ 2 hn.ne'
  have he := tendsto_nhds_unique h₂ tendsto_const_nhds
  norm_num at he

theorem fourth_step (v : AbsoluteValue M ℝ) {a : ℝ}
    (hd : ∀ x : M, Real.log (v x) ≤ 0 ∨ a ≤ Real.log (v x))
    (z : M) (hz : z ^ 4 ≠ 0) (hn : v (z ^ 4) ≠ 1) :
    a ≤ |Real.log (v (z ^ 4))| / 4 := by
  have he : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hu : v z ≠ 1 := by
    intro h
    simp [map_pow,h] at hn
  have h := log_step v hd he hu
  rw [map_pow, Real.log_pow, abs_mul]
  norm_num
  linarith

/- The same limit supplies Steps on the ambient field and LogJac on
the rational function field via its inclusion. -/
theorem zero_coordinates [CharZero M] (hJ : Λ.Jacobian) (σ : K →+* M)
    (D₀ D₁ : Derivation ℚ K K) (hD : Standard D₀ D₁ XX YY)
    (r G : K) (U : Kˣ) (hi : AlgebraicIndependent ℚ ![r,G])
    (z : M) (hr : σ r = z ^ 4) (hm : Menu D₀ D₁ r G U) :
    (∀ x : K, ∀ᵐ v ∂Λ.G.μ, Real.log (Λ.G.abs v (σ x)) = 0) ∧
    (∀ᵐ v ∂Λ.G.μ, Real.log (Λ.G.abs v z) = 0) := by
  let A := ArithmeticLimit.restrict Λ.G σ
  obtain ⟨hs,hj⟩ := hJ σ (rational_image ι σ)
  have hq (v : Λ.V) (q : ℚ) (h : q ≠ 0) : A.abs v q = 1 := by
    change Λ.G.abs v (σ (q : K)) = 1
    rw [map_ratCast, trivial_rat Λ v q h]
  have hz : z ^ 4 ≠ 0 := by
    rw [← hr]
    intro he
    exact (show r ≠ 0 from hi.ne_zero 0) (σ.injective (he.trans (map_zero σ).symm))
  have hstep : ∀ᵐ v ∂A.μ, A.abs v r ≠ 1 → Λ.τ v ≤ |ell A r v| / 4 := by
    have hbig := (hJ (RingHom.id M) (rational_image ι (RingHom.id M))).1
    filter_upwards [hbig.discrete] with v hv
    change Λ.G.abs v (σ r) ≠ 1 → Λ.τ v ≤ |Real.log (Λ.G.abs v (σ r))| / 4
    rw [hr]
    exact fourth_step (Λ.G.abs v) hv z hz
  obtain ⟨h₁,h₂⟩ := vanish A hs hj hq D₀ D₁ hD r G U hm hstep
  refine ⟨vanish_all A hq r G hi h₁ h₂,?_⟩
  filter_upwards [h₁] with v hv
  change Real.log (Λ.G.abs v (σ r)) = 0 at hv
  rw [hr, map_pow, Real.log_pow] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by norm_num)

end Limits
end HeightContradiction

open HeightContradiction in
theorem arithmetic (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (φ : K →ₐ[ℚ] E u) (D₀ D₁ : Derivation ℚ K K) (hD : Standard D₀ D₁ XX YY)
    (r G U : K) (hi : AlgebraicIndependent ℚ ![r,G]) (hU : U ≠ 0)
    (hr : φ r = (t u) ^ 4) (hm : Menu D₀ D₁ r G U) : False := by
  let x := φ XX
  let y := φ YY
  let P := ambient x y
  have : Countable P := Boundary.countable_field_adjoin ℚ (by simp)
  let σ : K →+* P := φ.toRingHom.codRestrict P (image_inside φ)
  let ι : P →+* E u := P.val.toRingHom
  let z : P := ⟨t u, IntermediateField.subset_adjoin _ _ (by simp)⟩
  have hσ : σ r = z ^ 4 := Subtype.ext hr
  have hH := scale_top hu x y
  have hb : ∀ p : P, ∃ c : ℝ, ∀ᶠ n in u,
      OAI.NumberTheory.Transcendence.Arith.height ((ι p).rep n) ≤ c * scale x y n :=
    fun p => ambient_height hu x y p p.property
  obtain ⟨Λ,hJ⟩ := Conjectures.EmberEdisonNumberTheory.OaiVojtaArithmeticLimitJacobian
    u (scale x y) (fun _ => ℚ) ι hH hb
  obtain ⟨hxy,hz⟩ := zero_coordinates Λ hJ σ D₀ D₁ hD r G (Units.mk0 U hU) hi z hσ hm
  exact HeightContradiction.contradiction x y hu
    (vanish_limit Λ (σ XX) x.rep (Ultrafield.mk_rep x) (hxy XX))
    (vanish_limit Λ (σ YY) y.rep (Ultrafield.mk_rep y) (hxy YY))
    (vanish_limit Λ z (fun n => n) rfl hz)

end Paired
