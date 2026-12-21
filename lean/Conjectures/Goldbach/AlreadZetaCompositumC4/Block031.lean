import Conjectures.Goldbach.AlreadZetaCompositumC4.Block030
import Conjectures.Erdos.Oai14Beal.GaussPart02
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Instances.Matrix
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Order.Archimedean

section FileGBCore
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
The support and embedding arguments follow PriceTangent and the
Gauss descent proof. The residual at a chosen embedding is shared
by all its extensions and is allowed to have arbitrary denominators.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField Filter Real
open scoped BigOperators

variable {A K X Y : Type} [Field K] [Field A] [Finite X] [Finite Y]
variable {H : ColdPrice A} {i : K →+* A} {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → A} {U : Y → A} {a b : (K →+* ℂ) → ℝ}

def Budget (H : ColdPrice A) (i : K →+* A) (L : Layout Plane X)
    (T : X → A) (a : (K →+* ℂ) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
    ∀ σ : K →+* ℂ, ∃ Z, H.val (L.pow n) Z ≤ ↑((n:ℝ) * (H.real L T - d)) ∧
      ∀ τ : A →+* ℂ, τ.comp i = σ →
        archEu (.mk τ) (tpow T n - Z) ≤ exp (n * (a σ + ε))

theorem Budget.plain (H : ColdPrice A) (i : K →+* A) (L : Layout Plane X)
    (h : ∀ τ : A →+* ℂ, archEu (.mk τ) T ≤ exp (a (τ.comp i))) :
    Budget H i L T a := by
  intro ε hε
  refine ⟨1,one_pos,Eventually.of_forall fun n σ => ⟨0,by simp,?_⟩⟩
  rintro τ rfl
  rw [sub_zero]
  exact arch_tpow_le n ((h τ).trans (exp_le_exp.mpr (le_add_of_nonneg_right hε.le)))

omit [Finite X] in
theorem eu_le [Fintype X] (τ : A →+* ℂ) (T : X → A) :
    archEu (.mk τ) T ≤ ∑ x, ‖τ (T x)‖ := by
  rw [archEu,finsum_eq_sum_of_fintype]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [sq,Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun y => ‖τ (T y)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) (norm_nonneg (τ (T x)))

theorem Budget.mul (ha : Budget H i L T a) (hb : Budget H i M U b)
    (hT : T ≠ 0) (hU : U ≠ 0) : Budget H i (L.prod M) (tmul T U) (a + b) := by
  classical
  intro ε hε
  obtain ⟨r,hr,hp⟩ := ha _ (half_pos hε)
  obtain ⟨s,hs,hq⟩ := hb _ (half_pos hε)
  let S := insert 0 (L.finite_supp.toFinset ∪ M.finite_supp.toFinset)
  have hL : L.supp ⊆ S := by intro z hz; simp [S,hz]
  have hM : M.supp ⊆ S := by intro z hz; simp [S,hz]
  let d := min r s
  have hd : 0 < d := lt_min hr hs
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [hp,hq,large (sub_pos.mpr (half_lt_self hd)) (2 * toll S)] with n hn hm hc
  intro σ
  obtain ⟨P,hP,wp⟩ := hn σ
  obtain ⟨Q,hQ,wq⟩ := hm σ
  obtain ⟨V,hv,he⟩ := cross (S := S) (Finset.insert_nonempty ..) hL hM hT hU n hd hc.le
    (hP.trans (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (min_le_left ..) _) (Nat.cast_nonneg _))))
    (hQ.trans (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (min_le_right ..) _) (Nat.cast_nonneg _))))
  refine ⟨V,hv,fun τ ht => ?_⟩
  rw [he]
  refine (mul_le_mul (wp τ ht) (wq τ ht) (archEu_nonneg ..) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,Pi.add_apply]
  congr 1
  ring

omit [Finite X] in
theorem eu_map {E : Type} [Field E] (k : E →+* A) (τ : A →+* ℂ) (U : X → E) :
    archEu (.mk τ) (k ∘ U) = archEu (.mk (τ.comp k)) U := rfl

omit [Finite X] in
theorem pow_map {E : Type} [Field E] (k : E →+* A) (U : X → E) (n : ℕ) :
    tpow (k ∘ U) n = k ∘ tpow U n := by
  funext x
  simp only [tpow_apply,Function.comp_apply,map_prod]

omit [Finite X] in
theorem eu_error {E : Type} [Field E] (k : E →+* A) (τ : A →+* ℂ) (U : X → E)
    (n : ℕ) (Z : (Fin n → X) → E) :
    archEu (.mk τ) (tpow (k ∘ U) n - k ∘ Z) =
    archEu (.mk (τ.comp k)) (tpow U n - Z) := by
  rw [pow_map,← eu_map]
  exact congrArg _ (funext fun x => (map_sub k _ _).symm)

section
variable [NumberField K] [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem frame {J : Type} [Finite J] (i : K →+* A) (T : X → A) (Z : J → Y → A) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : K →+* E) (k : E →+* A)
      (U : X → E) (W : J → Y → E),
      i = k.comp j ∧ T = k ∘ U ∧ Z = fun σ => k ∘ W σ := by
  let := i.toAlgebra
  let f : X ⊕ (J × Y) → A := Sum.elim T (Function.uncurry Z)
  let E := IntermediateField.adjoin K (Set.range f)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun y _ => (Algebra.IsIntegral.isIntegral (R := ℚ) y).tower_top)
  let w (x) : E := ⟨f x, IntermediateField.subset_adjoin _ _ ⟨x,rfl⟩⟩
  exact ⟨E,inferInstance,NumberField.of_module_finite K _,algebraMap _ _,E.val.toRingHom,
    fun x => w (.inl x),fun j y => w (.inr (j,y)),rfl,rfl,rfl⟩

theorem ceiling (i : K →+* A) (T : X → A) (a : (K →+* ℂ) → ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : A →+* ℂ, archEu (.mk τ) T ≤ exp (a (τ.comp i) + D) := by
  obtain ⟨E,_,_,j,k,U,_,rfl,rfl,_⟩ := frame i T (fun _ _ : Unit => (0:A))
  obtain ⟨d,hd⟩ := (Set.finite_range fun ρ : E →+* ℂ =>
    archEu (.mk ρ) U - a (ρ.comp j)).bddAbove
  refine ⟨max d 0,le_max_right ..,?_⟩
  intro τ
  rw [eu_map]
  have h : archEu (.mk (τ.comp k)) U - a (τ.comp (k.comp j)) ≤ d :=
    hd (Set.mem_range_self (τ.comp k))
  exact le_trans (by linarith only [h,le_max_left d 0]) (add_one_le_exp _)
end

variable {E : Type} [Field E] [NumberField E]

theorem at_infinity (f : InfinitePlace E → ℝ) :
    (𝔼 σ : E →+* ℂ, f (.mk σ)) = ∑ w, (Place.inf w).weight * f w := by
  classical
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,Embeddings.card,
    ← Finset.sum_fiberwise' _ InfinitePlace.mk,Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_const,InfinitePlace.card_filter_mk_eq,nsmul_eq_mul]
  exact mul_div_right_comm _ _ _

theorem economical (f : (E →+* ℂ) → ℝ) :
    ∃ ρ : InfinitePlace E → E →+* ℂ,
      (∀ w, InfinitePlace.mk (ρ w) = w) ∧
      (∑ w, (Place.inf w).weight * f (ρ w)) ≤ 𝔼 τ, f τ := by
  classical
  let I (w : InfinitePlace E) := {τ : E →+* ℂ // InfinitePlace.mk τ = w}
  have : ∀ w, Nonempty (I w) := fun w => ⟨w.embedding,w.mk_embedding⟩
  choose z hz using fun w => Finite.exists_min (fun t : I w => f t.val)
  refine ⟨fun w => (z w).val,fun w => (z w).property,?_⟩
  rw [← at_infinity (fun w => f (z w).val)]
  exact Finset.expect_le_expect fun τ _ => hz _ ⟨τ,rfl⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
The finite-stage extension and compactness argument follows PriceTangent.
We keep the same limit cold price for both kinds of local tests and
move only finitely many archimedean tensors into each stage.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
open OAI.NumberTheory.Transcendence Tensor Arith
open Tower NumberField Filter Topology Real
open scoped BigOperators

variable {A E K X : Type} [Field A] [Field E] [Field K] [NumberField E] [NumberField K]
variable [CharZero A] [Algebra.IsAlgebraic ℚ A] [Finite X]
variable {H : ColdPrice A} {L : Layout Plane X} {i : K →+* A} {T : X → A}
variable {V : Finset (FinPlace K)} {t D δ ε θ : ℝ} {S : Finset Plane}
variable {a : (K →+* ℂ) → ℝ}

def Samples (H : ColdPrice A) (i : K →+* A) (L : Layout Plane X) (T : X → A)
    (V : Finset (FinPlace K)) (t b : ℝ) : Prop :=
  ∃ P : ∀ v : V, H.Sample i t v,
    0 ≤ (∑ v : V, v.val.place.weight * ((P v).price.real L T - H.real L T)) + t * b

def Offered (H : ColdPrice A) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (i : K →+* A)
    {X : Type} [Finite X] (L : Layout Plane X) {T : X → A},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ {a}, Budget H i L T a → ∀ (V : Finset (FinPlace K))
      {t : ℝ}, 0 < t → ∀ ε : ℝ, 0 < ε → Samples H i L T V t ((𝔼 σ, a σ) + ε + ε)

def Attempt {F : Subfield ℂ} [NumberField F] (p : ColdPrice F)
    (e : K → F) (L : Layout Plane X) (T : X → F) (V : Finset (FinPlace K)) (t b : ℝ) : Prop :=
  ∃ P : V → Tower.Local p t,
    (∀ v : V, ∀ x, (P v).2.av (e x) = v.val.abv x ^ t) ∧
    0 ≤ (∑ v : V, v.val.place.weight * ((P v).2.price.real L T - p.real L T)) + t * b

set_option maxHeartbeats 570000 in
theorem pass {F : Subfield ℂ} [NumberField F] {p : ColdPrice F}
    (height : p.height) (htp : p.tpUpper) (good : Valid p)
    (j : K →+* E) (k : E →+* A) (e : E →+* F)
    {U : X → E} (hne : k ∘ U ≠ 0) (hi : ∀ x, IsIntegral ℤ ((k ∘ U) x))
    (ht : 0 < t) (hD : 0 ≤ D) (hε : 0 < ε)
    (hu : ∀ τ : A →+* ℂ, archEu (.mk τ) (k ∘ U) ≤ exp (a (τ.comp (k.comp j)) + D))
    (hs : S.Nonempty) (hL : L.supp ⊆ S) (hθ : θ ∈ Set.Ioo 0 1)
    {n : ℕ} (hn : 0 < n) (hg : 2 * toll S + 1 ≤ θ * ((n:ℝ) * δ))
    (hf : θ * (n * D + log 2) + log 2 ≤ n * ε)
    {Z : (K →+* ℂ) → (Fin n → X) → E}
    (hz : ∀ σ, p.val (L.pow n) (e ∘ Z σ) ≤ ↑((n:ℝ) * (p.real L (e ∘ U) - δ)))
    (hw : ∀ σ, ∀ τ : A →+* ℂ, τ.comp (k.comp j) = σ →
      archEu (.mk τ) (tpow (k ∘ U) n - k ∘ Z σ) ≤ exp (n * (a σ + ε))) :
    Attempt p (e.comp j) L (e ∘ U) V t ((𝔼 σ, a σ) + ε + ε) := by
  classical
  have hn' : U ≠ 0 := by rintro rfl; exact hne (funext fun _ => map_zero k)
  have hT : e ∘ U ≠ 0 := by simpa [funext_iff] using hn'
  have hi' (x) : IsIntegral ℤ ((e ∘ U) x) :=
    ((isIntegral_algHom_iff k.toIntAlgHom k.injective (x := U x)).mp
      (hi x)).map_of_comp_eq (.id ℤ) e (Subsingleton.elim ..)
  let f (ρ : F →+* ℂ) := a (ρ.comp (e.comp j)) + ε + ε
  obtain ⟨ρ,hr,hprice⟩ := economical f
  let b (w : InfinitePlace F) := a ((ρ w).comp (e.comp j)) + ε
  have extend (w : InfinitePlace F) : ∃ τ : A →+* ℂ, τ.comp k = (ρ w).comp e :=
    Emb.exists_comp_eq k ((ρ w).comp e)
  have hc (w : InfinitePlace F) : archEu w (e ∘ U) ≤ exp (b w + D) := by
    obtain ⟨τ,hτ⟩ := extend w
    have hx := hu τ
    change archEu (.mk τ) (k ∘ U) ≤ exp (a ((τ.comp k).comp j) + D) at hx
    rw [eu_map,hτ] at hx
    rw [← hr w,eu_map,hr]
    exact hx.trans (exp_le_exp.mpr (add_le_add (le_add_of_nonneg_right hε.le) le_rfl))
  have hlocal (w : InfinitePlace F) : ∃ A₀,
      p.val (L.pow n) A₀ ≤ ↑((n:ℝ) * (p.real L (e ∘ U) - δ)) ∧
      archEu w (tpow (e ∘ U) n - A₀) ≤ exp (n * b w) := by
    obtain ⟨τ,hτ⟩ := extend w
    let σ := (ρ w).comp (e.comp j)
    have he : τ.comp (k.comp j) = σ := congrArg (fun x : E →+* ℂ => x.comp j) hτ
    refine ⟨_,hz σ,?_⟩
    have hx := hw σ τ he
    rw [eu_error,hτ] at hx
    have hr' : archEu w (tpow (e ∘ U) n - e ∘ Z σ) =
        archEu (.mk ((ρ w).comp e)) (tpow U n - Z σ) := by
      rw [← eu_error, hr]
    rw [hr']
    exact hx
  have lift := lift_fit hs hL hT hθ n hg hf hD hc hlocal
  obtain ⟨P,hP,score⟩ := below height htp good hT hi' hn lift (e.comp j) V ht
  have avg : (𝔼 τ, f τ) = (𝔼 σ, a σ) + ε + ε := by
    simp only [f,Finset.expect_add_distrib,Fintype.expect_const,Emb.expect_comp]
  refine ⟨P,hP,score.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ht.le))⟩
  exact hprice.trans_eq avg

variable {I : Type} {F : I → Subfield ℂ} [∀ j, NumberField (F j)]
  {u : Ultrafilter I} {φ : ∀ j, A → F j} {p : ∀ j, ColdPrice (F j)}
  {b : ℝ}

theorem limit_samples (g : Grows u φ)
    (hH : Converges u φ (fun j => (p j).toFlexPrice) H.toFlexPrice)
    (hp : ∀ j, (p j).ProductFormulaAt (.id _)) (ht : 0 < t)
    (stage : ∀ᶠ j in u, Attempt (p j) (φ j ∘ i) L (φ j ∘ T) V t b) :
    Samples H i L T V t b := by
  classical
  obtain ⟨B,hB,h⟩ := eventually_iff_exists_mem.mp stage
  have : ∀ j, Nonempty (Tower.Local (p j) t) := fun j => local_nonempty (p j) (hp j) ht
  unfold Attempt at h
  choose! P hP using h
  choose Q hQ using fun v : V =>
    g.sample hH (fun j => P j v) (v := v.val) (j := i)
      (mem_of_superset hB fun j hj => (hP j hj).1 v)
  exact ⟨Q,ge_of_tendsto ((tendsto_finsetSum _ fun v _ =>
    ((Converges.real (hQ v) g.model L T).sub (hH.real g.model L T)).const_mul _).add_const _)
      (mem_of_superset hB fun j hj => (hP j hj).2)⟩

theorem basic (g : Grows u φ)
    (hH : Converges u φ (fun j => (p j).toFlexPrice) H.toFlexPrice)
    (hp : ∀ j, (p j).ProductFormulaAt (.id _)) : H.ProductFormula := by
  intro K _ _ i X _ L T hn hi V t ht
  refine limit_samples (i := i) (T := i ∘ T) (b := Price.arch T) g hH hp ht ?_
  filter_upwards [g i] with j hj
  obtain ⟨e,he⟩ := hj
  rw [← Function.comp_assoc,he]
  exact ColdPrice.ProductFormulaAt.from_subfield (hp j) e L hn hi V ht

theorem keep_gap (g : Grows u φ)
    (hH : Converges u φ (fun j => (p j).toFlexPrice) H.toFlexPrice)
    {n : ℕ} (hn : 0 < n) (hd : 0 < δ) {Z : (Fin n → X) → A}
    (hz : H.val (L.pow n) Z ≤ ↑((n:ℝ) * (H.real L T - δ))) :
    ∀ᶠ j in u, (p j).val (L.pow n) (φ j ∘ Z) ≤
      ↑((n:ℝ) * ((p j).real L (φ j ∘ T) - δ / 2)) := by
  let M := H.real L T
  let B := (n:ℝ) * (M - 3*δ/4)
  have h1 : H.val (L.pow n) Z < ↑B :=
    hz.trans_lt (WithBot.coe_lt_coe.mpr (mul_lt_mul_of_pos_left
      (show H.real L T - δ < M - 3*δ/4 by unfold M; linarith) (Nat.cast_pos.mpr hn)))
  have h2 : M - δ/4 < H.real L T := by unfold M; linarith
  filter_upwards [(hH _ _).eventually (gt_mem_nhds h1),
    (hH.real g.model L T).eventually (lt_mem_nhds h2)] with j hj hk
  refine hj.le.trans (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)))
  linarith only [hk]

set_option maxHeartbeats 600000 in
theorem strengthen (g : Grows u φ)
    (hH : Converges u φ (fun j => (p j).toFlexPrice) H.toFlexPrice)
    (height : ∀ j, (p j).height) (htp : ∀ j, (p j).tpUpper)
    (good : ∀ j, Valid (p j)) : Offered H := by
  classical
  intro K _ _ i X _ L T hT hi a hb V t ht ε hε
  have hp (j) : (p j).ProductFormulaAt (.id _) := Envelope.thermalize (p j) (height j) (htp j)
  refine limit_samples (F := F) (p := p) (i := i) (T := T) g hH hp ht ?_
  obtain ⟨d,hd,he⟩ := hb ε hε
  obtain ⟨D,hD,hu⟩ := ceiling i T a
  let S := insert 0 L.finite_supp.toFinset
  have hs : S.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ S := by simp [S]
  obtain ⟨θ,hθ,hf⟩ := threshold S (half_pos hd) hε hD
  obtain ⟨n,hz,hn,hg,hfee⟩ := (he.and hf).exists
  choose Z hZ hW using hz
  have transfer := eventually_all.mpr fun σ => keep_gap (F := F) (p := p) (T := T) g hH hn hd (hZ σ)
  obtain ⟨E,_,_,j,k,U,W,rfl,rfl,rfl⟩ := frame i T Z
  filter_upwards [g k,transfer] with l hl hcost
  obtain ⟨e,he⟩ := hl
  have hj : φ l ∘ (k.comp j) = e.comp j :=
    congrArg (fun x : E → F l => x ∘ j) he
  rw [hj,← Function.comp_assoc,he]
  refine pass (height l) (htp l) (good l) j k e hT hi ht hD hε hu hs hL hθ hn hg hfee ?_ hW
  intro σ
  have h := hcost σ
  simp only [← Function.comp_assoc,he] at h
  exact h

theorem supply_both (A : Type) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] :
    ∃ H : ColdPrice A, H.ProductFormula ∧ Offered H := by
  let σ : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let F (s : Stage) := s.field.toSubfield
  have g : Grows (Ultrafilter.of atTop) (Tower.project σ.toRingHom) := grows_project σ.toRingHom
  choose p good height htp using fun s : Stage => supply (F s) s.mem
  obtain ⟨H,hH⟩ := g.model.cold_limit p
  have hp (j) : (p j).ProductFormulaAt (.id _) := Envelope.thermalize (p j) (height j) (htp j)
  exact ⟨H,basic (F := F) (p := p) g hH hp,
    strengthen (F := F) (p := p) g hH height htp good⟩

theorem Offered.loss (offer : Offered H) (pf : H.ProductFormula) (hT : T ≠ 0)
    (hi : ∀ x, IsIntegral ℤ (T x)) (ha : Budget H i L T a) (V : Finset (FinPlace K))
    (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ∀ v, H.Sample i t v,
      ∑ v ∈ V, v.place.weight * (H.real L T - (p v).price.real L T) ≤
        t * (𝔼 σ, a σ) + ε := by
  classical
  let u := ε / (2 * t)
  have hu : 0 < u := div_pos hε (mul_pos (by norm_num) ht)
  obtain ⟨P,hP⟩ := offer i L hT hi ha V ht u hu
  let p v : H.Sample i t v :=
    if hv : v ∈ V then P ⟨v,hv⟩ else (ColdPrice.ProductFormulaAt.sample_nonempty (pf i) ht v).some
  have he : ∑ v ∈ V, v.place.weight * (H.real L T - (p v).price.real L T) =
      -(∑ v : V, v.val.place.weight * ((P v).price.real L T - H.real L T)) := by
    rw [← Finset.sum_attach,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_neg,neg_sub,show p v.val = P v from dite_eq_left v.property]
  refine ⟨p,?_⟩
  rw [he]
  have hx : u * (2*t) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [hP,hx]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
Local GaussPart02 source SHA256 d40ef50a6214a239f42cc38f13c9806669d6fb08d9e7449f62390d5cd8234d7f.
The compact boxes and the ordinary validity argument are retained.
The new family of tests admits an independent residual for each
embedding of the base field before selecting the common regular mean.
-/

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Tensor Filter Topology
open scoped BigOperators

variable {A B K : Type} [Field A] [Field B] [Field K] [NumberField K]
  {H : ColdPrice A} {a : Arena A B} {i : K →+* A}

open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided

private theorem plain_budget (H : ColdPrice A) {X : Type} [Fintype X]
    (L : Layout Plane X) {T : X → A} {M} (h : Arch i T M) : Budget H i L T M :=
  Budget.plain H i L (fun σ => (eu_le σ T).trans (h σ))

private structure JointTest (H : ColdPrice A) (i : K →+* A) where
  X : Type
  [fin : Fintype X]
  L : Layout Plane X
  T : X → A
  ne : T ≠ 0
  int : ∀ x, IsIntegral ℤ (T x)
  M : (K →+* ℂ) → ℝ
  arch : Budget H i L T M

instance instJointTestFin : OAI.fieldType (@JointTest.fin) := @JointTest.fin

private def jointUnit (H : ColdPrice A) (i : K →+* A) : JointTest H i :=
  ⟨Unit, Layout.atom 0 _, fun _ => 1, fun h => one_ne_zero (congrFun h ()),
    fun _ => isIntegral_one, fun _ => 0, plain_budget H _ (fun _ => by simp)⟩

private def JointTest.prod (r q : JointTest H i) : JointTest H i :=
  ⟨_, r.L.prod q.L, tmul r.T q.T, tmul_ne_zero r.ne q.ne, fun _ => (r.int _).mul (q.int _),
    r.M + q.M, r.arch.mul q.arch r.ne q.ne⟩

namespace Box

section
omit [NumberField K]

private def jointLoss (b : Box H a) (r : JointTest H i) (s : b.Ω) : ℝ :=
  H.real r.L r.T - (b.lab s).price.real r.L (a.emb ∘ r.T)

private theorem jointNonneg (b : Box H a) (r : JointTest H i) (s : b.Ω) : 0 ≤ b.jointLoss r s :=
  sub_nonneg.mpr (b.upper s r.L r.int)

private theorem continuous_jointLoss (b : Box H a) (r : JointTest H i) : Continuous (b.jointLoss r) :=
  continuous_const.sub (b.continuous_price _ _)

private theorem jointLoss_prod (b : Box H a) (r q : JointTest H i) (s : b.Ω) :
    b.jointLoss (r.prod q) s = b.jointLoss r s + b.jointLoss q s := by
  have ne (r : JointTest H i) : a.emb ∘ r.T ≠ 0 := by simpa [funext_iff] using r.ne
  simp only [jointLoss, JointTest.prod]
  rw [show a.emb ∘ tmul r.T q.T = tmul (a.emb ∘ r.T) (a.emb ∘ q.T)
      from funext fun _ => map_mul _ _ _,
    H.real_tmul _ _ r.ne q.ne, (b.lab s).price.real_tmul _ _ (ne r) (ne q)]
  ring

end

private def JointBase (b : Box H a) (i : K →+* A) (v : FinPlace K) (t : ℝ) :=
  ∀ (s : b.Ω) (x : K), (b.lab s).av (a.emb (i x)) = v.abv x ^ t

private theorem jointSlice {b : Box H a} {v t} (h : b.Covers i v t) :
    ∃ b' : Box H a, b'.Covers i v t ∧ b'.JointBase i v t := by
  let S := {s : b.Ω | ∀ x, (b.lab s).av (a.emb (i x)) = v.abv x ^ t}
  have : CompactSpace S := by
    apply isCompact_iff_compactSpace.mp
    apply IsClosed.isCompact
    unfold S
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (b.continuous_av _) continuous_const
  refine ⟨⟨S,b.lab ∘ Subtype.val, fun s => b.good _, fun s => b.upper _,
    fun _ => (b.continuous_av _).comp continuous_subtype_val,
    fun _ _ => (b.continuous_price _ _).comp continuous_subtype_val⟩, ?_, fun s => s.property⟩
  intro p
  obtain ⟨s,ha,hq⟩ := h p
  exact ⟨⟨s,fun x => (ha (i x)).trans (p.av_map x)⟩,ha,hq⟩

end Box

private def jointCharge (t : ℝ) (b : FinPlace K → Box H a) (r : JointTest H i)
    (V : Finset (FinPlace K)) (s : ∀ v, (b v).Ω) :=
  t * (𝔼 σ, r.M σ) - ∑ v ∈ V, v.place.weight * (b v).jointLoss r (s v)

private theorem jointCharge_mono (t : ℝ) (b : FinPlace K → Box H a) (r : JointTest H i)
    {V W : Finset (FinPlace K)} (h : V ⊆ W) (s : ∀ v, (b v).Ω) :
    jointCharge t b r W s ≤ jointCharge t b r V s :=
  sub_le_sub le_rfl (Finset.sum_le_sum_of_subset_of_nonneg h
    fun v _ _ => mul_nonneg v.place.weight_pos.le ((b v).jointNonneg _ _))

private theorem jointCharge_prod (t : ℝ) (b : FinPlace K → Box H a) (r q : JointTest H i)
    (V : Finset (FinPlace K)) (s : ∀ v, (b v).Ω) :
    jointCharge t b (r.prod q) V s = jointCharge t b r V s + jointCharge t b q V s := by
  simp only [jointCharge, Box.jointLoss_prod, show (r.prod q).M = r.M + q.M from rfl,
    Pi.add_apply, Finset.expect_add_distrib, mul_add, Finset.sum_add_distrib]
  ring

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem jointCharge_witness (pf : H.ProductFormula) (offer : Offered H)
    {t} (ht : 0 < t) (b : FinPlace K → Box H a) (hb : ∀ v, (b v).Covers i v t)
    (r : JointTest H i) (V : Finset (FinPlace K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s, 0 ≤ jointCharge t b r V s + ε := by
  obtain ⟨p,h⟩ := offer.loss pf r.ne r.int r.arch V ht hε
  choose s _ hs using fun v => hb v (p v)
  refine ⟨s,?_⟩
  simp only [jointCharge, Box.jointLoss, hs]
  linarith only [h]

private def JointMean (i : K →+* A) (t : ℝ) (b : FinPlace K → Box H a)
    (M : ∀ v, Mean (b v).Ω) : Prop :=
  ∀ (r : JointTest H i) (V : Finset (FinPlace K)),
    ∑ v ∈ V, v.place.weight * M v ((b v).jointLoss r) ≤ t * 𝔼 σ, r.M σ

private theorem getJointMean (pf : H.ProductFormula) (offer : Offered H)
    {t} (ht : 0 < t) (b : FinPlace K → Box H a) (hb : ∀ v, (b v).Covers i v t) :
    ∃ M : ∀ v, Mean (b v).Ω, (∀ v, (M v).Regular) ∧ JointMean i t b M := by
  classical
  let S := {f | ∃ (r : JointTest H i) (V : Finset (FinPlace K)), f = jointCharge t b r V}
  have hz : 0 ∈ S := ⟨jointUnit H i,∅,funext fun s => by simp [jointCharge,jointUnit]⟩
  have ha : ∀ f ∈ S, ∀ g ∈ S, ∃ h ∈ S, ∀ s, h s ≤ f s + g s := by
    rintro _ ⟨r,V,rfl⟩ _ ⟨q,W,rfl⟩
    exact ⟨_,⟨r.prod q,V ∪ W,rfl⟩,fun s => (jointCharge_prod ..).le.trans
      (add_le_add (jointCharge_mono _ _ _ Finset.subset_union_left _)
        (jointCharge_mono _ _ _ Finset.subset_union_right _))⟩
  have hw : ∀ f ∈ S, ∀ ε : ℝ, 0 < ε → ∃ s, 0 ≤ f s + ε := by
    rintro _ ⟨r,V,rfl⟩ ε hε
    exact jointCharge_witness pf offer ht b hb r V hε
  have hc : ∀ f ∈ S, Mean.Bdd f := by
    rintro _ ⟨r,V,rfl⟩
    exact Mean.bdd_of_continuous (continuous_const.sub
      (continuous_finsetSum _ (fun v _ => continuous_const.mul
        (((b v).continuous_jointLoss _).comp (continuous_apply _)))))
  obtain ⟨n,hn⟩ := Mean.solve S hz ha hw hc
  choose M hr eq using fun v => (n.map (fun s => s v)).exists_regular
  refine ⟨M,hr,fun r V => ?_⟩
  have h := hn _ ⟨r,V,rfl⟩
  unfold jointCharge at h
  rw [n.sub, n.const, n.sum V (fun v s => v.place.weight * (b v).jointLoss r (s v)),
    sub_nonneg] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) h
  rw [eq v _ ((b v).continuous_jointLoss _), n.mul]
  rfl

variable [IsAlgClosed A]

private theorem jointThermal (pf : H.ProductFormula) (offer : Offered H) (he : Extending a)
    (i : K →+* A) (t : ℝ) :
    ∃ b : FinPlace K → Box H a, ∃ M : ∀ v, Mean (b v).Ω, (∀ v, (M v).Regular) ∧
      (0 < t → (∀ v, (b v).JointBase i v t) ∧ JointMean i t b M) := by
  obtain ⟨u,hu,eq⟩ : ∃ u : ℝ, 0 < u ∧ (0 < t → t = u) := by
    by_cases h : 0 < t
    · exact ⟨t,h,fun _ => rfl⟩
    exact ⟨1,zero_lt_one,fun ht => (h ht).elim⟩
  choose b₀ hb₀ using fun v => exists_box he H i v u
  choose b hb base using fun v => Box.jointSlice (hb₀ v u hu le_rfl)
  obtain ⟨M,hr,hm⟩ := getJointMean pf offer hu b hb
  exact ⟨b,M,hr,fun ht => by rw [eq ht]; exact ⟨base,hm⟩⟩

private def JointExact (H : ColdPrice A) (a : Arena A B) (p : PriceAt B) :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → A},
    (∀ x, IsIntegral ℤ (T x)) → p.price.real L (a.emb ∘ T) = H.real L T

private theorem jointCold (pf : H.ProductFormula) (offer : Offered H) (he : Extending a) (i : K →+* A) :
    ∃ p : PriceAt B, Good a p ∧ JointExact H a p := by
  obtain ⟨v⟩ : Nonempty (FinPlace K) := by
    obtain ⟨(_ | v),h⟩ := Place.base_surjective (K := K) (some ⟨2,Nat.prime_two⟩)
    · cases h
    exact ⟨v⟩
  choose b hb using fun v => exists_box he H i v 1
  let S (r : JointTest H i) := {s | (b v).jointLoss r s ≤ 0}
  have dir : Directed (· ⊇ ·) S := by
    intro r q
    have h (s) (hs : s ∈ S (r.prod q)) : s ∈ S r ∧ s ∈ S q := by
      simp only [S,Set.mem_ofPred_eq,Box.jointLoss_prod] at hs ⊢
      constructor <;> linarith only [hs,(b v).jointNonneg r s,(b v).jointNonneg q s]
    exact ⟨r.prod q,fun s hs => (h s hs).1,fun s hs => (h s hs).2⟩
  have ne (r) : (S r).Nonempty := by
    have small {t : ℝ} (ht : 0 < t) (hle : t ≤ 1) :
        ∃ s, v.place.weight * (b v).jointLoss r s ≤ t * ((𝔼 σ, r.M σ) + 1) := by
      obtain ⟨s,hs⟩ := jointCharge_witness pf offer ht b (fun u => hb u _ ht hle) r {v} ht
      simp only [jointCharge,Finset.sum_singleton] at hs
      exact ⟨s v,by linarith only [hs]⟩
    have : Nonempty (b v).Ω := (small zero_lt_one le_rfl).nonempty
    obtain ⟨s,-,hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      ((b v).continuous_jointLoss r).continuousOn
    refine ⟨s, nonpos_of_mul_nonpos_right ?_ v.place.weight_pos⟩
    have lim : Tendsto (fun t : ℝ => t * ((𝔼 σ, r.M σ) + 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id'.mpr (show (𝓝[>] (0:ℝ)) ≤ _ from nhdsWithin_le_nhds)).mul_const ((𝔼 σ, r.M σ) + 1)
    apply ge_of_tendsto lim
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    obtain ⟨x,hx⟩ := small ht.1 ht.2
    exact (mul_le_mul_of_nonneg_left (hs (Set.mem_univ x)) v.place.weight_pos.le).trans hx
  have cl (r) : IsClosed (S r) := isClosed_le ((b v).continuous_jointLoss _) continuous_const
  let : Nonempty (JointTest H i) := ⟨jointUnit H i⟩
  obtain ⟨s,hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S dir ne (fun r => (cl r).isCompact) cl
  refine ⟨_,(b v).good s, ?_⟩
  intro X _ L T hi
  rcases eq_or_ne T 0 with rfl | hn
  · rw [show a.emb ∘ (0 : X → A) = 0 from funext (fun _ => map_zero _)]
    simp
  let := Fintype.ofFinite X
  obtain ⟨M,h⟩ := exists_arch i T
  exact le_antisymm ((b v).upper _ _ hi)
    (sub_nonpos.mp (Set.mem_iInter.mp hs ⟨X,L,T,hn,hi,M,plain_budget H L h⟩))

omit [IsAlgClosed A] in
private theorem JointExact.av {p : PriceAt B} (eq : JointExact H a p) (x : A) :
    p.av (a.emb x) = trivAV A x := by
  have one (x : A) (hn : x ≠ 0) (hi : IsIntegral ℤ x) : p.av (a.emb x) = 1 := by
    let L : Layout Plane Unit := .atom 0 _
    have he : logBot (p.av (a.emb x)) = logBot (trivAV A x) := by
      rw [← p.price.val_const L, ← H.val_const L, p.price.val_eq_real _
          (fun e => ((map_ne_zero a.emb).mpr hn) (congrFun e ())),
          H.val_eq_real _ (fun e => hn (congrFun e ()))]
      exact congrArg _ (eq L (fun _ => hi))
    simpa [expBot_logBot (p.av.nonneg _), trivAV_eq_one hn] using congrArg expBot he
  rcases eq_or_ne x 0 with rfl | hn
  · simp
  obtain ⟨d,hd,hi⟩ := denominator x
  have nd : (d : A) ≠ 0 := by exact_mod_cast hd
  have e := one _ (mul_ne_zero nd hn) hi
  rw [map_mul,map_mul,one d nd (isIntegral_intCast _),one_mul] at e
  exact e.trans (trivAV_eq_one hn).symm


structure JointCore (H : ColdPrice A) {i : K →+* A} (S : PriceSystem i) : Prop where
  core : Core S
  exact_price {X : Type} [Finite X] (L : Layout Plane X) {T : X → A}
      (hi : ∀ x, IsIntegral ℤ (T x)) :
    S.cold.price.real L (S.arena.emb ∘ T) = H.real L T
  strong {X : Type} [Fintype X] (L : Layout Plane X) {T : X → A}
      (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {M} (h : Budget H i L T M)
      (V : Finset (FinPlace K)) {t} (ht : 0 < t) :
    ∑ v ∈ V, v.place.weight * S.mean v t (fun s =>
      S.cold.price.real L (S.arena.emb ∘ T) - (S.lab s).price.real L (S.arena.emb ∘ T)) ≤
      t * 𝔼 σ, M σ

theorem joint_core_of_prices [CharZero B] (pf : H.ProductFormula) (offer : Offered H)
    (he : Extending a) (i : K →+* A) : ∃ S : PriceSystem i, JointCore H S := by
  obtain ⟨p,hp,eq⟩ := jointCold pf offer he i
  choose b M hr hm using jointThermal pf offer he i
  let S : PriceSystem i := {
    B := B
    arena := a
    cold := p
    Ω := fun v t => (b t v).Ω
    lab := fun {v t} => (b t v).lab
    mean := fun v t => M t v
    cold_emb := eq.av
    av_base := fun ht => (hm _ ht).1 _
    generic_cold := hp.generic
    generic_lab := fun {v t} s => ((b t v).good s).generic
  }
  refine ⟨S,⟨hp,fun {v t} => (b t v).good,?_,?_,?_,?_⟩,eq,?_⟩
  · intro v t s X _ L T hT
    exact ((b t v).upper s L hT).trans (eq L hT).ge
  · intro X _ L T hT g hg
    change (p.scale hg).price.real L (a.emb ∘ T) = p.price.real _ _
    rw [PriceAt.scale_real, eq _ hT, eq _ hT]
    rcases eq_or_ne T 0 with rfl | hn
    · simp
    have h := H.hom L T hg
    rw [H.val_eq_real _ hn,H.val_eq_real _ hn, scaleBot_coe,WithBot.coe_eq_coe] at h
    rw [h, inv_mul_cancel_left₀ hg.ne']
  · intro v t
    exact ⟨(b t v).top, (b t v).compact, hr t v, (b t v).continuous_price⟩
  · intro X _ L T hn hi m h V t ht
    change ∑ v ∈ V, v.place.weight * M t v (fun s =>
        p.price.real L (a.emb ∘ T) - ((b t v).lab s).price.real L (a.emb ∘ T)) ≤ _
    rw [eq _ hi]
    exact (hm _ ht).2 ⟨X,L,T,hn,hi,m,plain_budget H L h⟩ V
  · intro X _ L T hn hi m h V t ht
    change ∑ v ∈ V, v.place.weight * M t v (fun s =>
        p.price.real L (a.emb ∘ T) - ((b t v).lab s).price.real L (a.emb ∘ T)) ≤ _
    rw [eq _ hi]
    exact (hm _ ht).2 ⟨X,L,T,hn,hi,m,h⟩ V

end OAI.NumberTheory.Beal.Gauss

end
end

/- OAI/NumberTheory/Beal/Gauss/Existence.lean -/
section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.Transcendence.Arith Filter Topology
open scoped BigOperators

variable {K A ν X : Type} [Field K] [NumberField K] [Field A]
    {i : K →+* A} {S : PriceSystem i} [Fintype X] [Nonempty X] {T : Trial A ν X}

section
variable [Costs] (hs : Core S) [Finite ν]
  {J : Type} [Fintype J] [Nonempty J]
  {sign : J → ν → Bool} {d : Params K ν} {M : (K →+* ℂ) → ℝ}

include hs

private theorem joint_stage (R : Rows X) {ε : ℝ} (hε : 0 < ε)
    (h : T.Arch i d.radius M sign) :
    ∀ᶠ r in atTop,
      PolynomialFormula S d (fun σ => (1+ε) * M σ + T.dim) (T.stage S.arena R r)
        (T.stage S.arena R r S.cold d.w - ε) := by
  filter_upwards [Costs.concentration R (T.body_sep S.arena S.cold d.w) ε hε]
    with r hr
  obtain ⟨n,s,hn,hne,hcold,htyp⟩ := hr
  let := Fintype.ofFinite (T.batchTape R r s).idx
  refine PolynomialFormula.transfer hs (Nat.cast_pos.mpr hn)
    (hs.pf_sign (T.batchTape R r s).lay (T.batchTape_ne R r hne)
      (T.batchTape_int R r s) (h.batch R r hε htyp))
    (hs.bounded_poly _) (hs.bounded_stage T R r) ?_
  intro p _ w
  simp only [PriceSystem.polyProf, ← T.batchTape_ord, Trial.stage]
  apply (sub_le_sub (Costs.ord_batch_le _ _ _ hne) hcold).trans
  exact le_of_eq (by ring)

private theorem joint_empirical (h : T.Arch i d.radius M sign) :
    PolynomialFormula S d (fun σ => M σ + T.dim) (T.price S.arena) (S.coldPrice T d.w) := by
  refine pf_eps (fun ε σ => (1+ε) * M σ + T.dim) (fun σ => ?_) ?_
  · have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((h0.const_add 1).mul_const (M σ)).add_const T.dim
  intro ε hε
  obtain ⟨R,hR⟩ := T.env.rows_exists
  exact pf_limit atTop _ (T.stage S.arena R)
    (fun r => T.stage S.arena R r S.cold d.w - ε)
    (fun _ => tendsto_const_nhds) (T.tendsto_stage _ hR.symm _)
    (fun v => hs.tendsto_stage T hR.symm _ v _)
    ((T.tendsto_stage _ hR.symm _ _).sub_const ε)
    (joint_stage hs R hε h)
end

section
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

private theorem joint_torus (P : MvPolynomial ν A) :
    ∃ c, ∀ σ : A →+* ℂ, ∀ z : ν → ℂ, (∀ j, ‖z j‖ = 1) →
      ‖MvPolynomial.eval₂Hom σ z P‖ ≤ Real.exp c := by
  obtain ⟨M,hM⟩ := exists_arch (algebraMap ℚ A) (fun d : P.support => P.coeff d)
  obtain ⟨c,hc⟩ := (Set.finite_range M).bddAbove
  refine ⟨c, fun σ z hz => ?_⟩
  rw [expand le_rfl]
  apply (norm_sum_le _ _).trans
  apply le_trans _ ((hM σ).trans (Real.exp_le_exp.mpr (hc ⟨_,rfl⟩)))
  simp [mon, Finsupp.prod, norm_prod, hz]

omit [NumberField K] in
private theorem joint_uniform (i : K →+* A) (T : Trial A ν X) :
    ∃ c, T.Arch i (fun _ _ => 0) (fun _ => c) (fun _ : Unit => fun _ => false) := by
  choose B hB using fun t : X × T.gears.idx => joint_torus (T.gears.coeff t.1 t.2)
  obtain ⟨c,hc⟩ := (Set.finite_range B).bddAbove
  refine ⟨c, fun σ z hz => ⟨fun _ _ => c, ?_, by simp⟩⟩
  intro _ x k
  rw [← norm_prod, ← map_prod]
  exact (hB (x,k) σ z (by simpa using hz)).trans (Real.exp_le_exp.mpr (hc ⟨_,rfl⟩))

variable [Costs]

private theorem joint_bound [Finite ν] (hs : Core S) (T : Trial A ν X) (v : FinPlace K) :
    ∃ C, ∀ w t, 0 < t → S.mean v t (S.loss T w) ≤ t * C := by
  obtain ⟨c,hc⟩ := joint_uniform i T
  refine ⟨(c + T.dim) / v.place.weight, fun w t ht => ?_⟩
  let d : Params K ν := ⟨{v}, t, ht, w, fun _ => w, fun _ => w, 0, le_rfl⟩
  have hz : d.radius = fun _ _ => 0 := by funext σ j; simp [Params.radius, d]
  rw [← hz] at hc
  rw [← mul_div_assoc, le_div_iff₀' v.place.weight_pos]
  unfold PriceSystem.loss
  simpa [PolynomialFormula, d, PriceSystem.coldPrice] using joint_empirical hs hc

theorem joint_valid (hs : Core S) : S.Valid where
  hom := hs.cold_hom
  nonneg T w _ _ _ s := sub_nonneg.mpr (hs.price_le T w s)
  bdd T w v _ _ := (Mean.Bdd.const (S.coldPrice T w)).sub (hs.bounded_price T v _ w)
  bound := by
    intro ν X _ _ _ T v
    let := Fintype.ofFinite X
    exact joint_bound hs T v
  pf := by
    intro ν X _ _ _ T w V t ht M w₁ w₂ q hq J _ _ sign h
    exact joint_empirical (d := ⟨V,_,ht,w,w₁,w₂,q,hq⟩) hs h

end


open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided

theorem joint_existence [Costs] [CharZero A] [IsAlgClosed A] [Algebra.IsAlgebraic ℚ A]
    (i : K →+* A) :
    ∃ (H : ColdPrice A) (S : PriceSystem i), JointCore H S ∧ S.Valid := by
  obtain ⟨H,pf,offer⟩ := supply_both A
  obtain ⟨B,_,_,a,e⟩ := exists_extending A
  obtain ⟨S,hS⟩ := joint_core_of_prices pf offer e i
  exact ⟨H,S,hS,joint_valid hS.core⟩

end OAI.NumberTheory.Beal.Gauss
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Finset

variable {A K X : Type} [Field A] [Field K] [NumberField K] [CharZero A]
  [Algebra.IsAlgebraic ℚ A] [Finite X] {i : K →+* A} {H : ColdPrice A} {S : PriceSystem i}

private theorem common_integer (T : X → A) :
    ∃ c : A, c ≠ 0 ∧ ∀ x, IsIntegral ℤ ((c • T) x) := by
  classical
  let _ := Fintype.ofFinite X
  choose d hd hi using fun x => denominator (T x)
  let D (x : X) := (d x : A)
  have hD (x) : D x ≠ 0 := Int.cast_ne_zero.mpr (hd x)
  refine ⟨∏ x, D x, Finset.prod_ne_zero_iff.mpr (fun x _ => hD x), ?_⟩
  intro x
  rw [Pi.smul_apply,smul_eq_mul,← Finset.prod_erase_mul _ D (mem_univ x),mul_assoc]
  exact (IsIntegral.prod _ (fun y _ => isIntegral_intCast (d y))).mul (hi x)

/- Coefficients of a perturbation polynomial need not be integral. -/
theorem JointCore.agree (h : JointCore H S) (L : Layout Plane X) (T : X → A) :
    S.cold.price.val L (S.arena.emb ∘ T) = H.val L T := by
  rcases eq_or_ne T 0 with rfl | ht
  · rw [show S.arena.emb ∘ (0 : X → A) = 0 from funext (fun _ => map_zero _)]
    simp
  obtain ⟨c,hc,hi⟩ := common_integer T
  have hn := smul_ne_zero hc ht
  have he : S.arena.emb ∘ (c • T) ≠ 0 := by simpa [funext_iff] using hn
  have eq := h.exact_price L hi
  rw [← WithBot.coe_eq_coe,← S.cold.price.val_eq_real _ he,← H.val_eq_real _ hn,
    show S.arena.emb ∘ (c • T) = S.arena.emb c • (S.arena.emb ∘ T)
      from funext (fun x => map_mul S.arena.emb c (T x)),
    S.cold.price.val_smul,H.val_smul,S.cold_emb,trivAV_eq_one hc,logBot_one,
    zero_add,zero_add] at eq
  exact eq

end OAI.NumberTheory.Beal.Gauss
end
end FileGBCore

section FileGBSlice
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
GaussPart01 source SHA256 a460e7a0ac046e3da50b63d28c6b8e76017a9151b16ae5a7b5926720d272ae86.
The separation argument below projects onto every term with the
prescribed degree at once. No multiplicity factor is paid in the
estimate at infinity. For the cold price the individual words suffice.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Slice

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price (archEu archEu_sum_le)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField Filter Real
open scoped BigOperators Classical

variable {ν I X : Type} [Fintype X]

private theorem pow_opp (m n : ℕ) (h : m ≠ n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ m = -(z ^ n) := by
  wlog h' : n < m generalizing m n
  · obtain ⟨z,hz,e⟩ := this n m h.symm ((le_of_not_gt h').lt_of_ne h)
    exact ⟨_,hz,by rw [e, neg_neg]⟩
  have hn : 0 < m - n := by omega
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hn
  refine ⟨z, ?_, ?_⟩
  · apply (pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').mp
    rw [← norm_pow, e]; simp
  · rw [← Nat.sub_add_cancel h'.le, pow_add, e, neg_one_mul]

private theorem mon_opp (d e : ν →₀ ℕ) (h : d ≠ e) :
    ∃ g : ν → ℂ, (∀ j, ‖g j‖ = 1) ∧ mon d g = -mon e g := by
  classical
  have : ∃ j, d j ≠ e j := by
    by_contra! hg
    exact h (Finsupp.ext hg)
  obtain ⟨j,hj⟩ := this
  obtain ⟨z,hz,p⟩ := pow_opp _ _ hj
  let g (x : ν) := if x = j then z else 1
  refine ⟨g, fun x => by unfold g; split <;> simp [hz], ?_⟩
  have val (m : ν →₀ ℕ) : mon m g = z ^ m j := by
    rw [mon, Finsupp.prod, Finset.prod_eq_single j]
    · simp [g]
    · intro x _ hx; simp [g, hx]
    · intro h; simp only [Finsupp.mem_support_iff, not_not] at h; simp [h]
  rw [val, val, p]

set_option maxHeartbeats 420000 in
theorem isolate {G D : Type} [Mul G] [DecidableEq D] (p : G → Prop) (χ : D → G → ℂ)
    (hm : ∀ d (g z : G), χ d (g*z) = χ d g * χ d z) (m : D)
    (sep : ∀ e, e ≠ m → ∃ g, ‖χ m g‖ = 1 ∧ χ e g = -χ m g ∧ ∀ z, p z → p (g*z))
    (y : G) (hy : p y) (d : I → D) (s : Finset I) (C : ℝ) (a : I → X → ℂ)
    (h : ∀ z, p z → ∑ x, ‖∑ j ∈ s, χ (d j) z * a j x‖ ≤ C) :
    ‖χ m y‖ * ∑ x, ‖∑ j ∈ s, if d j = m then a j x else 0‖ ≤ C := by
  classical
  induction s using Finset.strongInductionOn generalizing a C with
  | _ s ih =>
  by_cases hs : ∃ i ∈ s, d i ≠ m
  · obtain ⟨i,hi,hdi⟩ := hs
    obtain ⟨g,hg,hge,hp⟩ := sep _ hdi
    let b (j : I) (x : X) := (χ m g + χ (d j) g) * a j x
    have nb (x : X) :
        ‖∑ j ∈ s.erase i, if d j = m then b j x else 0‖ =
        2 * ‖∑ j ∈ s, if d j = m then a j x else 0‖ := by
      have aux :
          (∑ j ∈ s.erase i, if d j = m then b j x else 0) =
          (χ m g + χ m g) * ∑ j ∈ s, if d j = m then a j x else 0 := by
        rw [Finset.sum_erase_eq_sub hi,ite_eq_right hdi,sub_zero,Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          by_cases hj : d j = m <;> simp [b,hj]
      rw [aux,← two_mul,norm_mul,norm_mul,hg]
      norm_num
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    rw [mul_left_comm 2,Finset.mul_sum]
    simp_rw [← nb]
    refine ih _ (Finset.erase_ssubset hi) _ _ ?_
    intro z hz
    rw [two_mul]
    apply le_trans _ (add_le_add (h z hz) (h _ (hp z hz)))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have calc1 :
        ∑ j ∈ s.erase i, χ (d j) z * b j x =
          χ m g * ∑ j ∈ s, χ (d j) z * a j x + ∑ j ∈ s, χ (d j) (g*z) * a j x := by
      rw [Finset.sum_erase_eq_sub hi,show b i x = 0 by simp [b,hge],mul_zero,sub_zero,
        Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hm]; dsimp only [b]; ring
    rw [calc1]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul,hg,one_mul])
  · push Not at hs
    rw [Finset.mul_sum]
    apply le_trans _ (h y hy)
    refine Finset.sum_le_sum fun x _ => le_of_eq ?_
    rw [← norm_mul,Finset.mul_sum]
    exact congrArg norm (Finset.sum_congr rfl fun j hj => by simp [hs j hj])

theorem project (r : ν → ℝ) (m : ν →₀ ℕ) (d : I → ν →₀ ℕ)
    (s : Finset I) (C : ℝ) (a : I → X → ℂ)
    (h : ∀ z : ν → ℂ, (∀ j, ‖z j‖ = exp (r j)) →
      ∑ x, ‖∑ j ∈ s, mon (d j) z * a j x‖ ≤ C) :
    exp (wt m r) * ∑ x, ‖∑ j ∈ s, if d j = m then a j x else 0‖ ≤ C := by
  let y : ν → ℂ := fun j => exp (r j)
  have hy (j) : ‖y j‖ = exp (r j) := by simp [y]
  rw [← mon_radius (f := normHom) (x := y) hy m]
  refine isolate (fun z : ν → ℂ => ∀ j, ‖z j‖ = exp (r j)) mon mon_mul m ?_ y hy d s C a h
  intro e he
  obtain ⟨g,hg,hge⟩ := mon_opp _ _ he
  exact ⟨g,by simp [mon,Finsupp.prod,norm_prod,hg],hge,fun z hz j => by simp [hg,hz]⟩

theorem radial (r : ℝ) (m : ℕ) (d : I → ℕ) (s : Finset I) (C : ℝ) (a : I → X → ℂ)
    (h : ∀ z : ℂ, ‖z‖ = exp r → ∑ x, ‖∑ j ∈ s, z ^ d j * a j x‖ ≤ C) :
    exp (m * r) * ∑ x, ‖∑ j ∈ s, if d j = m then a j x else 0‖ ≤ C := by
  let y : ℂ := exp r
  have hy : ‖y‖ = exp r := by simp [y]
  rw [exp_nat_mul,← hy,← norm_pow]
  refine isolate (fun z : ℂ => ‖z‖ = exp r) (fun k z => z^k) (fun k g z => mul_pow g z k)
    m ?_ y hy d s C a h
  intro e he
  obtain ⟨g,hg,hge⟩ := pow_opp _ _ he
  exact ⟨g,by simp [hg],hge,fun z hz => by simp [hg,hz]⟩

end OAI.NumberTheory.Beal.Gauss.Slice
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Slice

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price (archEu archEu_sum_le)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField Filter Real
open scoped BigOperators Classical

variable {A K X J : Type} [Field A] [Field K] [Fintype J] {n : ℕ}
variable (B : J → X → A) (d : J → ℕ)

def total (f : Fin n → J) : ℕ := ∑ i, d (f i)

def cap (n : ℕ) := n * Finset.univ.sup d + 1

theorem below (f : Fin n → J) : total d f < cap d n := by
  refine Nat.lt_succ_of_le ((Finset.sum_le_sum (g := fun _ => Finset.univ.sup d)
    (s := Finset.univ) (f := fun i => d (f i)) fun i _ =>
      Finset.le_sup (f := d) (Finset.mem_univ (f i))).trans_eq ?_)
  simp

def word (f : Fin n → J) : (Fin n → X) → A := tpi fun i => B (f i)

def level (n k : ℕ) : (Fin n → X) → A :=
  ∑ f : Fin n → J, if total d f = k then word B f else 0

def low (n : ℕ) (M b : ℝ) : (Fin n → X) → A :=
  ∑ k ∈ (Finset.range (cap d n)).filter (fun k : ℕ => M * (k:ℝ) < n * b), level B d n k

def high (n : ℕ) (M b : ℝ) : (Fin n → X) → A :=
  ∑ f : Fin n → J, if M * total d f < n * b then 0 else word B f

theorem split_sum (n : ℕ) (M b : ℝ) :
    tpow (∑ j, B j) n = low B d n M b + high B d n M b := by
  unfold low level high
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_filter,Finset.mem_range,below,true_and]
  rw [← Finset.sum_add_distrib]
  funext x
  rw [Finset.sum_apply]
  simp_rw [tpow_apply,Finset.sum_apply,Fintype.prod_sum]
  exact Finset.sum_congr rfl fun f _ => by
    by_cases hf : M * total d f < n * b <;> simp [hf,word]

theorem eval_pow (τ : A →+* ℂ) (n : ℕ) (z : ℂ) (x : Fin n → X) :
    ∑ f : Fin n → J, z ^ total d f * τ (word B f x) =
      ∏ i, ∑ j, z ^ d j * τ (B j (x i)) := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [word,total,tpi_apply,map_prod,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

variable [Fintype X] {M a b t u : ℝ} {τ : A →+* ℂ}

theorem circle (n : ℕ)
    (h : ∀ z : ℂ, ‖z‖ = exp (-M) → ∑ x, ‖∑ j, z ^ d j * τ (B j x)‖ ≤ exp a)
    (z : ℂ) (hz : ‖z‖ = exp (-M)) :
    ∑ x : Fin n → X, ‖∑ f : Fin n → J, z ^ total d f * τ (word B f x)‖ ≤ exp (n*a) := by
  simp_rw [eval_pow,norm_prod,exp_nat_mul]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => X)
    (fun _ x => ‖∑ j, z ^ d j * τ (B j x)‖)]
  simpa using pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (h z hz) n

theorem one_level (n k : ℕ)
    (h : ∀ z : ℂ, ‖z‖ = exp (-M) → ∑ x, ‖∑ j, z ^ d j * τ (B j x)‖ ≤ exp a) :
    archEu (.mk τ) (level B d n k) ≤ exp (n*a + M*k) := by
  refine (eu_le τ _).trans ?_
  have cost := radial (-M) k (total d) Finset.univ (exp (n*a)) (fun f x => τ (word B f x))
    (circle B d n h)
  rw [show n*a + M*k = n*a - k*(-M) by ring,exp_sub,le_div_iff₀' (exp_pos _)]
  simpa only [level,Finset.sum_apply,map_sum,ite_apply,Pi.zero_apply,apply_ite τ,map_zero] using cost

theorem low_bound (n : ℕ) (b : ℝ)
    (h : ∀ z : ℂ, ‖z‖ = exp (-M) → ∑ x, ‖∑ j, z ^ d j * τ (B j x)‖ ≤ exp a) :
    archEu (.mk τ) (low B d n M b) ≤ cap d n * exp (n * (a + b)) := by
  unfold low
  refine (archEu_sum_le _ _ _).trans ?_
  apply le_trans (b := ∑ _k ∈ (Finset.range (cap d n)).filter (fun k : ℕ => M * (k:ℝ) < n * b),
    exp (n * (a + b)))
  · refine Finset.sum_le_sum fun k hk => (one_level B d n k h).trans (exp_le_exp.mpr ?_)
    rw [mul_add]
    exact add_le_add le_rfl (Finset.mem_filter.mp hk).2.le
  · rw [Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact_mod_cast (Finset.card_filter_le ..).trans_eq (Finset.card_range _)

theorem growth {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, log (cap d n) ≤ (n:ℝ)*ε := by
  have hl := tendsto_log_linear ((Finset.univ.sup d : ℕ) : ℝ) (Nat.cast_nonneg _)
  filter_upwards [eventually_gt_atTop (0:ℕ),hl.eventually_le_const he] with n hn ha
  have h := (div_le_iff₀' (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp ha
  simpa [cap] using h

variable {H : ColdPrice A} {L : Layout Plane X} {S : Finset Plane}

def overhead (S : Finset Plane) (J : Type) [Fintype J] :=
  Flat.width S * log (Fintype.card J)

theorem upper (hs : S.Nonempty) (hl : L.supp ⊆ S) (n : ℕ)
    (ht : 0 < t) (hb : ∀ j, H.val L (B j) ≤ ↑(u - t*M*d j)) (b : ℝ) :
    H.val (L.pow n) (high B d n M b) ≤ ↑((n:ℝ)*(u - t*b + overhead S J)) := by
  unfold high
  refine (H.val_sum_le hs ((L.supp_pow n).trans hl)
    (b := ↑((n:ℝ)*(u - t*b))) ?_).trans_eq ?_
  · intro f
    split
    · simp
    · rename_i hf
      have h : (∑ i, (u - t*M*d (f i))) ≤ n*(u - t*b) := by
        rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,← Finset.mul_sum,← Nat.cast_sum]
        change n*u - t*M*total d f ≤ _
        linarith only [mul_le_mul_of_nonneg_left (not_lt.mp hf) ht.le]
      refine le_trans ?_ (WithBot.coe_le_coe.mpr h)
      rw [WithBot.coe_sum,word,Layout.pow,H.val_tpi]
      exact Finset.sum_le_sum fun i _ => hb (f i)
  · rw [← WithBot.coe_add,WithBot.coe_eq_coe]
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow,overhead]
    ring

end OAI.NumberTheory.Beal.Gauss.Slice
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Slice

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price (archEu archEu_sum_le)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField Filter Real
open scoped BigOperators Classical

variable {A K X J : Type} [Field A] [Field K] [Fintype X] [Fintype J]
variable {H : ColdPrice A} {L : Layout Plane X} {S : Finset Plane}
  {i : K →+* A} {T : X → A} {M a u t ε : ℝ} {σ : K →+* ℂ}

/- The same vector Z works at every extension of the selected embedding.
The positive price gap is independent of the alphabet and of the embedding. -/
theorem cut (hs : S.Nonempty) (hl : L.supp ⊆ S) (ht : 0 < t) (he : 0 < ε)
    (B : J → X → A) (d : J → ℕ) (eq : ∑ j, B j = T)
    (hb : ∀ j, H.val L (B j) ≤ ↑(u - t*M*d j))
    (ha : ∀ τ : A →+* ℂ, τ.comp i = σ → ∀ z : ℂ, ‖z‖ = exp (-M) →
      ∑ x, ‖∑ j, z ^ d j * τ (B j x)‖ ≤ exp a) :
    ∀ᶠ n : ℕ in atTop, ∃ Z, H.val (L.pow n) Z ≤ ↑((n:ℝ)*(H.real L T - t*(ε/2))) ∧
      ∀ τ : A →+* ℂ, τ.comp i = σ →
        archEu (.mk τ) (tpow T n - Z) ≤
          exp (n * (a + (u + overhead S J - H.real L T)/t + ε)) := by
  let v := u + overhead S J - H.real L T
  let b := v/t + ε/2
  filter_upwards [growth d (half_pos he)] with n hn
  refine ⟨high B d n M b,(upper B d hs hl n ht hb b).trans_eq ?_,fun τ hτ => ?_⟩
  · have hx := mul_div_cancel₀ v ht.ne'
    change t * (v / t) = v at hx
    rw [show u - t*b + overhead S J = H.real L T - t*(ε/2) by
      dsimp only [b]
      rw [mul_add,hx]
      dsimp only [v]
      ring]
  · have hsplit : tpow T n - high B d n M b = low B d n M b := by
      rw [← eq,split_sum B d n M b,add_sub_cancel_right]
    rw [hsplit]
    refine (low_bound B d n b (ha τ hτ)).trans ?_
    have hcap : 0 < (cap d n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    calc
      _ = exp (log (cap d n) + n*(a+b)) := by rw [exp_add,exp_log hcap]
      _ ≤ exp (n * (a + v/t + ε)) := by
        apply exp_le_exp.mpr
        dsimp only [b]
        linarith only [hn]

theorem budget [NumberField K] (hs : S.Nonempty) (hl : L.supp ⊆ S) (ht : 0 < t)
    (I : (K →+* ℂ) → Type) [∀ σ, Fintype (I σ)]
    (B : ∀ σ, I σ → X → A) (d : ∀ σ, I σ → ℕ)
    (M u a : (K →+* ℂ) → ℝ) (eq : ∀ σ, ∑ j, B σ j = T)
    (hb : ∀ σ j, H.val L (B σ j) ≤ ↑(u σ - t*M σ*d σ j))
    (ha : ∀ σ, ∀ τ : A →+* ℂ, τ.comp i = σ → ∀ z : ℂ, ‖z‖ = exp (-M σ) →
      ∑ x, ‖∑ j, z ^ d σ j * τ (B σ j x)‖ ≤ exp (a σ)) :
    Budget H i L T (fun σ => a σ + (u σ + overhead S (I σ) - H.real L T)/t) := by
  intro ε he
  exact ⟨t*(ε/2),mul_pos ht (half_pos he),
    eventually_all.mpr fun σ => cut hs hl ht he (B σ) (d σ) (eq σ) (hb σ) (ha σ)⟩

end OAI.NumberTheory.Beal.Gauss.Slice
end

/-
SPDX-License-Identifier: Apache-2.0
Parts of the coefficient and transfer arguments are adapted from
OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, GaussPart02.
Source SHA256 d40ef50a6214a239f42cc38f13c9806669d6fb08d9e7449f62390d5cd8234d7f.
One power and one coefficient are used at all embeddings and all
finite places. The separate deformation variable is evaluated at
one only after projection onto the chosen coefficient.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Deform

open Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Real
open scoped BigOperators Classical

variable {ν X A B : Type}

abbrev Extra (ν : Type) := ν ⊕ Unit

def put {R : Type} (w : ν → R) (y : R) : Extra ν → R := Sum.elim w (fun _ => y)

def main (d : Extra ν →₀ ℕ) : ν →₀ ℕ := (Finsupp.sumFinsuppEquivProdFinsupp d).1

def index (d : Extra ν →₀ ℕ) : ℕ := d (.inr ())

theorem recover (d : Extra ν →₀ ℕ) :
    (main d).sumElim (Finsupp.single () (index d)) = d := by
  ext x
  rcases x with j | ⟨⟩
  · simp only [Finsupp.sumElim_inl,main,Finsupp.fst_sumFinsuppEquivProdFinsupp]
  · simp [index]

theorem weight (d : Extra ν →₀ ℕ) (w : ν → ℝ) (y : ℝ) :
    wt d (put w y) = wt (main d) w + index d * y := by
  conv_lhs => rw [← recover d]
  simp only [wt,LinearMap.coe_mk,AddHom.coe_mk,Finsupp.sum_sumElim,Function.comp_def,
    put,Sum.elim_inl,Sum.elim_inr]
  rw [Finsupp.sum_single_index (by simp)]

theorem factor {R : Type} [CommMonoid R] (d : Extra ν →₀ ℕ) (w : ν → R) (y : R) :
    mon d (put w y) = mon (main d) w * y ^ index d := by
  conv_lhs => rw [← recover d]
  simp only [mon,Finsupp.prod_sumElim,Function.comp_def,put,Sum.elim_inl,Sum.elim_inr]
  rw [Finsupp.prod_single_index (by simp)]

variable [Field A] [Field B]

def close : MvPolynomial (Extra ν) A →+* MvPolynomial ν A :=
  MvPolynomial.eval₂Hom MvPolynomial.C (put MvPolynomial.X 1)

def block (F : X → MvPolynomial (Extra ν) A) (m : ν →₀ ℕ) (d : Extra ν →₀ ℕ) :
    X → A := if main d = m then coeff F d else 0

theorem closed_coeff {F : X → MvPolynomial (Extra ν) A}
    {D : Finset (Extra ν →₀ ℕ)} (hD : ∀ x, (F x).support ⊆ D) (m : ν →₀ ℕ) :
    ∑ d : D, block F m d.val = coeff (close ∘ F) m := by
  funext x
  have he : close (F x) =
      ∑ d : D, MvPolynomial.monomial (main d.val) ((F x).coeff d.val) := by
    unfold close
    rw [expand (hD x)]
    exact Finset.sum_congr rfl fun d _ => by
      rw [factor,one_pow,mul_one,mul_comm,MvPolynomial.monomial_eq]
      rfl
  rw [Finset.sum_apply,coeff,Function.comp_apply,he,MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [block,ite_apply,Pi.zero_apply,coeff,MvPolynomial.coeff_monomial]

theorem commute {ι : Type} {P : X → MvPolynomial ι A} {R : Type} [CommSemiring R]
    (f : MvPolynomial ι A →+* R) (n : ℕ) :
    f ∘ tpow P n = tpow (f ∘ P) n := by
  funext x
  simp only [Function.comp_apply,tpow_apply,map_prod]

theorem at_one {F : X → MvPolynomial (Extra ν) A} {P : X → MvPolynomial ν A}
    (hc : close ∘ F = P) (n : ℕ) {D : Finset (Extra ν →₀ ℕ)}
    (hD : ∀ x, (tpow F n x).support ⊆ D) (m : ν →₀ ℕ) :
    ∑ d : D, block (tpow F n) m d.val = coeff (tpow P n) m := by
  rw [closed_coeff hD,commute,hc]

variable [Fintype X] {F : X → MvPolynomial (Extra ν) A}

theorem circle (τ : A →+* ℂ) (m : ν →₀ ℕ) (r : ν → ℝ) (z : ℂ) (a : ℝ)
    {D : Finset (Extra ν →₀ ℕ)} (hD : ∀ x, (F x).support ⊆ D)
    (ha : ∀ w : ν → ℂ, (∀ j, ‖w j‖ = exp (r j)) →
      anorm τ (put w z) F ≤ exp a) :
    ∑ x, ‖∑ d : D, z ^ index d.val * τ (block F m d.val x)‖ ≤ exp (a - wt m r) := by
  rw [exp_sub,le_div_iff₀' (exp_pos _)]
  have h := Slice.project (I := D) r m (fun d => main d.val) Finset.univ (exp a)
    (fun d x => z ^ index d.val * τ (coeff F d.val x))
  have aux : ∀ w : ν → ℂ, (∀ j, ‖w j‖ = exp (r j)) →
      ∑ x, ‖∑ d : D, mon (main d.val) w * (z ^ index d.val * τ (coeff F d.val x))‖
        ≤ exp a := by
    intro w hw
    refine le_trans ?_ (ha w hw)
    refine Finset.sum_le_sum fun x _ => le_of_eq ?_
    rw [expand (hD x)]
    exact congrArg norm (Finset.sum_congr rfl fun d _ => by rw [factor,mul_assoc]; rfl)
  refine le_trans ?_ (h aux)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => le_of_eq ?_) (exp_pos _).le
  exact congrArg norm (Finset.sum_congr rfl fun d _ => by
    by_cases hd : main d.val = m <;> simp [block,hd])

theorem circle_pow (τ : A →+* ℂ) (n : ℕ) (m : ν →₀ ℕ) (r : ν → ℝ) (z : ℂ) (a : ℝ)
    {D : Finset (Extra ν →₀ ℕ)} (hD : ∀ x, (tpow F n x).support ⊆ D)
    (ha : ∀ w : ν → ℂ, (∀ j, ‖w j‖ = exp (r j)) →
      anorm τ (put w z) F ≤ exp a) :
    ∑ x, ‖∑ d : D, z ^ index d.val * τ (block (tpow F n) m d.val x)‖ ≤
      exp (n*a - wt m r) := by
  refine circle τ m r z _ hD fun w hw => ?_
  rw [anorm_tpow,exp_nat_mul]
  exact pow_le_pow_left₀ (anorm_nonneg ..) (ha w hw) n

end OAI.NumberTheory.Beal.Gauss.Deform
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Deform
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {A B ν X : Type} [Field A] [Field B] [Finite ν] [Finite X]
variable {P : X → MvPolynomial ν A} {L : Layout Plane X}

private theorem small_overhead (P : X → MvPolynomial ν A) {c ε : ℝ}
    (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ D : Finset (ν →₀ ℕ),
      (∀ x, (tpow P n x).support ⊆ D) ∧ c * Real.log D.card ≤ n * ε := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite ν
  let m := Finset.univ.sup fun x => (P x).totalDegree
  let k : ℝ := Fintype.card ν
  have hl := (tendsto_log_linear m (by positivity)).const_mul (c*k)
  rw [mul_zero] at hl
  filter_upwards [eventually_gt_atTop (0:ℕ),hl.eventually_le_const hε] with n hn hl
  let D := Finset.univ.biUnion fun x => (tpow P n x).support
  refine ⟨D,fun x d hd => Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hd⟩, ?_⟩
  rcases D.eq_empty_or_nonempty with hd | hd
  · rw [hd, Finset.card_empty, Nat.cast_zero, Real.log_zero, mul_zero]; positivity
  have hcard : D.card ≤ (n*m+1)^Fintype.card ν := by
    apply MvPolynomial.Finsupp.card_le_of_degree_le
    intro d hd
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hd
    calc
      _ ≤ (tpow P n x).totalDegree := MvPolynomial.degree_le_totalDegree hx
      _ ≤ ∑ j, (P (x j)).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _j : Fin n, m := Finset.sum_le_sum fun j _ =>
        Finset.le_sup (f := fun y => (P y).totalDegree) (Finset.mem_univ (x j))
      _ = _ := by simp
  rw [← mul_div_assoc, mul_assoc, div_le_iff₀' (by positivity)] at hl
  apply le_trans _ hl
  apply mul_le_mul_of_nonneg_left _ hc
  unfold k
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hd.card_pos) (by exact_mod_cast hcard)

omit [Finite ν] in
private theorem expand_price (p : PriceAt B) (e : A →+* B) (z : ν → B)
    (w : ν → ℝ) (hz : ∀ j, p.av (z j) = Real.exp (-w j))
    (hn : MvPolynomial.eval₂Hom e z ∘ P ≠ 0)
    {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {D : Finset (ν →₀ ℕ)} (hD : ∀ x, (P x).support ⊆ D) :
    ∃ d, coeff P d ≠ 0 ∧
      p.price.real L (MvPolynomial.eval₂Hom e z ∘ P) ≤
      p.price.real L (e ∘ coeff P d) - wt d w + Flat.width s * Real.log D.card := by
  have dec : MvPolynomial.eval₂Hom e z ∘ P =
      ∑ d : D, mon d.val z • (e ∘ coeff P d.val) := by
    funext x
    rw [Finset.sum_apply]
    exact expand (hD x) _ _
  rw [dec] at hn
  obtain ⟨d,hne,h⟩ := p.price.exists_term_real hs hL hn
  have hd : e ∘ coeff P d.val ≠ 0 := fun h => hne (by rw [h, smul_zero])
  have hz' : mon d.val z ≠ 0 := fun h => hne (by rw [h, zero_smul])
  rw [← dec, real_smul _ _ hz' hd, Fintype.card_coe,
    mon_radius (f := p.av) (w := -w) hz, Real.log_exp, map_neg] at h
  refine ⟨_, fun hh => hd (by rw [hh]; funext; exact map_zero _), ?_⟩
  rwa [sub_eq_neg_add]

private theorem extract_eval (p : PriceAt B) (e : A →+* B) (z : ν → B)
    (w : ν → ℝ) (hz : ∀ j, p.av (z j) = Real.exp (-w j))
    (L : Layout Plane X)
    (hne : MvPolynomial.eval₂Hom e z ∘ P ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ d, PowerCoeff L P ε n d ∧
      n * p.price.real L (MvPolynomial.eval₂Hom e z ∘ P) ≤
      p.price.real (L.pow n) (e ∘ coeff (tpow P n) d) - wt d w + n * ε := by
  classical
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  filter_upwards [eventually_gt_atTop (0:ℕ),small_overhead P (p.price.width_nonneg _ hs) hε]
    with n hn hsmall
  obtain ⟨D,hD,hsmall⟩ := hsmall
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨d,hd,h⟩ := expand_price p e z w hz (by rw [commute]; exact tpow_ne_zero hne n)
    hs hL' hD
  rw [commute, real_tpow _ _ hne] at h
  refine ⟨d,⟨hn,hd,?_⟩, h.trans (by gcongr)⟩
  have hP : P ≠ 0 := fun h => hne (by rw [h]; funext; exact map_zero _)
  intro B' _ a q hg w'
  have h' := hg.lower w' hs hL' hD hd
  rw [commute, real_tpow _ _ (eval_ne (hg.inj w') hP)] at h'
  exact h'.trans (add_le_add le_rfl hsmall)

variable {a b : Arena A B} {p q : PriceAt B}

theorem eventual (hg : Good a p) (L : Layout Plane X)
    (hP : P ≠ 0) (w : ν → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ d, PowerCoeff L P ε n d ∧
      n * poly a p L P w ≤
      p.price.real (L.pow n) (a.emb ∘ coeff (tpow P n) d) - wt d w + n * ε :=
  extract_eval p a.emb (a.x w) w (hg.generic.av_x w) L (eval_ne (hg.inj w) hP) hε

end OAI.NumberTheory.Beal.Gauss.Deform
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Deform
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology Real
open scoped BigOperators Classical

variable {K A X ν : Type} [Field K] [NumberField K] [Field A] [CharZero A]
  [Algebra.IsAlgebraic ℚ A] [Fintype X] [Finite ν]
  {i : K →+* A} {H : ColdPrice A} {S : PriceSystem i}
  {L : Layout Plane X} {P : X → MvPolynomial ν A} {F : X → MvPolynomial (Extra ν) A}
  {s : Finset Plane} {d : Params K ν} {ε : ℝ}

theorem cold (hs : JointCore H S) (hs' : s.Nonempty) (hl : L.supp ⊆ s)
    (hf : F ≠ 0) (n : ℕ) (m : ν →₀ ℕ) (w : ν → ℝ) (t M : ℝ)
    {D : Finset (Extra ν →₀ ℕ)} (hD : ∀ x, (tpow F n x).support ⊆ D)
    (j : D) :
    H.val (L.pow n) (block (tpow F n) m j.val) ≤
      ↑(n * poly S.arena S.cold L F (put w (-(t*M))) + wt m w +
        Slice.overhead s D - t*M*index j.val) := by
  unfold block
  split
  · rename_i he
    by_cases hn : coeff (tpow F n) j.val = 0
    · simp [hn]
    have hg := hs.core.cold_good
    have hz := hg.lower (put w (-(t*M))) hs' ((L.supp_pow n).trans hl) hD hn
    rw [commute,real_tpow _ _ (eval_ne (hg.inj _) hf),weight,he] at hz
    have emb : S.arena.emb ∘ coeff (tpow F n) j.val ≠ 0 := by
      simpa [funext_iff] using hn
    rw [← hs.agree,S.cold.price.val_eq_real _ emb,WithBot.coe_le_coe]
    unfold poly Slice.overhead
    rw [Fintype.card_coe]
    linarith only [hz]
  · simp

variable {G : (K →+* ℂ) → X → MvPolynomial (Extra ν) A}
  {M a : (K →+* ℂ) → ℝ}

def Arch (i : K →+* A) (d : Params K ν) (G : (K →+* ℂ) → X → MvPolynomial (Extra ν) A)
    (M a : (K →+* ℂ) → ℝ) : Prop :=
  ∀ σ, ∀ τ : A →+* ℂ, τ.comp i = σ → ∀ z : ℂ, ‖z‖ = exp (-M σ) →
    ∀ w : ν → ℂ, (∀ j, ‖w j‖ = exp (d.radius σ j)) →
      anorm τ (put w z) (G σ) ≤ exp (a σ)

def price (S : PriceSystem i) (d : Params K ν) (L : Layout Plane X)
    (G : (K →+* ℂ) → X → MvPolynomial (Extra ν) A)
    (M : (K →+* ℂ) → ℝ) (σ : K →+* ℂ) : ℝ :=
  poly S.arena S.cold L (G σ) (put (d.w₁ σ) (-(d.t*M σ)))

theorem nonzero (hP : P ≠ 0) (hG : close ∘ F = P) : F ≠ 0 := by
  rintro rfl
  apply hP
  rw [← hG]
  funext x
  exact map_zero _

theorem lift_budget (hs : JointCore H S) (hs' : s.Nonempty) (hl : L.supp ⊆ s)
    (hP : P ≠ 0) (hG : ∀ σ, close ∘ G σ = P) (ha : Arch i d G M a)
    (n : ℕ) (m : ν →₀ ℕ) (D : (K →+* ℂ) → Finset (Extra ν →₀ ℕ))
    (hD : ∀ σ x, (tpow (G σ) n x).support ⊆ D σ) :
    Budget H i (L.pow n) (coeff (tpow P n) m) (fun σ =>
      n*a σ - wt m (d.radius σ) +
      (n * price S d L G M σ + wt m (d.w₁ σ) + Slice.overhead s (D σ) +
        Slice.overhead s (D σ) - H.real (L.pow n) (coeff (tpow P n) m))/d.t) := by
  refine Slice.budget hs' ((L.supp_pow n).trans hl) d.ht
    (fun σ => D σ) (fun σ j => block (tpow (G σ) n) m j.val)
    (fun _ j => index j.val) M
    (fun σ => n * price S d L G M σ + wt m (d.w₁ σ) + Slice.overhead s (D σ))
    (fun σ => n*a σ - wt m (d.radius σ)) ?_ ?_ ?_
  · exact fun σ => at_one (hG σ) n (hD σ) m
  · exact fun σ => cold hs hs' hl (nonzero hP (hG σ)) n m (d.w₁ σ) d.t (M σ) (hD σ)
  · exact fun σ τ hτ z hz => circle_pow τ n m (d.radius σ) z (a σ) (hD σ) (ha σ τ hτ z hz)

end OAI.NumberTheory.Beal.Gauss.Deform
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Deform

open Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.TwoSided
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology Real
open scoped BigOperators Classical

variable {K A X ν : Type} [Field K] [NumberField K] [Field A]
  {i : K →+* A} {H : ColdPrice A} {S : PriceSystem i}
  {d : Params K ν} {ε : ℝ}

private theorem weight_radius (σ : K →+* ℂ) (m : ν →₀ ℕ) :
    d.t * wt m (d.radius σ) = wt m (d.w₁ σ) - wt m d.w +
      d.q * (wt m (d.w₂ σ) - wt m d.w) := by
  have hr : d.t • d.radius σ = d.w₁ σ - d.w + d.q • (d.w₂ σ - d.w) := by
    funext j
    simp [Params.radius,mul_div_cancel₀ _ d.ht.ne']
  rw [← smul_eq_mul,← map_smul,hr,map_add,map_sub,map_smul,map_sub,smul_eq_mul]

private theorem settle {n t q a h c z y u r r₁ r₂ ρ E e : ℝ}
    (ht : 0 < t) (hq : 0 ≤ q) (he : 0 ≤ n*e) (hE : E ≤ n*(e/3))
    (hm : t*ρ = r₁ - r + q*(r₂ - r))
    (hl : n*c ≤ h - r + n*(e/3)) (hu : h - r₂ ≤ n*y + n*(e/3)) :
    t*(n*a - ρ + (n*z + r₁ + E + E - h)/t) ≤
      n*(t*(a + (z-u)/t) + (u-(c-e)) + q*(y-(c-e))) := by
  rw [mul_add t,mul_div_cancel₀ _ ht.ne',mul_add t,mul_div_cancel₀ _ ht.ne']
  have hv : h - r₂ - (h-r) ≤ n*(y-(c-e)) := by linarith only [he,hl,hu]
  linarith only [hE,hl,hm,mul_le_mul_of_nonneg_left hv hq]

private theorem finite {f g : Profile S ν} {b c n : ℝ} (hs : Core S)
    (hg : Bounded S g) (hf : Bounded S f)
    (h : ∀ p : PriceAt S.B, Good S.arena p → n * (c - f p d.w) ≤ b - g p d.w) :
    n * (∑ v ∈ d.V, v.place.weight * S.mean v d.t (fun s => c - f (S.lab s) d.w)) ≤
      ∑ v ∈ d.V, v.place.weight * S.mean v d.t (fun s => b - g (S.lab s) d.w) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_left_comm n,← Mean.mul]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  apply Mean.mono _ (((Mean.Bdd.const _).sub (hf _ _ _)).smul n)
    ((Mean.Bdd.const _).sub (hg _ _ _))
  intro s
  exact h _ (hs.good s)

variable [CharZero A] [Algebra.IsAlgebraic ℚ A] [Fintype X] [Finite ν]
  {L : Layout Plane X} {P : X → MvPolynomial ν A}
  {G : (K →+* ℂ) → X → MvPolynomial (Extra ν) A}
  {M a : (K →+* ℂ) → ℝ}

private theorem bounded (hs : Core S) (L : Layout Plane X) (T : X → A) :
    Bounded S (ν := ν) (fun p _ => p.price.real L (S.arena.emb ∘ T)) :=
  fun v t _ => hs.bdd_real L _ v t

set_option maxHeartbeats 640000 in
private theorem finite_coeff (hs : Core S) (L : Layout Plane X)
    {n : ℕ} {m : ν →₀ ℕ} (e : PowerCoeff L P (ε/3) n m)
    (he : 0 ≤ (n:ℝ)*ε)
    (lo : n * poly S.arena S.cold L P d.w ≤
      S.cold.price.real (L.pow n) (S.arena.emb ∘ coeff (tpow P n) m) - wt m d.w + n*(ε/3)) :
    (n:ℝ) * (∑ v ∈ d.V, v.place.weight * S.mean v d.t (fun s =>
      poly S.arena S.cold L P d.w - ε - (S.polyProf L P) (S.lab s) d.w)) ≤
      ∑ v ∈ d.V, v.place.weight * S.mean v d.t (fun s =>
        S.cold.price.real (L.pow n) (S.arena.emb ∘ coeff (tpow P n) m) -
        (S.lab s).price.real (L.pow n) (S.arena.emb ∘ coeff (tpow P n) m)) := by
  refine finite (d := d) (S := S) (f := S.polyProf L P)
    (g := fun p _ => p.price.real (L.pow n) (S.arena.emb ∘ coeff (tpow P n) m))
    (b := S.cold.price.real (L.pow n) (S.arena.emb ∘ coeff (tpow P n) m))
    (n := n) (c := poly S.arena S.cold L P d.w - ε) hs
    (bounded (ν := ν) hs (L.pow n) (coeff (tpow P n) m)) (hs.bounded_poly (P := P) L) ?_
  intro p hg
  dsimp only [PriceSystem.polyProf]
  linarith only [lo,e.le hg d.w,he]

set_option maxHeartbeats 1350000 in
private theorem approximate (hs : JointCore H S) (L : Layout Plane X)
    (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) (hG : ∀ σ, close ∘ G σ = P)
    (ha : Arch i d G M a) (he : 0 < ε) :
    PolynomialFormula S d (fun σ =>
      a σ + (price S d L G M σ - poly S.arena S.cold L P (d.w₁ σ))/d.t)
      (S.polyProf L P) (poly S.arena S.cold L P d.w - ε) := by
  let s := insert 0 L.finite_supp.toFinset
  have ns : s.Nonempty := Finset.insert_nonempty ..
  have hl : L.supp ⊆ s := by simp [s]
  have hp : 0 < ε/3 := by positivity
  have hd := eventually_all.mpr fun σ => small_overhead (G σ) (H.width_nonneg _ ns) hp
  obtain ⟨n,⟨m,e,lo⟩,hn⟩ := ((eventual hs.core.cold_good L hP d.w hp).and hd).exists
  choose D hD hsmall using hn
  have hb := lift_budget hs ns hl hP hG ha n m D hD
  have hu := int_coeff_pow hi n m
  have hJ := hs.strong (L.pow n) e.ne hu hb d.V d.ht
  simp only [← hs.exact_price (L.pow n) hu] at hJ
  have hne : 0 ≤ (n:ℝ)*ε := mul_nonneg (Nat.cast_nonneg _) he.le
  unfold PolynomialFormula
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr e.pos : (0:ℝ) < n)
  have hcoeff := finite_coeff (d := d) (P := P) (ε := ε) hs.core L e hne lo
  refine hcoeff.trans (hJ.trans ?_)
  · rw [Finset.mul_expect,Finset.mul_expect]
    refine Finset.expect_le_expect fun σ _ => ?_
    have hv : Slice.overhead s (D σ) ≤ (n:ℝ)*(ε/3) := by
      simpa only [Slice.overhead,Fintype.card_coe] using hsmall σ
    exact settle d.ht d.hq hne hv (weight_radius (d := d) σ m) lo (e.le hs.core.cold_good (d.w₂ σ))

theorem formula (hs : JointCore H S) (L : Layout Plane X)
    (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) (hG : ∀ σ, close ∘ G σ = P)
    (ha : Arch i d G M a) :
    PolynomialFormula S d (fun σ =>
      a σ + (price S d L G M σ - poly S.arena S.cold L P (d.w₁ σ))/d.t)
      (S.polyProf L P) (poly S.arena S.cold L P d.w) :=
  pf_eps (fun _ σ => a σ +
    (price S d L G M σ - poly S.arena S.cold L P (d.w₁ σ))/d.t)
    (fun _ => tendsto_const_nhds) (fun _ he => approximate hs L hP hi hG ha he)

theorem joint (hs : JointCore H S) (L : Layout Plane X)
    (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A) (hG : ∀ σ, close ∘ G σ = P)
    (ha : Arch i d G M a) :
    ∑ v ∈ d.V, v.place.weight * S.mean v d.t (fun s =>
        poly S.arena S.cold L P d.w - poly S.arena (S.lab s) L P d.w) ≤
      𝔼 σ, (d.t*a σ + (price S d L G M σ - poly S.arena S.cold L P d.w) +
        d.q*(poly S.arena S.cold L P (d.w₂ σ) - poly S.arena S.cold L P d.w)) := by
  refine (formula hs L hP hi hG ha).trans_eq ?_
  refine Finset.expect_congr rfl fun σ _ => ?_
  dsimp only [PriceSystem.polyProf]
  rw [mul_add d.t,mul_div_cancel₀ _ d.ht.ne']
  ring

end OAI.NumberTheory.Beal.Gauss.Deform
end
end FileGBSlice

section FileGBOrtho
/-!
# 实正交块对复二次式的作用

每步都保存 W = v + X·conj v。这样二次项的精确变化可用双线性配对算出。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Finset Matrix
open scoped Classical ComplexConjugate BigOperators Matrix

abbrev Mat (D : Type) := Matrix D D ℂ
abbrev Vec (D : Type) := D → ℂ

variable {D : Type} [Fintype D]

def pair (x y : Vec D) : ℝ := (x ⬝ᵥ y).re
def energy (x : Vec D) := pair (star x) x

theorem swap (x y : Vec D) : pair x y = pair y x := by
  rw [pair,pair,dotProduct_comm]

theorem bar (x y : Vec D) : pair (star x) y = pair (star y) x := by
  rw [pair,pair,star_dotProduct,Complex.star_def,Complex.conj_re]

theorem plus (x y z : Vec D) : pair x (y+z) = pair x y + pair x z := by
  rw [pair,pair,pair,dotProduct_add,Complex.add_re]

theorem minus (x y z : Vec D) : pair x (y-z) = pair x y - pair x z := by
  rw [pair,pair,pair,dotProduct_sub,Complex.sub_re]

theorem plus_left (x y z : Vec D) : pair (x+y) z = pair x z + pair y z := by
  rw [swap,plus,swap z x,swap z y]

theorem minus_left (x y z : Vec D) : pair (x-y) z = pair x z - pair y z := by
  rw [swap,minus,swap z x,swap z y]

theorem through (A : Mat D) (x y : Vec D) : pair x (A *ᵥ y) = pair (Aᵀ *ᵥ x) y := by
  rw [pair,pair,dotProduct_mulVec,mulVec_transpose]

theorem across (A : Mat D) (x y : Vec D) : pair (A *ᵥ x) y = pair x (Aᵀ *ᵥ y) := by
  rw [swap,through,swap]

theorem exchange {A : Mat D} (h : Aᵀ = A) (x y : Vec D) :
    pair x (A *ᵥ y) = pair y (A *ᵥ x) := by
  rw [through,h,swap]

theorem energy_eq (x : Vec D) : energy x = ∑ i, ‖x i‖^2 := by
  rw [energy,pair,dotProduct,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  change (star (x i) * x i).re = _
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem energy_nonneg (x : Vec D) : 0 ≤ energy x := by
  rw [energy_eq]
  exact sum_nonneg fun i _ => sq_nonneg _

theorem energy_zero : energy (0 : Vec D) = 0 := by simp [energy_eq]

theorem energy_pos {x : Vec D} (h : x ≠ 0) : 0 < energy x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [energy_eq]
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)⟩

theorem energy_bar (x : Vec D) : energy (star x) = energy x := by
  rw [energy,star_star,swap,energy]

theorem energy_neg (x : Vec D) : energy (-x) = energy x := by
  simp only [energy_eq,Pi.neg_apply,norm_neg]

theorem energy_plus (x y : Vec D) :
    energy (x+y) = energy x + energy y + 2 * pair (star x) y := by
  rw [energy,star_add,plus_left,plus,plus,bar y x,energy,energy]
  ring

theorem energy_minus (x y : Vec D) :
    energy (x-y) = energy x + energy y - 2 * pair (star x) y := by
  rw [energy,star_sub,minus_left,minus,minus,bar y x,energy,energy]
  ring

structure Interior (A : Mat D) : Prop where
  symm : Aᵀ = A
  strict : ∀ x, x ≠ 0 → energy (A *ᵥ x) < energy x

variable {X : Mat D}

theorem Interior.weak (h : Interior X) (x : Vec D) : energy (X *ᵥ x) ≤ energy x := by
  rcases eq_or_ne x 0 with e|e
  · rw [e,mulVec_zero]
  exact (h.strict x e).le

theorem Interior.bound (h : Interior X) (x : Vec D) :
    0 ≤ energy x + pair x (X *ᵥ x) := by
  have hu := energy_nonneg (star x + X *ᵥ x)
  rw [energy_plus,star_star,energy_bar] at hu
  linarith only [hu,h.weak x]

theorem Interior.positive (h : Interior X) (x : Vec D) (hx : x ≠ 0) :
    0 < energy x + pair x (X *ᵥ x) := by
  have hu := energy_nonneg (star x + X *ᵥ x)
  rw [energy_plus,star_star,energy_bar] at hu
  linarith only [hu,h.strict x hx]

theorem origin : Interior (0 : Mat D) := by
  refine ⟨transpose_zero,fun x hx => ?_⟩
  rw [zero_mulVec,energy_zero]
  exact energy_pos hx

structure State (D : Type) [Fintype D] where
  W : Vec D
  X : Mat D
  v : Vec D
  good : Interior X
  center : W = v + X *ᵥ star v

namespace State
variable (a : State D)

def Q := pair (star a.v) a.W

def seed (w : Vec D) : State D := ⟨w,0,w,origin,by rw [zero_mulVec,add_zero]⟩

theorem seed_Q (w : Vec D) : (seed w).Q = energy w := rfl

theorem complete (x : Vec D) :
    a.Q - (2 * pair x a.W - pair x (a.X *ᵥ x) - energy x) =
      energy (x - star a.v) + pair (x - star a.v) (a.X *ᵥ (x - star a.v)) := by
  rw [Q,a.center,plus,plus,energy_minus,energy_bar,bar x (star a.v),star_star,swap x a.v,
    mulVec_sub,minus_left,minus,minus,exchange a.good.symm x (star a.v)]
  unfold energy
  ring

theorem upper (x : Vec D) : 2 * pair x a.W - pair x (a.X *ᵥ x) ≤ a.Q + energy x := by
  rw [← sub_le_iff_le_add,← sub_nonneg,a.complete]
  exact a.good.bound _

theorem nonneg : 0 ≤ a.Q := by
  rw [Q,a.center,plus]
  simpa only [energy_bar,energy,star_star,swap a.v (star a.v)] using
    a.good.bound (star a.v)

def translate (h : Vec D) : State D where
  W := a.W + (h + a.X *ᵥ star h)
  X := a.X
  v := a.v + h
  good := a.good
  center := by
    rw [a.center,star_add,mulVec_add]
    abel

theorem difference (h : Vec D) :
    (a.translate h).Q = a.Q + 2 * pair (star h) a.W + energy h +
      pair (star h) (a.X *ᵥ star h) := by
  change pair (star (a.v+h)) (a.W + (h + a.X *ᵥ star h)) = _
  rw [star_add,plus_left,Q,a.center]
  simp only [plus,bar a.v h,exchange a.good.symm (star a.v) (star h),energy]
  ring

end State
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Finset Matrix
open scoped Classical ComplexConjugate BigOperators Matrix

variable {D : Type} [Fintype D] [DecidableEq D]

def RealMatrix (A : Mat D) := ∀ i j, star (A i j) = A i j

theorem RealMatrix.commute {A : Mat D} (h : RealMatrix A) (x : Vec D) :
    star (A *ᵥ x) = A *ᵥ star x := by
  funext i
  change star (∑ j, A i j * x j) = ∑ j, A i j * star (x j)
  rw [star_sum]
  exact sum_congr rfl fun j _ => by rw [star_mul,h,mul_comm]

theorem RealMatrix.trans {A : Mat D} (h : RealMatrix A) : RealMatrix Aᵀ :=
  fun i j => h j i

structure Gate (D : Type) [Fintype D] [DecidableEq D] where
  C : Mat D
  T : Mat D
  S : Mat D
  cs : Cᵀ = C
  ss : Sᵀ = S
  cr : RealMatrix C
  tr : RealMatrix T
  sr : RealMatrix S
  inv : IsUnit T
  first : C * C + Tᵀ * T = 1
  cross : C * Tᵀ = Tᵀ * S

namespace Gate
variable (G : Gate D)

def left (a u : Vec D) := G.C *ᵥ a + G.Tᵀ *ᵥ u
def right (a u : Vec D) := G.T *ᵥ a - G.S *ᵥ u

theorem inj : Function.Injective (G.Tᵀ *ᵥ ·) :=
  mulVec_injective_iff_isUnit.mpr ((isUnit_transpose G.T).mpr G.inv)

theorem surj : Function.Surjective (G.Tᵀ *ᵥ ·) :=
  mulVec_surjective_iff_isUnit.mpr ((isUnit_transpose G.T).mpr G.inv)

theorem first_id (a u : Vec D) :
    G.left (G.left a u) (G.right a u) = a := by
  simp only [left,right,mulVec_add,mulVec_sub,mulVec_mulVec,G.cross]
  have he := congrArg (fun A : Mat D => A *ᵥ a) G.first
  rw [add_mulVec,one_mulVec] at he
  exact Eq.trans (by abel) he

theorem second_id (a u : Vec D) :
    G.right (G.left a u) (G.right a u) = u := by
  apply G.inj
  apply add_left_cancel (a := G.C *ᵥ a)
  change G.left a (G.right (G.left a u) (G.right a u)) = G.left a u
  have he := G.first_id (G.left a u) (G.right a u)
  rwa [G.first_id a u] at he

theorem preserves (a u : Vec D) :
    energy (G.left a u) + energy (G.right a u) = energy a + energy u := by
  let b := G.left a u
  let d := G.right a u
  have he : pair (star (G.left a u)) b + pair (star (G.right a u)) d =
      pair (star a) (G.left b d) + pair (star u) (G.right b d) := by
    unfold left right
    rw [star_add,star_sub,G.cr.commute,G.tr.trans.commute,G.tr.commute,G.sr.commute,
      plus_left,minus_left,across,across,across,across,G.cs,G.ss,transpose_transpose,
      plus,minus]
    ring
  have hb : G.left b d = a := G.first_id a u
  have hd : G.right b d = u := G.second_id a u
  rw [hb,hd] at he
  exact he

theorem strict : Interior G.C := by
  refine ⟨G.cs,fun x hx => ?_⟩
  have ht : G.T *ᵥ x ≠ 0 := by
    intro h
    exact hx ((mulVec_injective_iff_isUnit.mpr G.inv) (h.trans (mulVec_zero G.T).symm))
  have h := G.preserves x 0
  rw [left,right,mulVec_zero,mulVec_zero,add_zero,sub_zero,energy_zero,add_zero] at h
  exact (lt_add_of_pos_right _ (energy_pos ht)).trans_eq h

theorem bar_left (a u : Vec D) : star (G.left a u) = G.left (star a) (star u) := by
  rw [left,left,star_add,G.cr.commute,G.tr.trans.commute]

theorem conj_output {a u : Vec D} (h : G.left a u = star a) :
    G.right a u = star u := by
  have e := G.first_id a u
  rw [h] at e
  have e' := congrArg star h
  rw [G.bar_left,star_star] at e'
  exact G.inj (add_left_cancel (show G.C *ᵥ star a + G.Tᵀ *ᵥ G.right a u =
    G.C *ᵥ star a + G.Tᵀ *ᵥ star u from e.trans e'.symm))

end Gate
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Finset Matrix
open scoped Classical ComplexConjugate BigOperators Matrix

variable {D : Type} [Fintype D] [DecidableEq D]

theorem unit_of_kernel (A : Mat D) (h : ∀ x, A *ᵥ x = 0 → x = 0) : IsUnit A := by
  refine mulVec_injective_iff_isUnit.mp fun x y he => ?_
  exact sub_eq_zero.mp (h (x-y) (by rw [mulVec_sub,he,sub_self]))

namespace Gate
variable (G : Gate D) (X : Mat D)

def link := 1 + X * G.C
def solve (W : Vec D) := (G.link X)⁻¹ *ᵥ W
def pass (W : Vec D) := G.T *ᵥ G.solve X W
def middle := (G.link X)⁻¹ * X
def turn := G.S + G.T * G.middle X * G.Tᵀ

theorem link_action (x : Vec D) :
    G.link X *ᵥ x = x + X *ᵥ G.C *ᵥ x := by
  rw [link,add_mulVec,one_mulVec,mulVec_mulVec]

theorem equation (a u : Vec D) :
    a + X *ᵥ G.left a u = G.link X *ᵥ a + X *ᵥ G.Tᵀ *ᵥ u := by
  rw [left,mulVec_add,link_action,add_assoc]

theorem action (u : Vec D) :
    G.turn X *ᵥ u = G.S *ᵥ u + G.T *ᵥ G.solve X (X *ᵥ G.Tᵀ *ᵥ u) := by
  simp only [turn,middle,solve,add_mulVec,← mulVec_mulVec]

variable {X}

theorem link_unit (h : ∀ x, energy (X *ᵥ x) ≤ energy x) : IsUnit (G.link X) := by
  apply unit_of_kernel
  intro x hx
  by_contra he
  rw [G.link_action] at hx
  have hq := (h (G.C *ᵥ x)).trans_lt (G.strict.strict x he)
  have hv : X *ᵥ G.C *ᵥ x = -x := eq_neg_of_add_eq_zero_left ((add_comm _ x).trans hx)
  rw [hv,energy_neg] at hq
  exact lt_irrefl _ hq

theorem link_det (h : Interior X) : IsUnit (G.link X).det :=
  (isUnit_iff_isUnit_det _).mp (G.link_unit h.weak)

theorem solves (h : Interior X) (W : Vec D) : G.link X *ᵥ G.solve X W = W := by
  rw [solve,mulVec_mulVec,mul_nonsing_inv _ (G.link_det h),one_mulVec]

theorem solved (h : Interior X) (a : Vec D) : G.solve X (G.link X *ᵥ a) = a := by
  rw [solve,mulVec_mulVec,nonsing_inv_mul _ (G.link_det h),one_mulVec]

theorem same (h : Interior X) : G.link X * X = X * (G.link X)ᵀ := by
  rw [link,transpose_add,transpose_one,transpose_mul,G.cs,h.symm,add_mul,mul_add,
    one_mul,mul_one,Matrix.mul_assoc]

theorem transpose_middle (h : Interior X) : (G.middle X)ᵀ = G.middle X := by
  rw [middle,transpose_mul,h.symm,transpose_nonsing_inv]
  have hu := G.link_det h
  have hv := Matrix.isUnit_det_transpose _ hu
  calc
    _ = (G.link X)⁻¹ * (G.link X * (X * (G.link X)ᵀ⁻¹)) :=
      (Matrix.nonsing_inv_mul_cancel_left _ _ hu).symm
    _ = _ := by
      rw [← Matrix.mul_assoc (G.link X) X,G.same h,Matrix.mul_assoc X,
        mul_nonsing_inv _ hv,mul_one]

theorem transpose_turn (h : Interior X) : (G.turn X)ᵀ = G.turn X := by
  rw [turn,transpose_add,G.ss,transpose_mul,transpose_mul,transpose_transpose,
    G.transpose_middle h,Matrix.mul_assoc]

theorem response (h : Interior X) (W a u : Vec D) (he : a + X *ᵥ G.left a u = W) :
    G.right a u = G.pass X W - G.turn X *ᵥ u := by
  rw [G.equation] at he
  have hs : G.solve X W = a + G.solve X (X *ᵥ G.Tᵀ *ᵥ u) := by
    rw [← he,solve,mulVec_add]
    exact congrArg (· + G.solve X (X *ᵥ G.Tᵀ *ᵥ u)) (G.solved h a)
  rw [pass,hs,mulVec_add,action,right]
  abel

theorem strict_turn (h : Interior X) : Interior (G.turn X) := by
  refine ⟨G.transpose_turn h,fun u hu => ?_⟩
  let a := G.solve X (-(X *ᵥ G.Tᵀ *ᵥ u))
  have he : a + X *ᵥ G.left a u = 0 := by
    rw [G.equation]
    dsimp only [a]
    rw [G.solves h,neg_add_cancel]
  have hn : G.left a u ≠ 0 := by
    intro hz
    rw [hz,mulVec_zero,add_zero] at he
    rw [left,he,mulVec_zero,zero_add] at hz
    exact hu (G.inj (hz.trans (mulVec_zero _).symm))
  have had : energy a < energy (G.left a u) :=
    (congrArg energy (eq_neg_of_add_eq_zero_left he)).trans_lt
      ((energy_neg _).trans_lt (h.strict _ hn))
  have hp := G.preserves a u
  have hr := G.response h 0 a u he
  rw [pass,solve,mulVec_zero,mulVec_zero,zero_sub] at hr
  rw [hr,energy_neg] at hp
  linarith only [had,hp]

theorem correction (h : Interior X) (W a u : Vec D) (he : a + X *ᵥ G.left a u = W) :
    pair (G.left a u) W = pair u (G.pass X W) + pair W (G.C *ᵥ G.solve X W) := by
  let z := G.solve X W
  have hz : z + X *ᵥ G.C *ᵥ z = W := (G.link_action X z).symm.trans (G.solves h W)
  have ht : pair (G.left a u) z = pair a (G.C *ᵥ z) + pair u (G.T *ᵥ z) := by
    rw [left,plus_left,across,G.cs,across,transpose_transpose]
  calc
    _ = pair (G.left a u) (z + X *ᵥ G.C *ᵥ z) := by rw [hz]
    _ = pair u (G.T *ᵥ z) + pair (a + X *ᵥ G.left a u) (G.C *ᵥ z) := by
      rw [plus,ht,exchange h.symm,plus_left,swap (X *ᵥ G.left a u)]
      ring
    _ = _ := by rw [he];rfl

theorem step (s : State D) :
    ∃ t : State D, t.W = G.pass s.X s.W ∧ t.X = G.turn s.X ∧
      t.Q = s.Q - pair s.W (G.C *ᵥ G.solve s.X s.W) := by
  obtain ⟨u,hu⟩ := G.surj (star s.v - G.C *ᵥ s.v)
  change G.Tᵀ *ᵥ u = star s.v - G.C *ᵥ s.v at hu
  have hb : G.left s.v u = star s.v := by rw [left,hu,add_comm,sub_add_cancel]
  have ha : s.v + s.X *ᵥ G.left s.v u = s.W := by rw [hb,← s.center]
  have he := G.response s.good s.W s.v u ha
  rw [G.conj_output hb] at he
  have hc : G.pass s.X s.W = star u + G.turn s.X *ᵥ star (star u) := by
    rw [star_star,he,sub_add_cancel]
  refine ⟨⟨_,_,_,G.strict_turn s.good,hc⟩,rfl,rfl,?_⟩
  change pair (star (star u)) (G.pass s.X s.W) = pair (star s.v) s.W - _
  rw [star_star,← hb,G.correction s.good s.W s.v u ha,add_sub_cancel_right]

end Gate
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Finset Matrix
open scoped Classical ComplexConjugate BigOperators Matrix

variable {D : Type} [Fintype D] [DecidableEq D]

def rotate (d : Vec D) (X : Mat D) := diagonal d * X * diagonal d

theorem spin (d x : Vec D) (i : D) : (diagonal d *ᵥ x) i = d i * x i :=
  mulVec_diagonal d x i

variable {d : Vec D} (hd : ∀ i, ‖d i‖ = 1)
include hd

theorem phase_unit (i : D) : star (d i) * d i = 1 := by
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hd]
  simp

theorem spin_bar (v : Vec D) :
    diagonal d *ᵥ star (diagonal d *ᵥ v) = star v := by
  funext i
  rw [spin,Pi.star_apply,Pi.star_apply,spin,star_mul,mul_comm _ (star (d i)),← mul_assoc,
    mul_comm (d i),phase_unit hd,one_mul]

theorem spin_energy (x : Vec D) : energy (diagonal d *ᵥ x) = energy x := by
  rw [energy_eq,energy_eq]
  exact sum_congr rfl fun i _ => by rw [spin,norm_mul,hd,one_mul]

theorem spin_good {X : Mat D} (h : Interior X) : Interior (rotate d X) := by
  refine ⟨?_,fun x hx => ?_⟩
  · rw [rotate,transpose_mul,transpose_mul,diagonal_transpose,h.symm,Matrix.mul_assoc]
  have ht : diagonal d *ᵥ x ≠ 0 := by
    intro he
    have hp := energy_pos hx
    rw [← spin_energy hd x,he,energy_zero] at hp
    exact lt_irrefl _ hp
  rw [rotate,← mulVec_mulVec,← mulVec_mulVec,spin_energy hd]
  exact (h.strict _ ht).trans_eq (spin_energy hd x)

def State.rotateBy (a : State D) (hd : ∀ i, ‖d i‖ = 1) : State D where
  W := diagonal d *ᵥ a.W
  X := rotate d a.X
  v := diagonal d *ᵥ a.v
  good := spin_good hd a.good
  center := by
    rw [a.center,mulVec_add,rotate,← mulVec_mulVec,← mulVec_mulVec,spin_bar hd]

theorem State.same_energy (a : State D) : (a.rotateBy hd).Q = a.Q := by
  change pair (star (diagonal d *ᵥ a.v)) (diagonal d *ᵥ a.W) = _
  rw [through,diagonal_transpose,spin_bar hd]
  rfl

end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic.Gate
open Finset Matrix
open scoped Classical ComplexConjugate BigOperators Matrix

variable {D : Type} [Fintype D] [DecidableEq D] (G : Gate D)

def shifted (W : Vec D) (X : Mat D) (h : Vec D) := W + (h + X *ᵥ star h)

def charge (W : Vec D) (X : Mat D) (h : Vec D) :=
  2 * (star h ⬝ᵥ W) + (star h ⬝ᵥ h) + (star h ⬝ᵥ X *ᵥ star h) -
    (shifted W X h ⬝ᵥ G.C *ᵥ G.solve X (shifted W X h))

theorem charge_zero (h : Vec D) :
    G.charge 0 0 h = (star h ⬝ᵥ h) - (h ⬝ᵥ G.C *ᵥ h) := by
  simp [charge,shifted,solve,link]

theorem progress (s : State D) (h : Vec D) :
    ∃ t : State D, t.W = G.pass s.X (shifted s.W s.X h) ∧ t.X = G.turn s.X ∧
      t.Q = s.Q + (G.charge s.W s.X h).re := by
  obtain ⟨t,hw,hx,hq⟩ := G.step (s.translate h)
  refine ⟨t,hw,hx,?_⟩
  have he : (s.translate h).W = shifted s.W s.X h := rfl
  rw [hq,s.difference,he]
  change _ - pair _ (G.C *ᵥ G.solve s.X _) = _
  simp only [charge,Complex.sub_re,Complex.add_re,Complex.mul_re,pair,energy]
  norm_num
  <;> ring

end OAI.NumberTheory.Beal.Gauss.Quadratic.Gate
end

/-!
# 一致闭子环内的矩阵求逆

沿连续的可逆矩阵族延拓，行列式的倒数属于给定闭子环这一性质既开又闭。
只用标量几何和的局部收敛，不要求矩阵行和小于一。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Approximation
open Finset Filter Topology
open scoped Ring Classical BigOperators

variable {R : Type} [NormedCommRing R] [CompleteSpace R]
  (A : Subring R) (hc : IsClosed (A : Set R))

include hc

theorem near_inverse {x y : R} (hx : x ∈ A) (hy : y ∈ A)
    (hu : IsUnit x) (h : ‖1 - x*y‖ < 1) : x⁻¹ʳ ∈ A := by
  let z := 1 - x*y
  have hz : z ∈ A := A.sub_mem A.one_mem (A.mul_mem hx hy)
  have he : (1-z)*x⁻¹ʳ = y := by
    rw [show 1-z = x*y from sub_sub_cancel ..,mul_comm x,
      mul_assoc,Ring.mul_inverse_cancel x hu,mul_one]
  have hl := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).const_sub 1
  rw [sub_zero] at hl
  have ht := hl.mul_const x⁻¹ʳ
  rw [one_mul] at ht
  refine hc.mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
  change (1-z^n)*x⁻¹ʳ ∈ A
  rw [← geom_sum_mul_neg,mul_assoc,he]
  exact A.mul_mem (A.sum_mem fun i _ => A.pow_mem hz i) hy

theorem continue_inverse {I : Type} [TopologicalSpace I] [PreconnectedSpace I]
    (f : I → R) (hf : Continuous f) (hm : ∀ t, f t ∈ A) (hu : ∀ t, IsUnit (f t))
    (i : I) (hi : (f i)⁻¹ʳ ∈ A) (j : I) : (f j)⁻¹ʳ ∈ A := by
  let S := {t : I | (f t)⁻¹ʳ ∈ A}
  have hg : Continuous (fun t => (f t)⁻¹ʳ) := by
    apply continuous_iff_continuousAt.2
    intro t
    have ht : ContinuousAt Ring.inverse (f t) := by
      obtain ⟨u,he⟩ := hu t
      rw [← he]
      exact NormedRing.inverse_continuousAt u
    exact ht.comp hf.continuousAt
  have hS : IsClopen S := by
    refine ⟨hc.preimage hg,isOpen_iff_mem_nhds.mpr fun t ht => ?_⟩
    have hn : Continuous (fun s => ‖1 - f s * (f t)⁻¹ʳ‖) := by fun_prop
    have ha : ‖1 - f t * (f t)⁻¹ʳ‖ < 1 := by
      rw [Ring.mul_inverse_cancel _ (hu t),sub_self,norm_zero]
      exact zero_lt_one
    exact ((hn.tendsto t).eventually (gt_mem_nhds ha)).mono fun s hs =>
      near_inverse A hc (hm s) ht (hu s) hs
  have hu' : S = Set.univ := hS.eq_univ ⟨i,hi⟩
  change j ∈ S
  rw [hu']
  exact Set.mem_univ _

end OAI.NumberTheory.Beal.Gauss.Approximation
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Approximation
open Finset Filter Topology Matrix
open scoped Ring Classical BigOperators Matrix

structure Algebra (Ω : Type) [TopologicalSpace Ω] where
  base : Subring C(Ω,ℂ)
  closed : IsClosed (base : Set C(Ω,ℂ))
  scalar : ∀ c : ℂ, ContinuousMap.const Ω c ∈ base

namespace Algebra
variable {Ω D : Type} [TopologicalSpace Ω] (A : Algebra Ω)

def ring : Subring (Ω → ℂ) := A.base.map ContinuousMap.coeFnRingHom

theorem constant (c : ℂ) : (fun _ => c) ∈ A.ring :=
  ⟨ContinuousMap.const Ω c,A.scalar c,rfl⟩

variable {A} {f : Ω → ℂ}

theorem continuous_of_mem (h : f ∈ A.ring) : Continuous f := by
  obtain ⟨g,_,rfl⟩ := h
  exact g.continuous

theorem base_mem (g : C(Ω,ℂ)) (h : (fun x => g x) ∈ A.ring) : g ∈ A.base := by
  obtain ⟨t,ht,he⟩ := h
  have : t = g := ContinuousMap.ext fun x => congrFun he x
  exact this ▸ ht

section
variable [CompactSpace Ω] {I : Type} [TopologicalSpace I] [PreconnectedSpace I]

set_option maxHeartbeats 800000 in
theorem path {p : I → Ω → ℂ} (hc : Continuous (Function.uncurry p))
    (hp : ∀ i, p i ∈ A.ring) (hu : ∀ i x, p i x ≠ 0)
    (i : I) (hi : ∀ x, p i x = 1) (j : I) :
    (fun x => (p j x)⁻¹) ∈ A.ring := by
  let g : I → C(Ω,ℂ) := fun t => ⟨p t,continuous_of_mem (hp t)⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ hc
  have hm (t) : g t ∈ A.base := base_mem _ (hp t)
  have hv (t) : IsUnit (g t) := (g t).isUnit_iff_forall_ne_zero.mpr (hu t)
  have he : g i = 1 := ContinuousMap.ext hi
  have h0 : (g i)⁻¹ʳ ∈ A.base := by rw [he,Ring.inverse_one];exact A.base.one_mem
  refine ⟨(g j)⁻¹ʳ,continue_inverse A.base A.closed g hg hm hv i h0 j,?_⟩
  funext x
  have hq := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hv j)) x
  change p j x * ((g j)⁻¹ʳ) x = 1 at hq
  exact (inv_eq_of_mul_eq_one_right hq).symm

end
end Algebra
end OAI.NumberTheory.Beal.Gauss.Approximation
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Approximation.Algebra
open Finset Filter Topology Matrix
open scoped Ring Classical BigOperators Matrix

variable {Ω D : Type} [TopologicalSpace Ω] (A : Algebra Ω)

def vector (x : Ω → D → ℂ) := ∀ i, (fun z => x z i) ∈ A.ring
def regular (X : Ω → Matrix D D ℂ) := ∀ i j, (fun z => X z i j) ∈ A.ring

theorem fixed (x : D → ℂ) : A.vector (fun _ => x) := fun _ => A.constant _
theorem fixed_matrix (X : Matrix D D ℂ) : A.regular (fun _ => X) := fun _ _ => A.constant _

variable {A} {X Y : Ω → Matrix D D ℂ} {x y : Ω → D → ℂ}

theorem regular.continuous (h : A.regular X) : Continuous X :=
  continuous_matrix fun i j => continuous_of_mem (h i j)

theorem vector.continuous (h : A.vector x) : Continuous x :=
  continuous_pi fun i => continuous_of_mem (h i)

theorem vector.add (h : A.vector x) (k : A.vector y) :
    A.vector (fun z => x z + y z) := fun i => A.ring.add_mem (h i) (k i)

theorem vector.sub (h : A.vector x) (k : A.vector y) :
    A.vector (fun z => x z - y z) := fun i => A.ring.sub_mem (h i) (k i)

theorem vector.smul {t : Ω → ℂ} (h : A.vector x) (ht : t ∈ A.ring) :
    A.vector (fun z => t z • x z) := fun i => A.ring.mul_mem ht (h i)

theorem regular.add (h : A.regular X) (k : A.regular Y) :
    A.regular (fun z => X z + Y z) := fun i j => A.ring.add_mem (h i j) (k i j)

theorem regular.sub (h : A.regular X) (k : A.regular Y) :
    A.regular (fun z => X z - Y z) := fun i j => A.ring.sub_mem (h i j) (k i j)

theorem regular.smul {t : Ω → ℂ} (h : A.regular X) (ht : t ∈ A.ring) :
    A.regular (fun z => t z • X z) := fun i j => A.ring.mul_mem ht (h i j)

theorem regular.transpose (h : A.regular X) : A.regular (fun z => (X z)ᵀ) :=
  fun i j => h j i

theorem vector.diag [DecidableEq D] (h : A.vector x) : A.regular (fun z => diagonal (x z)) := by
  intro i j
  by_cases he : i = j
  · subst j
    simpa only [diagonal_apply_eq] using h i
  simp only [diagonal_apply_ne _ he]
  exact A.constant 0

variable [Fintype D]

theorem vector.dot (h : A.vector x) (k : A.vector y) :
    (fun z => x z ⬝ᵥ y z) ∈ A.ring := by
  have he : (fun z => x z ⬝ᵥ y z) = ∑ i, (fun z => x z i) * (fun z => y z i) := by
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact A.ring.sum_mem fun i _ => A.ring.mul_mem (h i) (k i)

theorem regular.act (h : A.regular X) (k : A.vector y) :
    A.vector (fun z => X z *ᵥ y z) :=
  fun i => vector.dot (x := fun z => X z i) (h i) k

theorem regular.mul (h : A.regular X) (k : A.regular Y) :
    A.regular (fun z => X z * Y z) :=
  fun i j => vector.dot (x := fun z => X z i) (y := fun z a => Y z a j) (h i) (fun a => k a j)

variable [DecidableEq D]

def evaluate (A : Algebra Ω) (z : Ω) : A.ring →+* ℂ :=
  (Pi.evalRingHom (fun _ : Ω => ℂ) z).comp A.ring.subtype

def lift {A : Algebra Ω} (h : A.regular X) : Matrix D D A.ring :=
  Matrix.of fun i j => ⟨_,h i j⟩

theorem lift_eq (h : A.regular X) (z : Ω) :
    (A.evaluate z).mapMatrix (lift h) = X z := rfl

theorem regular.det (h : A.regular X) : (fun z => (X z).det) ∈ A.ring := by
  have he : (fun z => (X z).det) = (lift h).det.val := by
    funext z
    exact ((A.evaluate z).map_det (lift h)).symm
  rw [he]
  exact (lift h).det.property

theorem regular.adjugate (h : A.regular X) : A.regular (fun z => (X z).adjugate) := by
  intro i j
  have he : (fun z => (X z).adjugate i j) = ((lift h).adjugate i j).val := by
    funext z
    have ht := (A.evaluate z).map_adjugate (lift h)
    exact congrArg (fun B : Matrix D D ℂ => B i j) ht.symm
  rw [he]
  exact ((lift h).adjugate i j).property

theorem regular.inv (h : A.regular X) (hd : (fun z => (X z).det⁻¹) ∈ A.ring) :
    A.regular (fun z => (X z)⁻¹) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  exact h.adjugate.smul hd

variable [CompactSpace Ω]

theorem inverse_path {I : Type} [TopologicalSpace I] [PreconnectedSpace I]
    {p : I → Ω → Matrix D D ℂ} (hp : ∀ t, A.regular (p t))
    (hc : Continuous (Function.uncurry p)) (hu : ∀ t z, IsUnit (p t z))
    (i : I) (hi : ∀ z, p i z = 1) (j : I) :
    A.regular (fun z => (p j z)⁻¹) := by
  apply (hp j).inv
  refine path (p := fun t z => (p t z).det) hc.matrix_det (fun t => (hp t).det)
    (fun t z => isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (hu t z))) i ?_ j
  intro z
  rw [hi,det_one]

theorem linear_path (h : A.regular X)
    (hu : ∀ t : Set.Icc (0:ℝ) 1, ∀ z, IsUnit (1 + ((t:ℝ):ℂ) • X z)) :
    A.regular (fun z => (1 + X z)⁻¹) := by
  let p := fun (t : Set.Icc (0:ℝ) 1) (z : Ω) => 1 + ((t:ℝ):ℂ) • X z
  have hp : ∀ t, A.regular (p t) :=
    fun t => (A.fixed_matrix 1).add (h.smul (A.constant ((t:ℝ):ℂ)))
  have hc : Continuous (Function.uncurry p) := by
    let hx := h.continuous
    unfold Function.uncurry p
    fun_prop
  let i : Set.Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  let j : Set.Icc (0:ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  have hi : ∀ z, p i z = 1 := by simp [p,i]
  simpa only [p,j,Complex.ofReal_one,one_smul] using inverse_path hp hc hu i hi j

end OAI.NumberTheory.Beal.Gauss.Approximation.Algebra
end

/-!
# 分组与反馈系数

相同频率的列可属不同测试。这些列之间保持矩阵零元。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset
open scoped Classical BigOperators Matrix

variable {D I : Type} [Fintype D] [DecidableEq D] (g : D → I)

def Grouped (X : Mat D) := ∀ i j, g i ≠ g j → X i j = 0

theorem grouped_zero : Grouped g 0 := by intro i j _;rfl

theorem grouped_one : Grouped g 1 :=
  fun _ _ h => Matrix.one_apply_ne (fun he => h (congrArg g he))

theorem grouped_diagonal (x : Vec D) : Grouped g (diagonal x) :=
  fun _ _ h => Matrix.diagonal_apply_ne x (fun he => h (congrArg g he))

namespace Grouped
variable {g} {X Y : Mat D} (h : Grouped g X)

theorem tag {i j : D} (hn : X i j ≠ 0) (h : Grouped g X) : g i = g j :=
  Classical.byContradiction fun he => hn (h i j he)

include h

theorem add (k : Grouped g Y) : Grouped g (X+Y) := by
  intro i j hij
  rw [Matrix.add_apply,h i j hij,k i j hij,add_zero]

theorem mul (k : Grouped g Y) : Grouped g (X*Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun a _ => ?_
  by_cases he : g i = g a
  · rw [k a j (fun e => hij (he.trans e)),mul_zero]
  rw [h i a he,zero_mul]

theorem trans : Grouped g Xᵀ := fun i j hij => h j i hij.symm

theorem rotate (x : Vec D) : Grouped g (Quadratic.rotate x X) :=
  ((grouped_diagonal g x).mul h).mul (grouped_diagonal g x)

theorem commutes (v : I → ℂ) : X * diagonal (v ∘ g) = diagonal (v ∘ g) * X := by
  apply Matrix.ext
  intro i j
  rw [mul_diagonal,diagonal_mul,Function.comp_apply,Function.comp_apply]
  by_cases he : g i = g j
  · rw [he,mul_comm]
  rw [h i j he,zero_mul,mul_zero]

theorem inv : Grouped g X⁻¹ := by
  by_cases hu : IsUnit X.det
  case neg => rw [nonsing_inv_apply_not_isUnit _ hu];exact grouped_zero g
  intro i j he
  let v : I → ℂ := fun t => if t = g i then 1 else 0
  let V := diagonal (v ∘ g)
  have ht : X⁻¹ * V = V * X⁻¹ := by
    calc
      _ = X⁻¹ * (V * X * X⁻¹) := by rw [mul_nonsing_inv_cancel_right X V hu]
      _ = _ := by rw [← show X*V = V*X from h.commutes v,
        ← Matrix.mul_assoc,← Matrix.mul_assoc,nonsing_inv_mul _ hu,one_mul]
  have hh := congrArg (fun A : Mat D => A i j) ht
  change (X⁻¹ * diagonal (v ∘ g)) i j = (diagonal (v ∘ g) * X⁻¹) i j at hh
  simpa only [mul_diagonal,diagonal_mul,Function.comp_apply,v,if_neg he.symm,
    ite_true,mul_zero,one_mul] using hh.symm

end Grouped

namespace Gate
variable (G : Gate D)

def Respects (g : D → I) := Grouped g G.C ∧ Grouped g G.T ∧ Grouped g G.S

theorem Respects.link {G : Gate D} {g : D → I} (h : G.Respects g)
    {X : Mat D} (hx : Grouped g X) : Grouped g (G.link X) :=
  (grouped_one g).add (hx.mul h.1)

theorem Respects.turn {G : Gate D} {g : D → I} (h : G.Respects g)
    {X : Mat D} (hx : Grouped g X) : Grouped g (G.turn X) :=
  h.2.2.add ((h.2.1.mul ((h.link hx).inv.mul hx)).mul h.2.1.trans)

end Gate
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset
open scoped Classical BigOperators Matrix

variable {Ω D : Type} [TopologicalSpace Ω] [CompactSpace Ω] [Fintype D] [DecidableEq D]

theorem scale_energy (t : ℂ) (x : Vec D) :
    energy (t • x) = ‖t‖^2 * energy x := by
  simp only [energy_eq,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,mul_sum]

theorem small_scale {t : ℂ} (ht : ‖t‖ ≤ 1) (x : Vec D) :
    energy (t • x) ≤ energy x := by
  rw [scale_energy]
  exact mul_le_of_le_one_left (energy_nonneg x)
    (pow_le_one₀ (norm_nonneg _) ht)

theorem small_diag {d : Vec D} (hd : ∀ i, ‖d i‖ ≤ 1) (x : Vec D) :
    energy (diagonal d *ᵥ x) ≤ energy x := by
  rw [energy_eq,energy_eq]
  refine sum_le_sum fun i _ => ?_
  rw [spin,norm_mul,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hd i))

theorem Interior.rotate {X : Mat D} (h : Interior X)
    {d : Vec D} (hd : ∀ i, ‖d i‖ ≤ 1) : Interior (Quadratic.rotate d X) := by
  refine ⟨?_,fun x hx => ?_⟩
  · rw [Quadratic.rotate,transpose_mul,transpose_mul,diagonal_transpose,h.symm,Matrix.mul_assoc]
  rw [Quadratic.rotate,← mulVec_mulVec,← mulVec_mulVec]
  by_cases hu : diagonal d *ᵥ x = 0
  · rw [hu,mulVec_zero,mulVec_zero,energy_zero]
    exact energy_pos hx
  exact (small_diag hd _).trans_lt ((h.strict _ hu).trans_le (small_diag hd _))

namespace Gate
variable (G : Gate D) {A : Approximation.Algebra Ω} {X : Ω → Mat D}
  (h : A.regular X) (hi : ∀ z, Interior (X z))

include h hi

theorem closed_link : A.regular (fun z => (G.link (X z))⁻¹) := by
  apply Approximation.Algebra.linear_path (h.mul (A.fixed_matrix G.C))
  intro t z
  have ht : ‖((t:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg t.property.1]
    exact t.property.2
  rw [← smul_mul_assoc]
  apply G.link_unit (X := ((t:ℝ):ℂ) • X z)
  intro x
  rw [smul_mulVec]
  exact (small_scale ht _).trans ((hi z).weak x)

theorem closed_middle : A.regular (fun z => G.middle (X z)) :=
  (G.closed_link h hi).mul h

theorem closed_turn : A.regular (fun z => G.turn (X z)) :=
  (A.fixed_matrix G.S).add (((A.fixed_matrix G.T).mul (G.closed_middle h hi)).mul
    (A.fixed_matrix G.Tᵀ))

theorem closed_pass {W : Ω → Vec D} (hw : A.vector W) :
    A.vector (fun z => G.pass (X z) (W z)) :=
  (A.fixed_matrix G.T).act ((G.closed_link h hi).act hw)

theorem closed_charge {W : Ω → Vec D} (hw : A.vector W) (a : Vec D) :
    (fun z => G.charge (W z) (X z) a) ∈ A.ring := by
  have hs : A.vector (fun z => shifted (W z) (X z) a) :=
    hw.add ((A.fixed a).add (h.act (A.fixed (star a))))
  exact A.ring.sub_mem (A.ring.add_mem (A.ring.add_mem
    (A.ring.mul_mem (A.constant 2) ((A.fixed (star a)).dot hw))
    ((A.fixed (star a)).dot (A.fixed a)))
    ((A.fixed (star a)).dot (h.act (A.fixed (star a)))))
    (hs.dot ((A.fixed_matrix G.C).act ((G.closed_link h hi).act hs)))

end Gate
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

/-!
# 单层递推的带因子展开

U 为上三角变换，H 为其逆。每个线性项保留边上的那个变量，
每个高次传递项保留首尾两个边变量，局部项至少保留一个。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Quadratic
open Matrix Finset
open scoped Classical BigOperators Matrix

variable {D I Ω : Type} [Fintype D] [DecidableEq D]

namespace Gate
variable (G : Gate D)

theorem shifted_solve {X : Mat D} (h : Interior X) (W a : Vec D) :
    G.solve X (shifted W X a) =
      (W+a) + G.middle X *ᵥ (star a - G.C *ᵥ (W+a)) := by
  have he : shifted W X a =
      G.link X *ᵥ (W+a) + X *ᵥ (star a - G.C *ᵥ (W+a)) := by
    rw [shifted,link_action,mulVec_sub]
    abel
  rw [he,solve,mulVec_add,middle,← mulVec_mulVec]
  exact congrArg (· + _) (G.solved h (W+a))

def factor (X : Mat D) (d : Vec D) :=
  X * diagonal d * ((G.link (rotate d X))⁻¹)ᵀ

theorem factor_eq {X : Mat D} {d : Vec D} (h : Interior (rotate d X)) :
    G.middle (rotate d X) = diagonal d * G.factor X d := by
  have he : G.middle (rotate d X) = (G.middle (rotate d X))ᵀ :=
    (G.transpose_middle h).symm
  rw [he,middle,transpose_mul,h.symm,factor]
  simp only [rotate,Matrix.mul_assoc]

theorem factor_grouped {g : D → I} (hg : G.Respects g)
    {X : Mat D} (hX : Grouped g X) (d : Vec D) : Grouped g (G.factor X d) :=
  (hX.mul (grouped_diagonal g d)).mul (hg.link (hX.rotate d)).inv.trans

variable [TopologicalSpace Ω] [CompactSpace Ω] {A : Approximation.Algebra Ω}
  {X : Ω → Mat D} {d : Ω → Vec D}

theorem factor_closed (hx : A.regular X) (hd : A.vector d)
    (hi : ∀ z, Interior (rotate (d z) (X z))) :
    A.regular (fun z => G.factor (X z) (d z)) :=
  (hx.mul hd.diag).mul (G.closed_link ((hd.diag.mul hx).mul hd.diag) hi).transpose

end Gate

structure Node (D : Type) [Fintype D] [DecidableEq D] where
  gate : Gate D
  U : Mat D
  H : Mat D
  realH : RealMatrix H
  undo : U * H = 1

namespace Node
variable (B : Node D)

def L := B.gate.T * B.H

theorem compose : B.L * B.U = B.gate.T := by
  rw [L,Matrix.mul_assoc,mul_eq_one_comm.mp B.undo,mul_one]

theorem restore (x : Vec D) : B.U *ᵥ B.H *ᵥ x = x := by
  rw [mulVec_mulVec,B.undo,one_mulVec]

variable (X R : Mat D) (d : Vec D)

def cross := B.gate.factor X d * B.gate.C
def localPart := B.cross X d * B.H
def reflected := B.gate.factor X d * B.H
def run := B.U * diagonal d
def straight := B.run d * R
def higher := B.run d * B.cross X d * diagonal d * R

def step (x y : Vec D) :=
  x + ((B.run d * B.reflected X d) *ᵥ star x - (B.run d * B.localPart X d) *ᵥ x) +
    (B.straight R d - B.higher X R d) *ᵥ y

theorem apply_factor (x y : Vec D) :
    B.step X R d x y =
      B.U *ᵥ ((diagonal d *ᵥ R *ᵥ y + B.H *ᵥ x) +
        (diagonal d * B.gate.factor X d) *ᵥ
          (star (B.H *ᵥ x) - B.gate.C *ᵥ (diagonal d *ᵥ R *ᵥ y + B.H *ᵥ x))) := by
  simp only [step,straight,higher,run,localPart,reflected,cross,B.realH.commute,sub_mulVec,
    ← mulVec_mulVec,mulVec_sub,mulVec_add,B.restore]
  abel

theorem transfer (h : Interior (rotate d X)) (x y : Vec D) :
    B.L *ᵥ B.step X R d x y =
      B.gate.pass (rotate d X)
        (Gate.shifted (diagonal d *ᵥ R *ᵥ y) (rotate d X) (B.H *ᵥ x)) := by
  rw [B.apply_factor,mulVec_mulVec,B.compose,Gate.pass,B.gate.shifted_solve h,
    B.gate.factor_eq h]

theorem account (s : State D) (hs : s.X = X) (hd : ∀ i, ‖d i‖ = 1)
    (x y : Vec D) (hw : s.W = R *ᵥ y) :
    ∃ t : State D, t.W = B.L *ᵥ B.step X R d x y ∧ t.X = B.gate.turn (rotate d X) ∧
      t.Q = s.Q + (B.gate.charge (diagonal d *ᵥ R *ᵥ y) (rotate d X) (B.H *ᵥ x)).re := by
  have hr : (s.rotateBy hd).X = rotate d X := congrArg (rotate d) hs
  have hq : (s.rotateBy hd).W = diagonal d *ᵥ R *ᵥ y := congrArg (diagonal d *ᵥ ·) hw
  obtain ⟨t,ht,hx,hv⟩ := B.gate.progress (s.rotateBy hd) (B.H *ᵥ x)
  rw [hr,hq] at ht
  rw [hr] at hx
  rw [hr,hq,s.same_energy hd] at hv
  refine ⟨t,?_,hx,hv⟩
  exact ht.trans (B.transfer X R d (by rw [← hr];exact (s.rotateBy hd).good) x y).symm

def Respects (g : D → I) :=
  B.gate.Respects g ∧ Grouped g B.U ∧ Grouped g B.H

variable {B X R d}

namespace Respects
variable {g : D → I} (h : B.Respects g)
include h

theorem lower : Grouped g B.L := h.1.2.1.mul h.2.2

theorem run (d : Vec D) : Grouped g (B.run d) := h.2.1.mul (grouped_diagonal g d)

theorem cross (hx : Grouped g X) : Grouped g (B.cross X d) :=
  (B.gate.factor_grouped h.1 hx d).mul h.1.1

theorem straight (hr : Grouped g R) : Grouped g (B.straight R d) := (h.run d).mul hr

theorem higher (hx : Grouped g X) (hr : Grouped g R) : Grouped g (B.higher X R d) :=
  (((h.run d).mul (h.cross hx)).mul (grouped_diagonal g d)).mul hr

theorem localPart (hx : Grouped g X) : Grouped g (B.run d * B.localPart X d) :=
  (h.run d).mul ((h.cross hx).mul h.2.2)

theorem reflected (hx : Grouped g X) : Grouped g (B.run d * B.reflected X d) :=
  (h.run d).mul ((B.gate.factor_grouped h.1 hx d).mul h.2.2)

end Respects
end Node
end OAI.NumberTheory.Beal.Gauss.Quadratic
end

/-!
# 嵌入域上的一致多项式逼近

各嵌入分别选系数。只用原数域中非实的一个元素和有理数逼近复系数。
由此，任何延拓嵌入在这些系数上的值都相同。
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Gauss.Approximation
open Filter Topology Finset NumberField
open scoped Classical BigOperators ComplexConjugate

variable {Ω I K : Type} [TopologicalSpace Ω]

theorem across [CompactSpace Ω] {l : Filter I} (P : I → Ω → Prop)
    (h : ∀ x, ∀ᶠ p in l ×ˢ 𝓝 x, P p.1 p.2) : ∀ᶠ i in l, ∀ x, P i x := by
  have hu : ∀ᶠ p in l ×ˢ 𝓝ˢ (Set.univ : Set Ω), P p.1 p.2 :=
    isCompact_univ.mem_prod_nhdsSet_of_forall (fun x _ => h x)
  exact hu.curry.mono fun _ ht x => ht.self_of_nhdsSet x (Set.mem_univ x)

theorem Algebra.exponential [CompactSpace Ω] {A : Algebra Ω} {f : Ω → ℂ}
    (h : f ∈ A.ring) : (fun z => Complex.exp (f z)) ∈ A.ring := by
  obtain ⟨g,hg,rfl⟩ := h
  refine ⟨NormedSpace.exp g,?_,?_⟩
  · refine A.closed.mem_of_tendsto (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) g)
      (Eventually.of_forall fun s => A.base.sum_mem fun j _ => ?_)
    have he : ((j.factorial : ℂ)⁻¹) • g^j =
        ContinuousMap.const Ω (j.factorial : ℂ)⁻¹ * g^j := by
      apply ContinuousMap.ext
      intro x
      exact smul_eq_mul _ _
    rw [he]
    exact A.base.mul_mem (A.scalar _) (A.base.pow_mem hg _)
  funext z
  change (NormedSpace.exp g) z = Complex.exp (g z)
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ z)
    (continuous_eval_const _) g

variable [Field K] (σ : K →+* ℂ) (a : I → C(Ω,ℂ))

def read : MvPolynomial I K →+* C(Ω,ℂ) :=
  MvPolynomial.eval₂Hom ((algebraMap ℂ C(Ω,ℂ)).comp σ) a

theorem read_apply (p : MvPolynomial I K) (x : Ω) :
    read σ a p x = MvPolynomial.eval₂Hom σ (fun i => a i x) p := by
  let e := (ContinuousMap.evalAlgHom ℂ ℂ x).toRingHom
  exact MvPolynomial.map_eval₂Hom ((algebraMap ℂ C(Ω,ℂ)).comp σ) a e p

theorem constants (x : K) :
    ContinuousMap.const Ω (σ x) ∈ (read σ a).range := by
  refine ⟨MvPolynomial.C x,?_⟩
  rw [read,MvPolynomial.eval₂Hom_C]
  rfl

variable [NumberField K] [CompactSpace Ω] [T2Space Ω]

theorem reals (r : ℝ) :
    ContinuousMap.const Ω (r : ℂ) ∈ (read σ a).range.topologicalClosure := by
  refine Rat.denseRange_cast.induction_on r ?_ ?_
  · exact (read σ a).range.isClosed_topologicalClosure.preimage
      (ContinuousMap.continuous_const'.comp Complex.continuous_ofReal)
  intro q
  apply (read σ a).range.le_topologicalClosure
  simpa only [Complex.ofReal_ratCast,map_ratCast] using constants σ a (q : K)

variable [IsTotallyComplex K]

theorem imag : ∃ x, (σ x).im ≠ 0 := by
  by_contra! h
  refine IsTotallyComplex.complexEmbedding_not_isReal σ (ComplexEmbedding.isReal_iff.mpr ?_)
  apply RingHom.ext
  intro x
  rw [ComplexEmbedding.conjugate_coe_eq,Complex.conj_eq_iff_im.mpr (h x)]

theorem complex_scalars (z : ℂ) :
    ContinuousMap.const Ω z ∈ (read σ a).range.topologicalClosure := by
  obtain ⟨x,hx⟩ := imag σ
  let t := z.im/(σ x).im
  have he : ContinuousMap.const Ω z = ContinuousMap.const Ω ((z.re-t*(σ x).re:ℝ) : ℂ) +
      ContinuousMap.const Ω (t:ℂ) * ContinuousMap.const Ω (σ x) := by
    apply ContinuousMap.ext
    intro w
    change z = ((z.re-t*(σ x).re:ℝ) : ℂ) + (t:ℂ)*σ x
    apply Complex.ext
    · simp
    simp [t,div_mul_cancel₀ _ hx]
  rw [he]
  exact (read σ a).range.topologicalClosure.add_mem (reals σ a _)
    ((read σ a).range.topologicalClosure.mul_mem (reals σ a _)
      ((read σ a).range.le_topologicalClosure (constants σ a x)))

def generated : Algebra Ω :=
  ⟨(read σ a).range.topologicalClosure,(read σ a).range.isClosed_topologicalClosure,
    complex_scalars σ a⟩

theorem coordinate (i : I) : (fun z => a i z) ∈ (generated σ a).ring := by
  refine ⟨a i,(read σ a).range.le_topologicalClosure ?_,rfl⟩
  exact ⟨MvPolynomial.X i,MvPolynomial.eval₂Hom_X' _ _ _⟩

theorem approximate {f : Ω → ℂ} (h : f ∈ (generated σ a).ring) :
    ∃ p : ℕ → MvPolynomial I K, ∀ x : Ω,
      Tendsto (fun t : ℕ × Ω => MvPolynomial.eval₂Hom σ (fun i => a i t.2) (p t.1))
        (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
  obtain ⟨g,hg,rfl⟩ := h
  change g ∈ closure ((read σ a).range : Set C(Ω,ℂ)) at hg
  obtain ⟨u,hu,hg⟩ := mem_closure_iff_seq_limit.mp hg
  choose p hp using (show ∀ n, ∃ q, read σ a q = u n from hu)
  refine ⟨p,fun x => ?_⟩
  simp_rw [← read_apply,hp]
  exact (hg.comp tendsto_fst).eval tendsto_snd

end OAI.NumberTheory.Beal.Gauss.Approximation
end
end FileGBOrtho
