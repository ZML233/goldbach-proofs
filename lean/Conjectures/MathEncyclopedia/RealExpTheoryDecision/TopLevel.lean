import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- RankData.lean
section
noncomputable section
namespace TarskiDC.Level
open Cardinal Module
variable {K M Γ ι A T : Type} [Field K] [Field M] [Algebra M K]
    [LinearOrderedCommGroupWithZero Γ] [Fintype ι]
    [AddCommGroup A] [AddCommGroup T]

def Taylor (v : Valuation K Γ) (x y : K) : Prop :=
  v y = 1 ∧ ∀ n : ℕ,
    v (y - ∑ k ∈ Finset.range (n+1), x ^ k / (k.factorial : K)) ≤ v x ^ (n+1)

structure Inputs (v : Valuation K Γ) (A : Type) [AddCommGroup A] where
  x : A →ₗ[ℤ] K
  inj : Function.Injective x
  small : ∀ a, v (x a) < 1
  exp : ∀ a, ∃ y, Taylor v (x a) y

structure Values (v : Valuation K Γ) (T : Type) [AddCommGroup T] where
  t : AddChar T K
  sep : ∀ a, v (t a) = 1 → a = 0

def Base (M : Type) [Field M] [Algebra M K] (v : Valuation K Γ) : Prop :=
  ∀ x : M, x ≠ 0 → v (algebraMap M K x) = 1

def Coeff (M : Type) [Field M] [Algebra M K] (v : Valuation K Γ) : Prop :=
  Base M v ∧ ∀ z, v z ≤ 1 → ∃ c : M, v (z - algebraMap M K c) < 1

def TopLevel (v : Valuation K Γ) : Prop :=
  ∀ z w : K, 1 < v z → ∃ n : ℕ, v w < v z ^ n

def RankOneBound : Prop :=
  ∀ {ι τ C K Γ : Type} [Fintype ι] [Fintype τ] [Field K] [CharZero K]
    [Field C] [CharZero C] [Algebra C K] [LinearOrderedCommGroupWithZero Γ]
    [IsAlgClosed K] (v : Valuation K Γ), Function.Surjective v →
    Coeff C v → TopLevel v → ∀ (x y : ι → K) (t : τ → K),
    (∀ i, v (x i) < 1) → (∀ i, Taylor v (x i) (y i)) →
    (∀ m : ι → ℤ, (∑ i, m i • x i) = 0 → m = 0) →
    (∀ i, t i ≠ 0) → (∀ m : τ → ℤ, (∏ j, v (t j) ^ m j) = 1 → m = 0) →
    (↑(Fintype.card ι + Fintype.card τ) : Cardinal) ≤ Algebra.trdeg C K

theorem char_ne_zero (t : AddChar T K) (a : T) : t a ≠ 0 := by
  intro h
  have hc := t.map_add_eq_mul a (-a)
  simp [h] at hc

def valueMap (v : Valuation K Γ) (t : AddChar T K) : T →ₗ[ℤ] Additive Γˣ :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun i => Additive.ofMul (Units.mk0 (v (t i)) (by
      rw [v.ne_zero_iff]; exact char_ne_zero _ _))
    map_zero' := by
      apply Additive.toMul.injective
      apply Units.ext
      change v (t 0) = 1
      simp
    map_add' := by
      intro a b
      apply Additive.toMul.injective
      apply Units.ext
      change v (t (a + b)) = v (t a) * v (t b)
      rw [t.map_add_eq_mul,map_mul] }

@[simp] theorem valueMap_eq_zero (v : Valuation K Γ) (t : AddChar T K) (a : T) :
    valueMap v t a = 0 ↔ v (t a) = 1 := by
  constructor
  · intro h
    exact congrArg (fun w : Additive Γˣ => (w.toMul : Γ)) h
  · intro h
    apply Additive.toMul.injective
    apply Units.ext
    exact h

theorem char_sum (t : AddChar T K) (z : ι → T) (m : ι → ℤ) :
    t (∑ i, m i • z i) = ∏ i, t (z i) ^ m i := by
  classical
  suffices ∀ s : Finset ι, t (∑ i ∈ s, m i • z i) = ∏ i ∈ s, t (z i) ^ m i from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,t.map_add_eq_mul,t.map_zsmul_eq_zpow,ih]

theorem independent_coeff {z : ι → A} (hz : LinearIndependent ℤ z)
    (m : ι → ℤ) (h : ∑ i, m i • z i = 0) : m = 0 :=
  funext (Fintype.linearIndependent_iff.mp hz m h)

theorem rank_top [CharZero K] [IsAlgClosed K] [CharZero M] (hb : RankOneBound)
    {v : Valuation K Γ} (hs : Function.Surjective v)
    (hc : Coeff M v) (ht : TopLevel v) (u : Inputs v A) (t : AddChar T K)
    [Module.Finite ℤ A] [Module.Finite ℤ T] :
    Module.rank ℤ A + Module.rank ℤ (LinearMap.range (valueMap v t)) ≤
      Algebra.trdeg M K := by
  classical
  obtain ⟨s,hsr,hsi⟩ := exists_set_linearIndependent ℤ A
  obtain ⟨q,hqr,hqi⟩ := exists_set_linearIndependent ℤ (LinearMap.range (valueMap v t))
  let : Fintype s := @Fintype.ofFinite s
    (by exact hsi.finite)
  let : Fintype q := @Fintype.ofFinite q
    (by exact hqi.finite)
  choose y hy using fun i : s => u.exp i
  have images (j : q) : ∃ z, valueMap v t z = j.val.val := j.val.property
  choose z hz using images
  rw [← hsr,← hqr, Cardinal.mk_fintype,Cardinal.mk_fintype,← Nat.cast_add]
  apply hb v hs hc ht (fun i : s => u.x i) y (fun j => t (z j)) (fun i => u.small i) hy
  · intro m hm
    apply independent_coeff hsi m
    apply u.inj
    rw [map_sum, map_zero]; simp only [map_zsmul]; exact hm
  · exact fun j => char_ne_zero t (z j)
  · intro m hm
    apply independent_coeff hqi m
    apply Subtype.ext
    change (↑(∑ j : q, m j • (j.val : LinearMap.range (valueMap v t))) : Additive Γˣ) = 0
    have h := (valueMap_eq_zero v t (∑ j : q, m j • z j)).mpr (by
      rw [char_sum,map_prod]
      simpa only [map_zpow₀] using hm)
    simp only [map_sum,map_zsmul,hz] at h
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h

end TarskiDC.Level
end
end

-- FiniteLevel.lean
section
noncomputable section
namespace TarskiDC.Level
open Cardinal

def FiniteBound : Prop :=
  ∀ {M K : Type} [Field M] [Field K] [CharZero M] [CharZero K] [Algebra M K]
    (V : ValuationSubring K), Base M V.valuation → Algebra.trdeg M K < ℵ₀ →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → K) (t : κ → K),
    (∀ m : ι → ℤ, (∑ i, m i • a i) = 0 → ∀ i, m i = 0) →
    (∀ m : ι → ℤ, V.valuation (∑ i, m i • a i) < 1 ∧
      ∃ y, Taylor V.valuation (∑ i, m i • a i) y) →
    (∀ j, t j ≠ 0) →
    (∀ m : κ → ℤ, V.valuation (∏ j, t j ^ m j) = 1 → ∀ j, m j = 0) →
    (↑(Fintype.card ι + Fintype.card κ) : Cardinal) ≤ Algebra.trdeg M K

end TarskiDC.Level
end
end

-- ExtendValuation.lean
section
noncomputable section
namespace TarskiDC.Level
variable {K L : Type} [Field K] [Field L]

theorem extend_valuation (V : ValuationSubring K) (i : K →+* L) :
    ∃ W : ValuationSubring L, V.valuation.IsEquiv (W.valuation.comap i) := by
  let f := i.comp (algebraMap V K)
  obtain ⟨W,h,hf⟩ := IsLocalRing.exists_factor_valuationRing f
  have hw (a : V) : i (a : K) ∈ W := h a
  have hu (a : V) (he : W.valuation (i (a : K)) = 1) :
      V.valuation (a : K) = 1 := by
    apply (V.valuation_eq_one_iff a).mp
    apply IsUnit.of_map (f.codRestrict W.toSubring h)
    exact (W.valuation_eq_one_iff ⟨_,hw a⟩).mpr he
  refine ⟨W,Valuation.isEquiv_of_val_le_one ?_⟩
  intro x
  rw [V.valuation_le_one_iff,Valuation.comap_apply,W.valuation_le_one_iff]
  refine ⟨fun hx => hw ⟨x,hx⟩,fun hx => ?_⟩
  by_contra hn
  have hi := (V.mem_or_inv_mem x).resolve_left hn
  have hv : 1 < V.valuation x := lt_of_not_ge (fun he => hn (V.mem_of_valuation_le_one _ he))
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  apply ((V.valuation.one_lt_val_iff hx0).mp hv).ne
  apply hu ⟨_,hi⟩
  refine le_antisymm ((W.valuation_le_one_iff _).mpr (hw ⟨_,hi⟩)) ?_
  change 1 ≤ W.valuation (i x⁻¹)
  rw [map_inv₀,W.valuation.one_le_val_iff (inv_ne_zero ((map_ne_zero i).mpr hx0)),
    inv_inv,W.valuation_le_one_iff]
  exact hx

theorem Taylor.lift_field {V : ValuationSubring K} {W : ValuationSubring L}
    {i : K →+* L} (he : V.valuation.IsEquiv (W.valuation.comap i))
    {x y : K} (h : Taylor V.valuation x y) : Taylor W.valuation (i x) (i y) := by
  refine ⟨he.eq_one_iff_eq_one.mp h.1,fun n => ?_⟩
  have hr := h.2 n
  rw [← map_pow] at hr
  have ht := (he _ _).mp hr
  simpa only [Valuation.comap_apply,map_sub,map_sum,map_div₀,map_pow,map_natCast] using ht

end TarskiDC.Level
end
end

-- Coefficient.lean
section
noncomputable section
namespace TarskiDC.Level
open Cardinal Polynomial IntermediateField
variable {K C Γ : Type} [Field K] [Field C] [Algebra C K]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

theorem Base.algebraic (h : Base C v) : Base (algebraicClosure C K) v := by
  let : v.IsTrivialOn C := ⟨h⟩
  intro b hb
  change v (b : K) = 1
  by_contra hn
  have ht := Valuation.transcendental_of_ne_one (v := v) C (b : K)
    (show (b : K) ≠ 0 from fun e => hb (Subtype.ext e)) hn
  exact ht (mem_algebraicClosure_iff.mp b.property)

theorem norm_eval [IsAlgClosed C] (h : Base C v) {z : K}
    (hz : ∀ c : C, v (z - algebraMap C K c) = 1)
    (p : C[X]) (hp : p ≠ 0) : v (aeval z p) = 1 := by
  have hl (s : Multiset C) :
      v (aeval z (s.map (fun c => X - Polynomial.C c)).prod) = 1 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons c s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul,map_mul,ih,mul_one,
        map_sub,aeval_X,aeval_C,hz]
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [map_mul,map_mul,aeval_C,h p.leadingCoeff (leadingCoeff_ne_zero.mpr hp),one_mul]
  exact hl _

theorem extend_base [IsAlgClosed C] (h : Base C v) {z : K}
    (hz : ∀ c : C, v (z - algebraMap C K c) = 1) :
    Base C⟮z⟯ v ∧ Transcendental C z := by
  constructor
  · intro a ha
    have hne : (a : K) ≠ 0 := fun he => ha (Subtype.ext he)
    obtain ⟨p,q,hpq⟩ := (mem_adjoin_simple_iff C (a : K)).mp a.property
    have hp : p ≠ 0 := by rintro rfl; simp at hpq; contradiction
    have hq : q ≠ 0 := by rintro rfl; simp at hpq; contradiction
    change v (a : K) = 1
    rw [hpq,map_div₀,norm_eval h hz p hp,norm_eval h hz q hq,div_one]
  · rintro ⟨p,hp,he⟩
    have hv := norm_eval h hz p hp
    rw [he,map_zero] at hv
    exact zero_ne_one hv

theorem trdeg_drop {z : K} (hf : Algebra.trdeg C K < ℵ₀) (hz : Transcendental C z) :
    Algebra.trdeg C⟮z⟯ K < Algebra.trdeg C K := by
  have ha : 0 < Algebra.trdeg C C⟮z⟯ := by
    apply pos_of_ne_zero
    intro h
    have hi := trdeg_eq_zero_iff.mp h
    have hz' := hi.isAlgebraic (⟨z,mem_adjoin_simple_self C z⟩ : C⟮z⟯)
    exact hz (hz'.algHom C⟮z⟯.val)
  rw [← trdeg_add_eq C C⟮z⟯] at hf ⊢
  simpa only [zero_add] using
    (add_lt_add_iff_of_right_lt_aleph0 (add_lt_aleph0_iff.mp hf).2).mpr ha

theorem trdeg_sub (C : Type) [Field C] [Algebra C K] (D : IntermediateField C K) :
    Algebra.trdeg D K ≤ Algebra.trdeg C K := by
  rw [← trdeg_add_eq C D]
  exact le_add_self

end TarskiDC.Level
end
end

-- TopLevel.lean
section
noncomputable section
namespace TarskiDC.Level
open Cardinal IntermediateField
variable {K M : Type} [Field K] [Field M] [Algebra M K] {V W : ValuationSubring K}

theorem coarsen_le (h : V ≤ W) {x y : K} (hv : V.valuation x ≤ V.valuation y) :
    W.valuation x ≤ W.valuation y := by
  obtain ⟨a,ha⟩ := (V.valuation_le_iff _ _).mp hv
  exact (W.valuation_le_iff _ _).mpr ⟨⟨a,h a.property⟩,ha⟩

theorem coarsen_eq (h : V ≤ W) {x y : K} (hv : V.valuation x = V.valuation y) :
    W.valuation x = W.valuation y := le_antisymm (coarsen_le h hv.le) (coarsen_le h hv.ge)

theorem refine_lt (h : V ≤ W) {x y : K} (hw : W.valuation x < W.valuation y) :
    V.valuation x < V.valuation y := lt_of_not_ge fun hv => hw.not_ge (coarsen_le h hv)

theorem coarsen_one (h : V ≤ W) {x : K} (hv : V.valuation x = 1) : W.valuation x = 1 := by
  simpa only [map_one] using coarsen_eq (y := 1) (x := x) h (by simpa only [map_one] using hv)

theorem refine_small (h : V ≤ W) {x : K} (hw : W.valuation x < 1) : V.valuation x < 1 := by
  simpa only [map_one] using refine_lt (y := 1) (x := x) h (by simpa only [map_one] using hw)

theorem Base.coarsen (h : Base M V.valuation) (hw : V ≤ W) : Base M W.valuation :=
  fun x hx => coarsen_one hw (h x hx)

theorem nontrivial_scale (hv : V ≠ ⊤) : ∃ z, 1 < V.valuation z := by
  by_contra! h
  exact hv (top_unique fun x _ => V.mem_of_valuation_le_one _ (h x))

theorem grow_if_not_top (hv : ¬ TopLevel V.valuation) :
    ∃ W : ValuationSubring K, V ≤ W ∧ W ≠ ⊤ ∧
      ∃ z, 1 < V.valuation z ∧ W.valuation z = 1 := by
  unfold TopLevel at hv
  push Not at hv
  obtain ⟨z,w,hz,hw⟩ := hv
  let P := fun x : K => ∃ n : ℕ, V.valuation x ≤ V.valuation z ^ n
  have inc (x : K) (hx : x ∈ V) : P x :=
    ⟨0,by simpa only [pow_zero] using (V.valuation_le_one_iff x).mpr hx⟩
  let W : ValuationSubring K := {
    carrier := {x | P x}
    zero_mem' := inc 0 V.zero_mem
    one_mem' := inc 1 V.one_mem
    neg_mem' := by
      rintro x ⟨n,hn⟩
      exact ⟨n,(V.valuation.map_neg _).trans_le hn⟩, add_mem' := by
      rintro x y ⟨m,hm⟩ ⟨n,hn⟩
      exact ⟨max m n,V.valuation.map_add_le
        (hm.trans (pow_le_pow_right₀ hz.le (le_max_left _ _)))
        (hn.trans (pow_le_pow_right₀ hz.le (le_max_right _ _)))⟩
    mul_mem' := by
      rintro x y ⟨m,hm⟩ ⟨n,hn⟩
      refine ⟨m+n,?_⟩
      rw [map_mul,pow_add]
      exact mul_le_mul hm hn zero_le zero_le
    mem_or_inv_mem' := fun x => (V.mem_or_inv_mem x).imp (inc x) (inc x⁻¹) }
  have hle : V ≤ W := fun x => inc x
  refine ⟨W,hle,?_,z,hz,?_⟩
  · intro he
    have hx : w ∈ W := he.symm ▸ ValuationSubring.mem_top w
    obtain ⟨n,hn⟩ := hx
    exact (pow_lt_pow_right₀ hz (Nat.lt_succ_self n)).not_ge ((hw (n+1)).trans hn)
  · have hne : z ≠ 0 := by rintro rfl; simp at hz
    apply le_antisymm
    · exact (W.valuation_le_one_iff z).mpr (show z ∈ W from ⟨1,by simp⟩)
    · rw [W.valuation.one_le_val_iff hne,W.valuation_le_one_iff]
      exact hle ((V.valuation_le_one_iff _).mp ((V.valuation.one_le_val_iff hne).mp hz.le))

theorem residue_exists_of_min [IsAlgClosed K] [IsAlgClosed M]
    (h : Base M V.valuation) (hf : Algebra.trdeg M K < ℵ₀)
    (hmin : ∀ (D : IntermediateField M K), IsAlgClosed D → Base D V.valuation →
      Algebra.trdeg M K ≤ Algebra.trdeg D K) : Coeff M V.valuation := by
  refine ⟨h,fun z hz => ?_⟩
  by_contra! hn
  have he (c : M) : V.valuation (z - algebraMap M K c) = 1 := by
    apply le_antisymm _ (hn c)
    apply V.valuation.map_sub_le hz
    by_cases hc : c = 0
    · simp [hc]
    · exact (h c hc).le
  obtain ⟨hb,ht⟩ := extend_base h he
  let D := algebraicClosure M⟮z⟯ K
  have hcl : IsAlgClosed D := IsAlgClosure.isAlgClosed M⟮z⟯
  have hd := hmin (D.restrictScalars M) hcl hb.algebraic
  exact (trdeg_drop hf ht).not_ge (hd.trans (trdeg_sub M⟮z⟯ D))

theorem top_coefficient [IsAlgClosed K] (hv : V ≠ ⊤) (h : Base M V.valuation)
    (hf : Algebra.trdeg M K < ℵ₀) :
    ∃ (W : ValuationSubring K) (C : IntermediateField M K), V ≤ W ∧ W ≠ ⊤ ∧
      IsAlgClosed C ∧ Coeff C W.valuation ∧ TopLevel W.valuation := by
  classical
  let S : Set (ValuationSubring K × IntermediateField M K) :=
    {p | V ≤ p.1 ∧ p.1 ≠ ⊤ ∧ IsAlgClosed p.2 ∧ Base p.2 p.1.valuation}
  have hs : S.Nonempty :=
    ⟨(V,algebraicClosure M K),le_rfl,hv,IsAlgClosure.isAlgClosed M,h.algebraic⟩
  let d := fun p : ValuationSubring K × IntermediateField M K => Algebra.trdeg p.2 K
  let p := Function.argminOn d S hs
  let W := p.1
  let C := p.2
  obtain ⟨hw,hw',hcl,hb⟩ : V ≤ W ∧ W ≠ ⊤ ∧ IsAlgClosed C ∧ Base C W.valuation :=
    Function.argminOn_mem d S hs
  have hfc : Algebra.trdeg C K < ℵ₀ := (trdeg_sub M C).trans_lt hf
  have full (U : ValuationSubring K) (hu : W ≤ U) (hne : U ≠ ⊤) : Coeff C U.valuation := by
    apply residue_exists_of_min (hb.coarsen hu) hfc
    intro D hD hbase
    exact Function.argminOn_le d S (a := (U,D.restrictScalars M)) ⟨hw.trans hu,hne,hD,hbase⟩
  refine ⟨W,C,hw,hw',hcl,full W le_rfl hw',?_⟩
  by_contra hn
  obtain ⟨U,hu,hne,z,hz,hzu⟩ := grow_if_not_top hn
  obtain ⟨c,hc⟩ := (full U hu hne).2 z hzu.le
  have hl := refine_small hu hc
  have hv' : W.valuation (algebraMap C K c) ≤ 1 := by
    by_cases h0 : c = 0
    · simp [h0]
    · exact (hb c h0).le
  exact hz.not_ge (by
    simpa only [sub_add_cancel] using W.valuation.map_add_le hl.le hv')

end TarskiDC.Level
end
end
