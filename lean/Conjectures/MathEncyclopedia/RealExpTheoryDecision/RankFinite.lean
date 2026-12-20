import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.TopLevel

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- ResidueMap.lean
section
noncomputable section
namespace TarskiDC.Level
variable {K C : Type} [Field K] [Field C] [Algebra C K]
    {V W : ValuationSubring K}

theorem Base.le_one (h : Base C W.valuation) (c : C) :
    W.valuation (algebraMap C K c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (h c hc).le

theorem Base.eq_of_close (h : Base C W.valuation) {x : K} {a b : C}
    (ha : W.valuation (x - algebraMap C K a) < 1)
    (hb : W.valuation (x - algebraMap C K b) < 1) : a = b := by
  by_contra hn
  have hs := W.valuation.map_sub_lt hb ha
  rw [sub_sub_sub_cancel_left,← map_sub,h _ (sub_ne_zero.mpr hn)] at hs
  exact lt_irrefl _ hs

def project (h : Coeff C W.valuation) : W →+* C := by
  choose r hr using fun x : W => h.2 x (W.valuation_le_one x)
  refine {
    toFun := r
    map_zero' := h.1.eq_of_close (hr 0) (by simp)
    map_one' := h.1.eq_of_close (hr 1) (by simp)
    map_add' := ?_
    map_mul' := ?_
  }
  rotate_left
  · intro a b
    apply h.1.eq_of_close (hr (a+b))
    rw [map_add]
    change W.valuation ((a : K) + (b : K) - _) < 1
    rw [add_sub_add_comm]
    exact W.valuation.map_add_lt (hr a) (hr b)
  · intro a b
    apply h.1.eq_of_close (hr (a*b))
    rw [map_mul]
    change W.valuation ((a : K) * (b : K) - _) < 1
    rw [show (a : K)*b - algebraMap C K (r a)*algebraMap C K (r b) =
        ((a : K) - algebraMap C K (r a)) * b +
          algebraMap C K (r a) * ((b : K) - algebraMap C K (r b)) by ring]
    apply W.valuation.map_add_lt
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (W.valuation_le_one b)) (hr a)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (h.1.le_one _)) (hr b)

theorem project_close (h : Coeff C W.valuation) (x : W) :
    W.valuation ((x : K) - algebraMap C K (project h x)) < 1 :=
  (h.2 x (W.valuation_le_one x)).choose_spec

theorem project_zero_iff (h : Coeff C W.valuation) (x : W) :
    project h x = 0 ↔ W.valuation (x : K) < 1 := by
  have h' := project_close h x
  constructor
  · intro he
    simpa only [he,map_zero,sub_zero] using h'
  · intro hx
    exact h.1.eq_of_close h' (by simpa only [map_zero,sub_zero] using hx)

theorem project_le (h : Coeff C W.valuation) (hw : V ≤ W) (x : W) :
    V.valuation (algebraMap C K (project h x)) ≤ V.valuation (x : K) := by
  by_cases hx : W.valuation (x : K) < 1
  · rw [(project_zero_iff h x).mpr hx,map_zero,map_zero]
    exact zero_le
  · have hle := refine_lt hw ((project_close h x).trans_le (not_lt.mp hx))
    have h' := V.valuation.map_sub_le (le_refl (V.valuation (x : K))) hle.le
    rwa [sub_sub_cancel] at h'

theorem project_one (h : Coeff C W.valuation) (hw : V ≤ W) (x : W)
    (hx : V.valuation (x : K) = 1) :
    V.valuation (algebraMap C K (project h x)) = 1 := by
  have he := refine_small hw (project_close h x)
  have h' := V.valuation.map_sub_eq_of_lt_left (he.trans_eq hx.symm)
  rwa [sub_sub_cancel,hx] at h'

def includeConst (h : Coeff C W.valuation) : C →+* W :=
  { toFun := fun c => ⟨algebraMap C K c, W.mem_of_valuation_le_one _ (h.1.le_one c)⟩
    map_zero' := Subtype.ext (map_zero _)
    map_one' := Subtype.ext (map_one _)
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
    map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }

@[simp] theorem project_const (h : Coeff C W.valuation) (c : C) :
    project h (includeConst h c) = c :=
  h.1.eq_of_close (project_close h _) (by
    change W.valuation (algebraMap C K c - algebraMap C K c) < 1
    simp)

end TarskiDC.Level
end
end

-- TaylorTransfer.lean
section
noncomputable section
namespace TarskiDC.Level
variable {K C : Type} [Field K] [Field C] [Algebra C K]
    {V W : ValuationSubring K}

abbrev lower (V : ValuationSubring K) (C : Type) [Field C] [Algebra C K] :=
  (V.valuation.comap (algebraMap C K)).valuationSubring

theorem lower_equiv : (V.valuation.comap (algebraMap C K)).IsEquiv (lower V C).valuation :=
  Valuation.isEquiv_valuation_valuationSubring _

theorem Taylor.coarsen {x y : K} (h : Taylor V.valuation x y) (hw : V ≤ W) :
    Taylor W.valuation x y := by
  refine ⟨coarsen_one hw h.1,fun n => ?_⟩
  rw [← map_pow]
  apply coarsen_le hw
  rw [map_pow]
  exact h.2 n

def series (h : Coeff C W.valuation) (x : W) (n : ℕ) : W :=
  ∑ i ∈ Finset.range (n+1), x ^ i * includeConst h ((i.factorial : C)⁻¹)

theorem series_up (h : Coeff C W.valuation) (x : W) (n : ℕ) :
    algebraMap W K (series h x n) =
      ∑ i ∈ Finset.range (n+1), (x : K) ^ i / (i.factorial : K) := by
  unfold series
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow]
  change (x : K) ^ i * algebraMap C K ((i.factorial : C)⁻¹) = _
  rw [map_inv₀,map_natCast,div_eq_mul_inv]

theorem series_down (h : Coeff C W.valuation) (x : W) (n : ℕ) :
    project h (series h x n) =
      ∑ i ∈ Finset.range (n+1), (project h x) ^ i / (i.factorial : C) := by
  simp only [series,map_sum,map_mul,map_pow,project_const,div_eq_mul_inv]

theorem project_mono (h : Coeff C W.valuation) (hw : V ≤ W) (x y : W)
    (hle : V.valuation (x : K) ≤ V.valuation (y : K)) :
    (lower V C).valuation (project h x) ≤ (lower V C).valuation (project h y) := by
  obtain ⟨a,ha⟩ := (V.valuation_le_iff _ _).mp hle
  let b : W := ⟨a,hw a.property⟩
  have hb : b * y = x := Subtype.ext ha
  apply (lower_equiv _ _).mp
  rw [← hb,map_mul,map_mul]
  apply mul_le_of_le_one_left zero_le
  exact (project_le h hw b).trans (V.valuation_le_one a)

theorem project_small (h : Coeff C W.valuation) (hw : V ≤ W) (x : W)
    (hx : V.valuation (x : K) < 1) : (lower V C).valuation (project h x) < 1 := by
  apply lower_equiv.lt_one_iff_lt_one.mp
  exact (project_le h hw x).trans_lt hx

theorem project_unit (h : Coeff C W.valuation) (hw : V ≤ W) (x : W)
    (hx : V.valuation (x : K) = 1) : (lower V C).valuation (project h x) = 1 := by
  apply lower_equiv.eq_one_iff_eq_one.mp
  exact project_one h hw x hx

theorem Taylor.descend (h : Coeff C W.valuation) (hw : V ≤ W) {x y : W}
    (ht : Taylor V.valuation (x : K) (y : K)) :
    Taylor (lower V C).valuation (project h x) (project h y) := by
  refine ⟨project_unit h hw _ ht.1,fun n => ?_⟩
  have he : V.valuation (algebraMap W K (y-series h x n)) ≤
      V.valuation (algebraMap W K (x^(n+1))) := by
    rw [map_sub,series_up,map_pow,map_pow]
    exact ht.2 n
  have hl := project_mono h hw (y-series h x n) (x^(n+1)) he
  rwa [map_sub,series_down,map_pow,map_pow] at hl

end TarskiDC.Level
end
end

-- RankSplit.lean
section
noncomputable section
namespace TarskiDC.Level
variable {K C A T : Type} [Field K] [Field C] [Algebra C K]
    {V W : ValuationSubring K} [AddCommGroup A] [AddCommGroup T]

def Inputs.bounded (u : Inputs V.valuation A) (hw : V ≤ W) : A →ₗ[ℤ] W where
  toFun a := ⟨u.x a,hw (V.mem_of_valuation_le_one _ (u.small a).le)⟩
  map_add' _ _ := Subtype.ext (u.x.map_add _ _)
  map_smul' _ _ := Subtype.ext (u.x.map_smul _ _)

def Inputs.residue (u : Inputs V.valuation A) (hw : V ≤ W) (h : Coeff C W.valuation) :
    A →ₗ[ℤ] C := (project h).toAddMonoidHom.toIntLinearMap.comp (u.bounded hw)

def Inputs.high (u : Inputs V.valuation A) (hw : V ≤ W) (h : Coeff C W.valuation) :
    Inputs W.valuation (LinearMap.ker (u.residue hw h)) where
  x := u.x.comp (LinearMap.ker (u.residue hw h)).subtype
  inj := fun _ _ he => Subtype.ext (u.inj he)
  small a := (project_zero_iff h (u.bounded hw a.val)).mp a.property
  exp a := (u.exp a.val).imp fun _ hy => hy.coarsen hw

def Inputs.low (u : Inputs V.valuation A) (hw : V ≤ W) (h : Coeff C W.valuation) :
    Inputs (lower V C).valuation (LinearMap.range (u.residue hw h)) where
  x := (LinearMap.range (u.residue hw h)).subtype
  inj := Subtype.val_injective
  small a := by
    obtain ⟨b,hb⟩ := a.property
    change (lower V C).valuation a.val < 1
    rw [← hb]
    exact project_small h hw (u.bounded hw b) (u.small b)
  exp a := by
    obtain ⟨b,hb⟩ := a.property
    obtain ⟨y,hy⟩ := u.exp b
    let z : W := ⟨y, hw (V.mem_of_valuation_le_one _ hy.1.le)⟩
    refine ⟨project h z,?_⟩
    change Taylor _ a.val _
    rw [← hb]
    exact Taylor.descend h hw (x := u.bounded hw b) (y := z) hy

def Values.toUnits (u : Values V.valuation T) (W : ValuationSubring K) :
    AddChar (LinearMap.ker (valueMap W.valuation u.t)) W where
  toFun a := ⟨u.t a, W.mem_of_valuation_le_one _
    ((valueMap_eq_zero W.valuation u.t a).mp a.property).le⟩
  map_zero_eq_one' := Subtype.ext u.t.map_zero_eq_one
  map_add_eq_mul' a b := Subtype.ext (u.t.map_add_eq_mul a b)

def Values.low (u : Values V.valuation T) (hw : V ≤ W) (h : Coeff C W.valuation) :
    Values (lower V C).valuation (LinearMap.ker (valueMap W.valuation u.t)) where
  t := {
    toFun := fun a => project h (u.toUnits W a)
    map_zero_eq_one' := by rw [AddChar.map_zero_eq_one,map_one]
    map_add_eq_mul' := by intros; rw [AddChar.map_add_eq_mul,map_mul] }
  sep a ha := by
    let z := u.toUnits W a
    have he : V.valuation (algebraMap C K (project h z)) = 1 :=
      (lower_equiv (V := V) (C := C)).eq_one_iff_eq_one.mpr ha
    have hl := refine_small hw (project_close h z)
    have hv := V.valuation.map_add_eq_of_lt_right (hl.trans_eq he.symm)
    rw [sub_add_cancel,he] at hv
    exact Subtype.ext (u.sep a.val hv)

end TarskiDC.Level
end
end

-- RankTower.lean
section
noncomputable section
namespace TarskiDC.Level
open Cardinal
variable {K C M A T : Type} [Field K] [Field M] [Algebra M K]
    {V W : ValuationSubring K} [AddCommGroup A] [AddCommGroup T]

theorem rank_trivial (h : V = ⊤) (u : Inputs V.valuation A) (t : Values V.valuation T) :
    Module.rank ℤ A + Module.rank ℤ T = 0 := by
  have hu (x : K) (hx : x ≠ 0) : V.valuation x = 1 := by
    have le (y) : V.valuation y ≤ 1 := (V.valuation_le_one_iff y).mpr (h.symm ▸
      ValuationSubring.mem_top y)
    exact le_antisymm (le _) ((V.valuation.one_le_val_iff hx).mpr (le _))
  have hzero (a) : u.x a = 0 := by
    by_contra hne
    exact (u.small a).ne (hu _ hne)
  have ht (b : T) : b = 0 := t.sep b (hu _ (char_ne_zero _ _))
  have : Subsingleton A := ⟨fun a b => u.inj ((hzero a).trans (hzero b).symm)⟩
  have : Subsingleton T := ⟨fun a b => (ht a).trans (ht b).symm⟩
  simp

theorem Base.lower_field (h : Base M V.valuation) (C : IntermediateField M K) :
    Base M (lower V C).valuation := by
  intro a ha
  apply (lower_equiv (V := V) (C := C)).eq_one_iff_eq_one.mp
  exact h a ha

theorem smaller_base (C : IntermediateField M K) (h : Base C W.valuation)
    (hw : W ≠ ⊤) (hf : Algebra.trdeg M K < ℵ₀) : Algebra.trdeg M C < Algebra.trdeg M K := by
  obtain ⟨z,hz⟩ := nontrivial_scale hw
  let : W.valuation.IsTrivialOn C := ⟨h⟩
  have ht := Valuation.transcendental_of_ne_one (v := W.valuation) C z
    (by rintro rfl; simp at hz) hz.ne'
  have ht' : 0 < Algebra.trdeg C K := by
    apply pos_of_ne_zero
    intro he
    exact ht ((trdeg_eq_zero_iff.mp he).isAlgebraic z)
  rw [← trdeg_add_eq (A := K) M C] at hf ⊢
  simpa only [add_zero] using
    (add_lt_add_iff_of_left_lt_aleph0 (add_lt_aleph0_iff.mp hf).1).mpr ht'

theorem rank_tower (hb : RankOneBound) (M : Type) [Field M] [CharZero M]
    (d : Cardinal.{0}) (hf : d < ℵ₀) :
    ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra M K],
    Algebra.trdeg M K = d → ∀ (V : ValuationSubring K), Base M V.valuation →
    ∀ {A T : Type} [AddCommGroup A] [AddCommGroup T]
      [Module.Finite ℤ A] [Module.Finite ℤ T],
    Inputs V.valuation A → Values V.valuation T →
    Module.rank ℤ A + Module.rank ℤ T ≤ Algebra.trdeg M K := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro K _ _ _ _ he V h A T _ _ _ _ u t
    by_cases htop : V = ⊤
    · rw [rank_trivial htop u t]
      exact zero_le
    have hk := he.trans_lt hf
    obtain ⟨W,C,hw,hne,hc,hres,harch⟩ := top_coefficient htop h hk
    have hlt := smaller_base C hres.1 hne hk
    have high := rank_top hb W.valuation_surjective hres harch (u.high hw hres) t.t
    have low := ih _ (hlt.trans_eq he) (hlt.trans hk) (K := C) rfl (lower V C)
      (h.lower_field C) (u.low hw hres) (t.low hw hres)
    rw [← trdeg_add_eq (A := K) M C, ← (u.residue hw hres).rank_range_add_rank_ker,
      ← (valueMap W.valuation t.t).rank_range_add_rank_ker]
    refine le_trans ?_ (add_le_add low high)
    exact le_of_eq (by ac_rfl)

end TarskiDC.Level
end
end

-- RankFinite.lean
section
noncomputable section
namespace TarskiDC.Level
open Cardinal
variable {K L ι : Type} [Field K] [Field L] [Fintype ι]
    {V : ValuationSubring K} {W : ValuationSubring L} {i : K →+* L}

def lift_inputs (he : V.valuation.IsEquiv (W.valuation.comap i))
    (a : ι → K) (hlin : ∀ m : ι → ℤ, (∑ j, m j • a j) = 0 → ∀ j, m j = 0)
    (ht : ∀ m : ι → ℤ, V.valuation (∑ j, m j • a j) < 1 ∧
      ∃ y, Taylor V.valuation (∑ j, m j • a j) y) :
    Inputs W.valuation (ι → ℤ) where
  x := i.toAddMonoidHom.toIntLinearMap.comp (Fintype.linearCombination ℤ a)
  inj := by
    intro b c heq
    have hbc : Fintype.linearCombination ℤ a b = Fintype.linearCombination ℤ a c :=
      i.injective heq
    have hz : Fintype.linearCombination ℤ a (b-c) = 0 := by rw [map_sub, hbc, sub_self]
    exact sub_eq_zero.mp (funext (hlin _ hz))
  small m := he.lt_one_iff_lt_one.mp (ht m).1
  exp m := by
    obtain ⟨y,hy⟩ := (ht m).2
    exact ⟨i y,hy.lift_field he⟩

def lift_values (he : V.valuation.IsEquiv (W.valuation.comap i))
    (t : ι → K) (hn : ∀ j, t j ≠ 0)
    (hi : ∀ m : ι → ℤ, V.valuation (∏ j, t j ^ m j) = 1 → ∀ j, m j = 0) :
    Values W.valuation (ι → ℤ) where
  t := {
    toFun := fun m => i (∏ j, t j ^ m j)
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by
      intro m n
      rw [← map_mul,← Finset.prod_mul_distrib]
      refine congrArg i (Finset.prod_congr rfl fun j _ => ?_)
      exact zpow_add₀ (hn j) _ _ }
  sep m hm := funext (hi m (he.eq_one_iff_eq_one.mpr hm))

theorem finite_of_one (hb : RankOneBound) : FiniteBound := by
  intro M K _ _ _ _ _ V h hf ι κ _ _ a t hlin ht hn hi
  obtain ⟨W,he⟩ := extend_valuation V (algebraMap K (AlgebraicClosure K))
  have hg : Base M W.valuation := by
    intro c hc
    rw [IsScalarTower.algebraMap_apply M K (AlgebraicClosure K)]
    exact he.eq_one_iff_eq_one.mp (h c hc)
  have hd : Algebra.trdeg M (AlgebraicClosure K) = Algebra.trdeg M K := by
    rw [← trdeg_add_eq (A := AlgebraicClosure K) M K,trdeg_eq_zero (R := K)
      (A := AlgebraicClosure K),add_zero]
  have hfull := rank_tower hb M _ hf hd W hg (lift_inputs he a hlin ht)
    (lift_values he t hn hi)
  rwa [rank_fun',rank_fun',← Nat.cast_add,hd] at hfull

end TarskiDC.Level
end
end
