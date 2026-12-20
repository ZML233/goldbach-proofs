import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Growth

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- RankBound.lean
section
noncomputable section
namespace TarskiDC.Rank

def Hull (M : Type) [Field M] {N : Type} [Field N] [LinearOrder N] [Algebra M N]
    (x : N) : Prop := ∃ a : M, |x| ≤ algebraMap M N a

def Tiny (M : Type) [Field M] [LinearOrder M] {N : Type} [Field N] [LinearOrder N]
    [Algebra M N] (x : N) : Prop := ∀ a : M, 0 < a → |x| < algebraMap M N a

def LowerBound (M N : Type) [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field N] [LinearOrder N] [IsOrderedRing N] [Algebra M N] (e : N → N) : Prop :=
  ExpLaws e → StrictMono (algebraMap M N) →
  ∀ (K : IntermediateField M N) [Algebra.EssFiniteType M K]
    (ι κ : Type) [Fintype ι] [Fintype κ] (a : ι → N) (t : κ → N),
    (∀ i, a i ∈ K) → (∀ i, e (a i) ∈ K) → (∀ i, Tiny M (a i)) →
    (∀ c : ι → ℤ, (∑ i, c i • a i) = 0 → ∀ i, c i = 0) →
    (∀ j, t j ∈ K) → (∀ j, t j ≠ 0) →
    (∀ c : κ → ℤ, Hull M (∏ j, t j ^ c j) →
      Hull M (∏ j, t j ^ c j)⁻¹ → ∀ j, c j = 0) →
    (↑(Fintype.card ι + Fintype.card κ : ℕ) : Cardinal) ≤ Algebra.trdeg M K

end TarskiDC.Rank
end
end

-- RankCoeffs.lean
section
noncomputable section
namespace TarskiDC.Rank
open Module
variable {M N ι : Type} [Field M] [Field N] [Algebra M N] [Fintype ι]

abbrev lin (x : ι → N) := Fintype.linearCombination ℤ x

theorem lin_mem (K : IntermediateField M N) {x : ι → N} (hx : ∀ i, x i ∈ K)
    (c : ι → ℤ) : lin x c ∈ K :=
  K.sum_mem fun i _ => zsmul_mem (hx i) (c i)

variable [LinearOrder N] [IsOrderedRing N] {e : N → N}

omit [IsOrderedRing N] in
theorem exp_lin (he : ExpLaws e) (x : ι → N) (c : ι → ℤ) :
    e (lin x c) = ∏ i, e (x i) ^ c i := by
  classical
  let E : AddChar N N := ⟨e, he.zero, he.add⟩
  have aux (s : Finset ι) : E (∑ i ∈ s, c i • x i) = ∏ i ∈ s, E (x i) ^ c i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, E.map_add_eq_mul, ih, E.map_zsmul_eq_zpow]
  exact aux Finset.univ

omit [IsOrderedRing N] in
theorem exp_lin_mem (he : ExpLaws e) (K : IntermediateField M N)
    {x : ι → N} (hx : ∀ i, e (x i) ∈ K)
    (c : ι → ℤ) : e (lin x c) ∈ K := by
  rw [exp_lin he]
  exact K.prod_mem fun i _ => zpow_mem (hx i) (c i)

def hullModule (M N : Type) [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [Algebra M N] : Submodule ℤ N :=
  AddSubgroup.toIntSubmodule {
    carrier := {x : N | Hull M x}
    zero_mem' := ⟨0, by simp⟩
    neg_mem' := by
      rintro x ⟨a, ha⟩
      exact ⟨a, by simpa using ha⟩, add_mem' := by
      rintro x y ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a+b, by rw [map_add]; exact (abs_add_le x y).trans (add_le_add ha hb)⟩
  }

theorem split_inputs (M : Type) [Field M] [Algebra M N] (x : ι → N) :
    ∃ (d m : ℕ) (v : Fin d → ι → ℤ) (u : Fin m → ι → ℤ),
      d + m = Fintype.card ι ∧
      (∀ c : Fin d → ℤ, Hull M (lin (fun j => lin x (v j)) c) → ∀ j, c j = 0) ∧
      (∀ i, Hull M (lin x (u i))) ∧ LinearIndependent ℤ u := by
  let S : Submodule ℤ (ι → ℤ) := (hullModule M N).comap (lin x)
  let d := finrank ℤ ((ι → ℤ) ⧸ S)
  let m := finrank ℤ S
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank
    (show d ≤ finrank ℤ ((ι → ℤ) ⧸ S) from le_rfl)
  choose v hv using fun i => S.mkQ_surjective (w i)
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank
    (show m ≤ finrank ℤ S from le_rfl)
  refine ⟨d, m, v, fun i => (u i).val, ?_, ?_, fun i => (u i).property, ?_⟩
  · exact S.finrank_quotient_add_finrank.trans (Module.finrank_pi ℤ)
  · intro c hc
    have hs : (∑ i, c i • v i) ∈ S := by
      change lin x (∑ i, c i • v i) ∈ hullModule M N
      rw [map_sum]
      simp only [map_zsmul]
      exact hc
    have hq : S.mkQ (∑ i, c i • v i) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr hs
    simp only [map_sum, map_zsmul, hv] at hq
    exact Fintype.linearIndependent_iff.mp hw c hq
  · exact hu.map' S.subtype (LinearMap.ker_eq_bot.mpr S.injective_subtype)

omit [LinearOrder N] [IsOrderedRing N] in

theorem independent_shifts (x : ι → N)
    (hind : ∀ (c : ι → ℤ) (r : M), lin x c = algebraMap M N r → ∀ i, c i = 0)
    {κ : Type} [Fintype κ] (u : κ → ι → ℤ) (hu : LinearIndependent ℤ u)
    (r : κ → M) :
    ∀ c : κ → ℤ, (∑ j, c j • (lin x (u j) - algebraMap M N (r j))) = 0 →
      ∀ j, c j = 0 := by
  intro c hc
  apply Fintype.linearIndependent_iff.mp hu
  apply funext
  apply hind _ (∑ j, c j • r j)
  simp only [map_sum, map_zsmul]
  simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hc
  exact hc

end TarskiDC.Rank
end
end

-- RankMagnitude.lean
section
noncomputable section
namespace TarskiDC.Rank
open ArchimedeanClass
variable {M N ι : Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [Algebra M N] [Fintype ι]

theorem hull_zero (M N : Type) [Field M] [Field N] [LinearOrder N]
    [IsOrderedRing N] [Algebra M N] : Hull M (0 : N) :=
  ⟨0, by simp⟩

theorem abs_mem_field (K : IntermediateField M N) {u : N} (h : u ∈ K) : |u| ∈ K := by
  rcases le_total 0 u with hu|hu
  · rwa [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu]
    exact neg_mem h

theorem hull_abs {u : N} : Hull M |u| ↔ Hull M u := by simp [Hull]

omit [IsOrderedRing N] in
theorem hull_neg {u : N} : Hull M (-u) ↔ Hull M u := by simp [Hull]

def unboundedClasses (M : Type) [Field M] [Algebra M N] (x : ι → N) :
    Set (ArchimedeanClass N) :=
  {r | ∃ c : ι → ℤ, mk (lin x c) = r ∧ ¬ Hull M (lin x c)}

theorem finite_classes (M : Type) [Field M] [Algebra M N] (x : ι → N) :
    (unboundedClasses M x).Finite := by
  classical
  let S := unboundedClasses M x
  choose w hw hu using fun r : S => r.property
  have h : LinearIndependent ℤ w := by
    apply linearIndependent_iff'.mpr
    intro s c hc r hr
    by_contra hne
    let t := s.filter fun i => c i ≠ 0
    have ht : t.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr,hne⟩⟩
    let a (i : S) := c i • lin x (w i)
    have ha (i) (hi : i ∈ t) : mk (a i) = (i : ArchimedeanClass N) := by
      have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [show a i = (c i : N) * lin x (w i) by simp only [a, zsmul_eq_mul],
        mk_mul, mk_intCast hci, zero_add, hw]
    have hm : StrictMonoOn (mk ∘ a) (t : Set S) := by
      intro i hi j hj hij
      rw [Function.comp_apply, Function.comp_apply, ha i hi, ha j hj]
      exact hij
    have hz : ∑ i ∈ t, a i = 0 := by
      rw [Finset.sum_subset (Finset.filter_subset _ s) ?_]
      · have he := congrArg (lin x) hc
        rw [map_sum, map_zero] at he
        simp only [map_zsmul] at he
        exact he
      · intro i hi hn
        have hci : c i = 0 := by
          by_contra hci
          exact hn (Finset.mem_filter.mpr ⟨hi, hci⟩)
        simp [a, hci]
    have hh := mk_sum ht hm
    rw [hz, mk_zero, ha _ (Finset.min'_mem _ _)] at hh
    apply hu (t.min' ht)
    rw [← hw (t.min' ht), top_eq_mk_iff] at hh
    rw [hh]
    exact hull_zero M N
  exact Set.finite_coe_iff.mp h.finite

theorem slow_element (K : IntermediateField M N) {z : N} (hz : z ∈ K)
    (hz' : ¬ Hull M z) {x : ι → N} (hx : ∀ i, x i ∈ K) :
    ∃ u : N, u ∈ K ∧ 1 < u ∧ ¬ Hull M u ∧
      ∀ c : ι → ℤ, ¬ Hull M (lin x c) → ∃ k : ℕ, u ≤ (k : N) * |lin x c| := by
  classical
  have hlarge (a : N) (h : ¬ Hull M a) : 1 < |a| :=
    lt_of_not_ge fun h' => h ⟨1, by simpa using h'⟩
  let S := unboundedClasses M x
  by_cases hs : S.Nonempty
  · let := (finite_classes M x).fintype
    let : Nonempty S := hs.to_subtype
    obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ
      (fun r : S => r.val) Finset.univ_nonempty
    obtain ⟨v, hv, hu⟩ := r.property
    refine ⟨|lin x v|, abs_mem_field K (lin_mem K hx v), hlarge _ hu,
      mt hull_abs.mp hu, ?_⟩
    intro c h
    have hle : mk (lin x c) ≤ mk (lin x v) := by
      rw [hv]
      exact hr ⟨_, c, rfl, h⟩ (Finset.mem_univ _)
    obtain ⟨k, hk⟩ := mk_le_mk.mp hle
    exact ⟨k, by simpa only [nsmul_eq_mul] using hk⟩
  · exact ⟨|z|, abs_mem_field K hz, hlarge _ hz', mt hull_abs.mp hz',
      fun c h => (hs ⟨_, c, rfl, h⟩).elim⟩

end TarskiDC.Rank
end
end

-- RankValues.lean
section
noncomputable section
namespace TarskiDC.Rank
variable {M N ι : Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [Algebra M N] [Fintype ι] {e : N → N}

theorem large_product (he : ExpLaws e) {u w : N} (hu : 1 < u)
    (hw : 0 < w) (hinf : ¬ Hull M w)
    (hscale : ∃ k : ℕ, u ≤ (k : N) * w) (z : ℤ) :
    ¬ Hull M (u ^ z * e w) := by
  rintro ⟨a, ha⟩
  obtain ⟨k, hk⟩ := hscale
  have hlarge (b : M) : algebraMap M N b < w :=
    lt_of_not_ge fun h => hinf ⟨b, by rw [abs_of_pos hw]; exact h⟩
  have hu0 := zero_lt_one.trans hu
  have hp := mul_pos (zpow_pos hu0 z) (he.pos w)
  rw [abs_of_pos hp] at ha
  have ha0 : 0 ≤ algebraMap M N a := hp.le.trans ha
  have hgt (l : ℕ) : algebraMap M N a * u ^ l < e w := by
    calc
      _ ≤ algebraMap M N a * ((k : N) * w) ^ l :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hk _) ha0
      _ = algebraMap M N (a * (k : M)^l) * w^l := by
        rw [map_mul, map_pow, map_natCast, mul_pow, mul_assoc]
      _ < w * w^l := mul_lt_mul_of_pos_right (hlarge _) (pow_pos hw l)
      _ = w^(l+1) := (pow_succ' w l).symm
      _ < e w := he.growth (l+1) w (by
        have h := hlarge (↑(4 * (l+1)^2 : ℕ))
        rw [map_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h
        exact h)
  cases z with
  | ofNat l =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at ha
    have hle : e w ≤ algebraMap M N a :=
      (le_mul_of_one_le_left (he.pos w).le (one_le_pow₀ hu.le)).trans ha
    exact (show algebraMap M N a < e w by simpa using hgt 0).not_ge hle
  | negSucc l =>
    rw [zpow_negSucc, mul_comm, ← div_eq_mul_inv] at ha
    exact (hgt (l+1)).not_ge ((div_le_iff₀ (pow_pos hu0 _)).mp ha)

theorem power_zero {u : N} (hu : 1 < u) (hinf : ¬ Hull M u) (z : ℤ)
    (h : Hull M (u^z)) (h' : Hull M (u^z)⁻¹) : z = 0 := by
  have hle (k : ℤ) (hk : Hull M (u^k)) : k ≤ 0 := by
    by_contra! hp
    have hlow : u ≤ u^k := by
      simpa using zpow_le_zpow_right₀ hu.le (show (1 : ℤ) ≤ k by omega)
    obtain ⟨a, ha⟩ := hk
    apply hinf
    refine ⟨a, ?_⟩
    rw [abs_of_pos (zero_lt_one.trans hu)]
    exact hlow.trans ((le_abs_self _).trans ha)
  exact le_antisymm (hle _ h) (neg_nonpos.mp (hle (-z) (by rw [zpow_neg]; exact h')))

theorem independent_values (he : ExpLaws e) {u : N} (hu : 1 < u) (hu' : ¬ Hull M u)
    {x : ι → N} (hx : ∀ c : ι → ℤ, Hull M (lin x c) → ∀ i, c i = 0)
    (hscale : ∀ c : ι → ℤ, ¬ Hull M (lin x c) → ∃ k : ℕ, u ≤ (k : N) * |lin x c|)
    (c : Option ι → ℤ) (h : Hull M (u ^ c none * ∏ i, e (x i) ^ c (some i)))
    (h' : Hull M (u ^ c none * ∏ i, e (x i) ^ c (some i))⁻¹) : ∀ j, c j = 0 := by
  let b : ι → ℤ := fun i => c (some i)
  rw [← exp_lin he x b] at h h'
  have hw : Hull M (lin x b) := by
    by_contra hinf
    obtain ⟨k, hk⟩ := hscale b hinf
    rcases lt_trichotomy 0 (lin x b) with hw|hw|hw
    · rw [abs_of_pos hw] at hk
      exact large_product he hu hw hinf ⟨k, hk⟩ _ h
    · apply hinf
      rw [← hw]
      exact hull_zero M N
    · rw [abs_of_neg hw] at hk
      have hn : ¬ Hull M (-lin x b) := mt hull_neg.mp hinf
      apply large_product he hu (neg_pos.mpr hw) hn ⟨k, hk⟩ (-c none)
      rwa [he.inverse, zpow_neg, ← mul_inv]
  have hb := hx b hw
  have hz : lin x b = 0 := by simp [lin, Fintype.linearCombination_apply, hb]
  rw [hz, he.zero, mul_one] at h h'
  rintro (_|i)
  · exact power_zero hu hu' _ h h'
  · exact hb i

theorem extra_value (he : ExpLaws e) (K : IntermediateField M N)
    {z : N} (hz : z ∈ K) (hz' : ¬ Hull M z)
    {x : ι → N} (hx : ∀ i, x i ∈ K) (he' : ∀ i, e (x i) ∈ K)
    (hind : ∀ c : ι → ℤ, Hull M (lin x c) → ∀ i, c i = 0) :
    ∃ t : Option ι → N, (∀ j, t j ∈ K) ∧ (∀ j, t j ≠ 0) ∧
      ∀ c : Option ι → ℤ, Hull M (∏ j, t j ^ c j) →
        Hull M (∏ j, t j ^ c j)⁻¹ → ∀ j, c j = 0 := by
  obtain ⟨u, hmem, hu, hu', hscale⟩ := slow_element K hz hz' hx
  let t : Option ι → N := fun j => j.elim u (fun i => e (x i))
  refine ⟨t, ?_, ?_, ?_⟩
  · rintro (_|i)
    · exact hmem
    · exact he' i
  · rintro (_|i)
    · exact (zero_lt_one.trans hu).ne'
    · exact (he.pos _).ne'
  · intro c
    rw [Fintype.prod_option]
    exact independent_values he hu hu' hind hscale c

end TarskiDC.Rank
end
end
