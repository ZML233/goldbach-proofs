import Conjectures.Goldbach.FctBalanced.Charge

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
-/
noncomputable section
namespace OrderTriple
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column

variable {E : Type} [Field E] [NumberField E] {k : Cover}

def ReadGP (k : Cover) (y : Fin 2 → E) (v : FinPlace E) (w r : ℝ) : Prop :=
  ∃ A : Flag, 0 ≤ w ∧ A.pivot y ≠ 0 ∧
    VBound v.resPrime.val (v.embedding (A.slope y)) 0 ∧
    ∀ F : Jets.Fontaine v.resPrime, PayGP F (v.embedding (A.slope y)) k w
      ((r + contactGP k v.resPrime/2)/lp v + Shape.square.penalty A*w)

def QuoteGP (k : Cover) (y : Fin 2 → E) (v : FinPlace E) (r : ℝ) : Prop :=
  ∃ w, ReadGP k y v w (RGP k*r-contactGP k v.resPrime/2)

lemma free_readGP (k : Cover) {y : Fin 2 → E} (hy : y 0 ≠ 0) :
    ∀ᶠ v : FinPlace E in cofinite, ReadGP k y v 0 (RGP k*0-contactGP k v.resPrime/2) := by
  let A := Shape.bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
  filter_upwards [ae_jet (A.slope y)] with v hv
  refine ⟨A,le_rfl,?_,hv.val,fun F => ?_⟩
  · simpa [A,Shape.bare,Flag.pivot,Flag.β] using hy
  rw [sub_add_cancel,mul_zero,zero_div,mul_zero,add_zero]
  have h := two_seg F hv.val.coe (deriv_val F hv) le_rfl (le_refl 0)
  exact .iso (h _ _) (one_seg F hv.val.coe _ _ _) (by simp [amount,two,one])

lemma ae_freeGP (k : Cover) {y : Fin 2 → E} (hy : y 0 ≠ 0) :
    ∀ᶠ v : FinPlace E in cofinite, QuoteGP k y v 0 := by
  filter_upwards [free_readGP k hy] with v hv
  exact ⟨0,hv⟩

end OrderTriple
end
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
def NeededGP (k : Cover) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ (y : Fin 2 → K), y 0 ≠ 0 → (∀ t : ℚ, y 1 ≠ t*y 0) → Quadratic.ReadyGP y →
    ∀ (f : FinPlace K → Flag) (w r : FinPlace K → ℝ) (T : ℝ),
      w.HasFiniteSupport → Total r T → (∀ v, AcceptGP k y v (w v) (r v) (f v)) →
      BalancedGP k f w → T ≤ RGP k * (ht .square y/2) + archGP k/2 + ε

def SufficesGP (k : Cover) :=
  ∀ ε : ℝ, 0 < ε → ∀ d : ℕ, ∃ M : ℕ, M.Prime ∧
    ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] {ζ : K},
      IsPrimitiveRoot ζ M → Module.finrank ℚ K ≤ d*M → NeededGP k K ε

def MarkBoundGP (k : Cover) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ (y : Fin 2 → K), y 0 ≠ 0 → (∀ t : ℚ, y 1 ≠ t*y 0) → Quadratic.ReadyGP y →
    ∀ (g : FinPlace K → ℝ) (G : ℝ), Total g G →
      (∀ v, QuoteGP k y v (g v)) → G ≤ ht .square y / 2 + (k.feeGP+ε)

end OrderTriple.Completion
end
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
lemma mark_boundGP (heps : 0 < ε) (h : NeededGP k K (RGP k*ε)) : MarkBoundGP k K ε := by
  intro y hy hir hq' g G hg hq
  have he (v : FinPlace K) : ∃ w, ReadGP k y v w (RGP k*g v-contactGP k v.resPrime/2) :=
    hq v
  have hh (v : FinPlace K) : ∃ w, ReadGP k y v w (RGP k*g v-contactGP k v.resPrime/2) ∧
      (ReadGP k y v 0 (RGP k*g v-contactGP k v.resPrime/2) → w = 0) := by
    by_cases h₀ : ReadGP k y v 0 (RGP k*g v-contactGP k v.resPrime/2)
    · exact ⟨0,h₀,fun _ => rfl⟩
    exact ⟨_,(he v).choose_spec,fun h' => (h₀ h').elim⟩
  choose w hw hw₀ using hh
  have hf : w.HasFiniteSupport := by
    refine eventually_cofinite.mp ?_
    filter_upwards [hg.eventually,free_readGP k hy] with v hv hz
    exact hw₀ v (by rwa [hv])
  let r := fun v => RGP k*g v-contactGP k v.resPrime/2
  have hr : Total r (RGP k * G - CGP k/2) := (hg.mul (RGP k)).sub ((total_contactGP K k).div 2)
  have hh' (v) : ∃ a, AcceptGP k y v (w v) (r v) a := hw v
  choose f hf' using hh'
  have hR := mass_posGP k
  have hb : RGP k * G - CGP k/2 ≤ RGP k * (ht .square y/2) + archGP k/2 + RGP k*ε := by
    by_cases ha : BalancedGP k f w
    · exact h y hy hir hq' f w r _ hf hr hf' ha
    exact (unbalancedGP hy hir hf hr hf' ha).trans (le_add_of_nonneg_right (by positivity))
  rw [← OrderTriple.fee_eqGP,← add_assoc,← sub_le_iff_le_add,← sub_le_iff_le_add',
    le_div_iff₀ (by positivity)]
  linarith only [hb]

end OrderTriple.Completion
end
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
variable {ι : Type} [Fintype ι]
lemma MarkBoundGP.sum (h : MarkBoundGP k K ε)
    {y : ι → Fin 2 → K} (hy : ∀ i, y i 0 ≠ 0 ∧ ∀ t : ℚ, y i 1 ≠ t*y i 0)
    (hw : ∀ i, Quadratic.ReadyGP (y i))
    {b : FinPlace K → ℝ} {B : ℝ} (hb : Total b B)
    (hh : ∀ v, ∃ d : ι → ℝ, (∀ i, QuoteGP k (y i) v (d i)) ∧ b v ≤ ∑ i, d i) :
    B ≤ ∑ i, (ht .square (y i)/2 + (k.feeGP+ε)) := by
  classical
  have h₁ (v : FinPlace K) : ∃ d : ι → ℝ, (∀ i, QuoteGP k (y i) v (d i)) ∧ b v ≤ ∑ i, d i ∧
      (b v = 0 → (∀ i, QuoteGP k (y i) v 0) → d = 0) := by
    by_cases hv : b v = 0 ∧ ∀ i, QuoteGP k (y i) v 0
    · exact ⟨0,hv.2,by simp [hv.1],by simp⟩
    obtain ⟨d,hd,he⟩ := hh v
    exact ⟨d,hd,he,fun hv₁ hv₂ => (hv ⟨hv₁,hv₂⟩).elim⟩
  choose d hd hsum hout using h₁
  have hzero (i) : ∀ᶠ v in cofinite, d v i = 0 := by
    filter_upwards [hb.eventually,eventually_all.mpr (fun j => ae_freeGP k (hy j).1)] with v hv hu
    rw [hout v hv hu]
    rfl
  have ht' (i) := total_wsum' (hzero i)
  exact (hb.le (Total.sum (fun i _ => ht' i)) hsum).trans
    (Finset.sum_le_sum fun i _ => h _ (hy i).1 (hy i).2 (hw i) _ _ (ht' i) (fun v => hd v i))

end OrderTriple.Completion
end
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

open Module
lemma realizationGP {S : Set Qbar} (h : S.Finite) (H : SufficesGP k) (he : 0 < ε) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (f : K →+* Qbar),
      S ⊆ Set.range f ∧ (IsTotallyComplex K → MarkBoundGP k K ε) := by
  have := h.to_subtype
  let P := FiniteGaloisIntermediateField.adjoin ℚ S
  let F := P.toIntermediateField
  have hF : IsGalois ℚ F := P.isGalois
  have hD : FiniteDimensional ℚ F := P.finiteDimensional
  obtain ⟨M,hM,hH⟩ := H (RGP k*ε) (mul_pos (mass_posGP k) he) (finrank ℚ F)
  have : NeZero M := ⟨hM.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar M
  let L := IntermediateField.adjoin ℚ {ζ}
  have hL : IsCyclotomicExtension {M} ℚ L :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hG : IsGalois ℚ L := IsCyclotomicExtension.isGalois {M} ℚ L
  have hd : finrank ℚ L ≤ M := by
    rw [IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat hM.pos)]
    exact Nat.totient_le _
  let E : IntermediateField ℚ Qbar := F ⊔ L
  have hE : NumberField E := NumberField.of_module_finite ℚ E
  have hf : F ≤ E := le_sup_left
  have hl : L ≤ E := le_sup_right
  have hz : ζ ∈ E := hl (IntermediateField.mem_adjoin_simple_self ℚ _)
  have heζ : IsPrimitiveRoot (⟨ζ,hz⟩ : E) M := hζ.of_map_of_injective E.val.injective
  refine ⟨E,inferInstance,hE,inferInstance,E.val.toRingHom,?_,?_⟩
  · exact fun x hx => ⟨⟨x,hf (FiniteGaloisIntermediateField.subset_adjoin ℚ S hx)⟩,rfl⟩
  intro htot
  exact mark_boundGP he (hH heζ ((F.finrank_sup_le L).trans (Nat.mul_le_mul_left _ hd)))

end OrderTriple.Completion
end
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : Cover} {ε : ℝ}
open OrderTriple.Graph OrderTriple.Press

def GoalGP (k : Cover) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ E : EndowmentGP K, E.cover = k → ∀ r : FinPlace K → ℝ,
    (∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v)) → r.HasFiniteSupport →
    2 * pressureGP E r ≤ archGP E.cover + ε

lemma neededGP (h : GoalGP k K ε) (he : 0 < ε) : NeededGP k K ε := by
  intro y h₀ hir hq f w r T hw hr hv hb
  let E : EndowmentGP K := ⟨k,y,h₀,hir,hq,f,w,fun v => (hv v).1,hw,hb⟩
  have hh := h E rfl r hv (eventually_cofinite.mp hr.eventually)
  change 2 * (wsum r - RGP k * (ht .square y / 2)) ≤ archGP k + ε at hh
  linarith only [hr.eq,he,hh]

end OrderTriple.Completion
end
