import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Common
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Normalize

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired

open OAI.NumberTheory.Transcendence.FieldDerivation

theorem xy_aeval :
    (MvPolynomial.aeval ![XX,YY] : B ℚ →ₐ[ℚ] K) = emb.toRatAlgHom := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [MvPolynomial.aeval_X]
  fin_cases i <;> rfl

theorem xy_ind : AlgebraicIndependent ℚ ![XX,YY] := by
  rw [algebraicIndependent_iff_injective_aeval, xy_aeval]
  exact IsFractionRing.injective (B ℚ) K

theorem xy_generate : IntermediateField.adjoin ℚ (Set.range ![XX,YY]) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨p,q,_,he⟩ := IsFractionRing.div_surjective (B ℚ) z
  apply (IntermediateField.mem_adjoin_range_iff ℚ ![XX,YY] z).mpr
  exact ⟨p,q,by rw [xy_aeval]; exact he.symm⟩

private theorem xy_top_comp :
    (⊤ : IntermediateField ℚ K).val ∘
       ![(⟨XX, by simp⟩ : (⊤ : IntermediateField ℚ K)), ⟨YY, by simp⟩] = ![XX,YY] := by
  funext i
  fin_cases i <;> rfl

theorem xy_top_independent : AlgebraicIndependent ℚ
    ![(⟨XX, by simp⟩ : (⊤ : IntermediateField ℚ K)), ⟨YY, by simp⟩] := by
  apply AlgebraicIndependent.of_comp (⊤ : IntermediateField ℚ K).val
  rw [xy_top_comp]
  exact xy_ind

theorem xy_top_generate : IntermediateField.adjoin ℚ (Set.range
    ![(⟨XX, by simp⟩ : (⊤ : IntermediateField ℚ K)), ⟨YY, by simp⟩]) = ⊤ := by
  apply IntermediateField.lift_injective (⊤ : IntermediateField ℚ K)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  exact (congrArg (fun p : Fin 2 → K => IntermediateField.adjoin ℚ (Set.range p))
    xy_top_comp).trans xy_generate

theorem standard_exists :
    ∃ D₀ D₁ : Derivation ℚ K K, Standard D₀ D₁ XX YY := by
  obtain ⟨D₀,h₀⟩ := derivation_of_independent xy_ind ![1,0]
  obtain ⟨D₁,h₁⟩ := derivation_of_independent xy_ind ![0,1]
  exact ⟨D₀,D₁,h₀ 0,h₀ 1,h₁ 0,h₁ 1⟩

theorem alg_two {w z : K} (h : AlgebraicIndependent ℚ ![w,z]) (x : K) :
    IsAlgebraic (IntermediateField.adjoin ℚ {w,z}) x := by
  have bt : IsTranscendenceBasis ℚ ![XX,YY] := by
    rw [xy_ind.isTranscendenceBasis_iff_isAlgebraic,
      ← IntermediateField.isAlgebraic_adjoin_iff_top, xy_generate]
    infer_instance
  have wt := h.isTranscendenceBasis_of_trdeg_le_of_finite bt.cardinalMk_eq_trdeg.ge
  have ha := wt.isAlgebraic
  have hr : Set.range ![w,z] = {w,z} := by simp [Matrix.range_cons, Set.pair_comm z w]
  rw [IntermediateField.isAlgebraic_adjoin_iff, ← hr]
  exact ha.isAlgebraic x

private theorem basis_ind_of_tr {w z : K} (hw : Transcendental ℚ w)
    (hz : Transcendental (IntermediateField.adjoin ℚ {w}) z) :
    AlgebraicIndependent ℚ ![w,z] := by
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image (1 : Fin 2)]
  have : Subsingleton {j : Fin 2 // j ≠ 1} := by
    constructor
    rintro ⟨a,ha⟩ ⟨b,hb⟩
    apply Subtype.ext
    change a = b
    omega
  constructor
  · exact (algebraicIndependent_singleton_iff (⟨0, by decide⟩ : {j : Fin 2 // j ≠ 1})).mpr hw
  · rw [show ({1}ᶜ : Set (Fin 2)) = {0} by ext i; fin_cases i <;> simp, Set.image_singleton,
        ← IntermediateField.transcendental_adjoin_iff]
    exact hz

private theorem basis_deriv (D : Derivation ℚ K K) (hx : D XX = 0) (hy : D YY = 1)
    (f : B ℚ) : D (emb f) = emb (MvPolynomial.pderiv 1 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h : emb (MvPolynomial.C a) = algebraMap ℚ K a := by
      exact emb.toRatAlgHom.commutes a
    rw [h, MvPolynomial.pderiv_C, map_zero, D.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, D.leibniz, hp, Derivation.leibniz, MvPolynomial.pderiv_X,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    fin_cases i <;> simp [← show XX = emb (MvPolynomial.X 0) from rfl,
      ← show YY = emb (MvPolynomial.X 1) from rfl,hx,hy]

theorem xf_ind {f : B ℚ} {d : ℕ} (hf : Normal f d) :
    AlgebraicIndependent ℚ ![XX,emb f] := by
  refine basis_ind_of_tr (xy_ind.transcendental 0) ?_
  obtain ⟨_,D,_,_,hx,hy⟩ := standard_exists
  intro ha
  apply fy_nonzero hf
  rw [← basis_deriv D hx hy]
  exact deriv_zero_of_isAlgebraic_adjoin ha (by simpa using hx)

private theorem basis_ratio_field (w : K) (hw : Transcendental ℚ w)
    (a b : ℚ) (hab : a ≠ b) :
    IntermediateField.adjoin ℚ {(w - a) / (w - b)} =
      IntermediateField.adjoin ℚ {w} := by
  let r : K := (w - a) / (w - b)
  have hb : w - b ≠ 0 := by
    intro h
    apply hw
    rw [sub_eq_zero.mp h]
    exact isAlgebraic_algebraMap b
  have hr : r - 1 ≠ 0 := by
    intro hr
    have h := (div_eq_iff hb).mp (show (w - a) / (w - b) = 1 from sub_eq_zero.mp hr)
    rw [one_mul] at h
    apply hab
    exact_mod_cast sub_right_injective h
  have hp : w = (r * b - a) / (r - 1) := by
    rw [eq_div_iff hr]
    have e : r * (w - b) = w - a := div_mul_cancel₀ _ hb
    linear_combination e
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have hm := IntermediateField.mem_adjoin_simple_self ℚ w
    exact div_mem (sub_mem hm (IntermediateField.algebraMap_mem _ a))
      (sub_mem hm (IntermediateField.algebraMap_mem _ b))
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have hm := IntermediateField.mem_adjoin_simple_self ℚ r
    change w ∈ IntermediateField.adjoin ℚ {r}
    rw [hp]
    exact div_mem (sub_mem (mul_mem hm (IntermediateField.algebraMap_mem _ b))
      (IntermediateField.algebraMap_mem _ a)) (sub_mem hm (one_mem _))

private theorem basis_ratio_tr (f : B ℚ) (hw : Transcendental ℚ (emb f))
    (a b : ℚ) (hab : a ≠ b) :
    Transcendental ℚ (ratio f a b) := by
  intro hr
  have he : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ {ratio f a b}) :=
    IntermediateField.isAlgebraic_adjoin_simple hr.isIntegral
  rw [ratio, basis_ratio_field (emb f) hw a b hab,
    IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic] at he
  exact hw (he _ (Set.mem_singleton _))

private theorem basis_eval_shift (f : B ℚ) (P : Polynomial ℚ) :
    f * Polynomial.aeval f P.divX + MvPolynomial.C (P.coeff 0) =
      Polynomial.aeval f P := by
  simpa only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq] using congrArg (Polynomial.aeval f) (Polynomial.X_mul_divX_add P)

private theorem basis_no_relation {f : B ℚ} {d : ℕ} (hf : Normal f d) (H : High f d)
    (P Q : Polynomial ℚ) (he : Polynomial.aeval f P * H.g = Polynomial.aeval f Q * H.h) :
    P = 0 := by
  have hd := hf.1
  have hdf := hf.2.1
  have fn : f ≠ 0 := by
    intro h
    rw [h, MvPolynomial.totalDegree_zero] at hdf
    omega
  induction hdP : P.natDegree using Nat.strong_induction_on generalizing P Q with
  | ind n ih =>
    rw [← basis_eval_shift f P, ← basis_eval_shift f Q] at he
    have hdv : f ∣ P.coeff 0 • H.g - Q.coeff 0 • H.h := by
      refine ⟨Polynomial.aeval f Q.divX * H.h - Polynomial.aeval f P.divX * H.g, ?_⟩
      rw [← MvPolynomial.C_mul', ← MvPolynomial.C_mul']
      linear_combination he
    have hz : P.coeff 0 • H.g - Q.coeff 0 • H.h = 0 := by
      by_contra hz
      have hl := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdv hz
      have hu := (MvPolynomial.totalDegree_sub _ _).trans
        (max_le ((MvPolynomial.totalDegree_smul_le (P.coeff 0) H.g).trans H.dg)
          ((MvPolynomial.totalDegree_smul_le (Q.coeff 0) H.h).trans H.dh))
      exact (not_le_of_gt (show d - 3 < f.totalDegree by omega)) (hl.trans hu)
    have h0 := H.li.eq_zero_of_pair (s := P.coeff 0) (t := -Q.coeff 0)
      (by rw [neg_smul, ← sub_eq_add_neg]; exact hz)
    have hp := h0.1
    have hq := neg_eq_zero.mp h0.2
    by_cases hn : P.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hn, hp, Polynomial.C_0]
    have hh : Polynomial.aeval f P.divX * H.g = Polynomial.aeval f Q.divX * H.h := by
      rw [hp, hq, map_zero, add_zero, add_zero, mul_assoc, mul_assoc] at he
      exact mul_left_cancel₀ fn he
    have hP := ih _ (show P.divX.natDegree < n by
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega) P.divX Q.divX hh rfl
    rw [← Polynomial.X_mul_divX_add P, hP, hp, Polynomial.C_0, mul_zero, add_zero]

theorem high_ind {f : B ℚ} {d : ℕ} (hf : Normal f d) (hc : RelClosed (emb f))
    (H : High f d) (a b : ℚ) (hab : a ≠ b) :
    AlgebraicIndependent ℚ ![ratio f a b,emb H.g / emb H.h] := by
  have ht : Transcendental ℚ (emb f) := (xf_ind hf).transcendental 1
  refine basis_ind_of_tr (basis_ratio_tr f ht a b hab) ?_
  intro ha
  rw [ratio, basis_ratio_field (emb f) ht a b hab] at ha
  obtain ⟨Q,P,he⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ _).mp (hc _ ha)
  have hi : Function.Injective emb := IsFractionRing.injective (B ℚ) K
  have hg : emb H.g ≠ 0 := fun e => H.li.ne_zero 0 (hi (e.trans (map_zero emb).symm))
  have hh : emb H.h ≠ 0 := fun e => H.li.ne_zero 1 (hi (e.trans (map_zero emb).symm))
  have hp : Polynomial.aeval (emb f) P ≠ 0 := by
    intro hp
    rw [hp, div_zero] at he
    exact div_ne_zero hg hh he
  have hP : P = 0 := by
    apply basis_no_relation hf H P Q
    apply hi
    rw [map_mul, map_mul]
    have eval (A : Polynomial ℚ) :
        emb (Polynomial.aeval f A) = Polynomial.aeval (emb f) A :=
      (Polynomial.aeval_algHom_apply emb.toRatAlgHom f A).symm
    rw [eval, eval, mul_comm]
    exact (div_eq_div_iff hh hp).mp he
  exact hp (by rw [hP, map_zero])

end Paired
