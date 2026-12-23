import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Selberg
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.CuspBase
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.ZeroB
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Collapse
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Dispersion
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.CommonEnergy
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Angular
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Balanced
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.RightBound
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.HighRows
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.LeftGram
import Conjectures.Goldbach.DswStepRoughFourthMoment

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Selberg

noncomputable section
namespace FruitG1Affine.Cusp

variable {F : Type} [Field F]

lemma remove_factor {D N : F[X]} (hd : D ≠ 0) (hn : D ∣ N) (E : F[X]) :
    E ∣ N / D ↔ D * E ∣ N := by
  conv_rhs => rw [← EuclideanDomain.mul_div_cancel' hd hn]
  exact (mul_dvd_mul_iff_left hd).symm

lemma divide_left {D : F[X]} (hd : D ≠ 0) (x : F[X]) :
    D*x/D = x := by
  apply mul_left_cancel₀ hd
  exact EuclideanDomain.mul_div_cancel' hd (dvd_mul_right D x)

lemma chain_sum {N : F[X]} (hn : N.Monic) (w : F[X] → F[X] → ℂ) :
    (∑ D ∈ monicDivisors N, ∑ E ∈ monicDivisors (N/D), w D E) =
      ∑ R ∈ monicDivisors N, ∑ D ∈ monicDivisors R, w D (R/D) := by
  calc
    _ = ∑ D ∈ monicDivisors N, ∑ R ∈ (monicDivisors N).filter (fun R => D ∣ R),
        w D (R/D) := by
      refine sum_congr rfl fun D hd => ?_
      have hD := ((mem_monicDivisors_iff hn.ne_zero).mp hd).1
      obtain ⟨hM,he,_⟩ := div_monic_of_mem_monicDivisors hn hd
      refine sum_bij (fun E _ => D*E) ?_ ?_ ?_ ?_
      · intro E hE
        obtain ⟨h₁,h₂⟩ := (mem_monicDivisors_iff hM.ne_zero).mp hE
        exact mem_filter.mpr ⟨(mem_monicDivisors_iff hn.ne_zero).mpr
          ⟨hD.mul h₁,he ▸ mul_dvd_mul_left D h₂⟩, dvd_mul_right _ _⟩
      · exact fun _ _ _ _ heq => mul_left_cancel₀ hD.ne_zero heq
      · intro R hr
        obtain ⟨hm,hdiv⟩ := (mem_monicDivisors_iff hn.ne_zero).mp (mem_filter.mp hr).1
        have hDR := (mem_filter.mp hr).2
        obtain ⟨hR,heR,_⟩ := div_monic_of_mem_monicDivisors hm
          ((mem_monicDivisors_iff hm.ne_zero).mpr ⟨hD,hDR⟩)
        exact ⟨R/D,(mem_monicDivisors_iff hM.ne_zero).mpr ⟨hR,
          (remove_factor hD.ne_zero ((mem_monicDivisors_iff hn.ne_zero).mp hd).2 _).mpr
            (by rw [heR]; exact hdiv)⟩,heR⟩
      · intro E _
        rw [divide_left hD.ne_zero]
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun R hr => ?_
      rw [← sum_filter]
      congr 1
      obtain ⟨hm,hd⟩ := (mem_monicDivisors_iff hn.ne_zero).mp hr
      ext D
      rw [mem_filter,mem_monicDivisors_iff hn.ne_zero,mem_monicDivisors_iff hm.ne_zero]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hd⟩,h.2⟩⟩

variable [Fintype F] {ψ : AddChar F ℂ} {N : F[X]}

theorem expand_mod (hψ : ψ ≠ 1) (hn : N.Monic) (h a b : F[X]) :
    determinant ψ N h a b =
      ∑ R ∈ monicDivisors N, if R ∣ a ∧ R ∣ b then
        (Fintype.card F:ℂ)^R.natDegree *
          polyKloostermanSum ψ (N/R) h ((a/R)*(b/R)) else 0 := by
  have flip (x y z : F[X]) : determinant ψ N x y z = determinant ψ N y x z := by
    rw [determinant_expand hn hψ,determinant_expand hn hψ]
    refine sum_congr ?_ fun D _ => by rw [mul_comm (y/D)]
    ext
    simp only [mem_filter,and_comm]
  rw [flip h,determinant_swap,determinant_expand hn hψ,sum_filter]
  exact sum_congr rfl fun D _ => by rw [mul_comm (b/D)]

def stripped (ψ : AddChar F ℂ) (N h a b C : F[X]) : ℂ :=
  ∑ J ∈ monicDivisors N, if J ∣ C ∧ J ∣ b then
    (moebius F J:ℂ) * ((Fintype.card F:ℂ)^J.natDegree *
      determinant ψ (N/J) h (a*(b/J)) (C/J)) else 0

lemma strip_term (hψ : ψ ≠ 1) (hn : N.Monic) (h a b C J : F[X])
    (hj : J ∈ monicDivisors N) :
    (if J ∣ C ∧ J ∣ b then
      (moebius F J:ℂ) * ((Fintype.card F:ℂ)^J.natDegree *
        determinant ψ (N/J) h (a*(b/J)) (C/J)) else 0) =
    ∑ E ∈ monicDivisors (N/J),
      (if J ∣ b then (moebius F J:ℂ) else 0) *
        (if J*E ∣ a*b ∧ J*E ∣ C then
          (Fintype.card F:ℂ)^(J*E).natDegree *
          polyKloostermanSum ψ (N/(J*E)) h ((a*b/(J*E))*(C/(J*E))) else 0) := by
  have hJ := ((mem_monicDivisors_iff hn.ne_zero).mp hj).1
  obtain ⟨hN,hnj,_⟩ := div_monic_of_mem_monicDivisors hn hj
  by_cases hh : J ∣ C ∧ J ∣ b
  · rw [if_pos hh, expand_mod hψ hN,mul_sum,mul_sum]
    refine sum_congr rfl fun E hE => ?_
    have he := ((mem_monicDivisors_iff hN.ne_zero).mp hE).1
    have hb : a*b = J*(a*(b/J)) := by
      rw [mul_left_comm,EuclideanDomain.mul_div_cancel' hJ.ne_zero hh.2]
    have hdiv {X : F[X]} (hX : J ∣ X) (hY : J*E ∣ X) :
        X/J/E = X/(J*E) := by
      apply mul_left_cancel₀ (hJ.mul he).ne_zero
      rw [mul_assoc,EuclideanDomain.mul_div_cancel' he.ne_zero
        ((remove_factor hJ.ne_zero hX E).mpr hY),EuclideanDomain.mul_div_cancel' hJ.ne_zero hX,
        EuclideanDomain.mul_div_cancel' (hJ.mul he).ne_zero hY]
    have hJN := ((mem_monicDivisors_iff hn.ne_zero).mp hj).2
    have heq := hdiv hJN ((remove_factor hJ.ne_zero hJN E).mp
      ((mem_monicDivisors_iff hN.ne_zero).mp hE).2)
    rw [if_pos hh.2, show J*E ∣ a*b ↔ E ∣ a*(b/J) by
      conv_lhs => rw [hb]
      exact mul_dvd_mul_iff_left hJ.ne_zero,
      ← remove_factor hJ.ne_zero hh.1 E]
    split_ifs with ha
    · have h₁ : a*b/J = a*(b/J) := by
        conv_lhs => rw [hb,divide_left hJ.ne_zero]
      have h₂ := hdiv (dvd_mul_of_dvd_right hh.2 a)
        ((remove_factor hJ.ne_zero (dvd_mul_of_dvd_right hh.2 a) E).mp
          (by rw [h₁]; exact ha.1))
      rw [h₁] at h₂
      rw [heq,h₂,hdiv hh.1 ((remove_factor hJ.ne_zero hh.1 E).mp ha.2),
        hJ.natDegree_mul he,pow_add,mul_assoc]
    · simp
  · rw [if_neg hh]
    symm
    refine sum_eq_zero fun E _ => ?_
    split_ifs with hjb he
    · exact (hh ⟨(dvd_mul_right J E).trans he.2,hjb⟩).elim
    all_goals simp

lemma strip_eval (hψ : ψ ≠ 1) (hn : N.Monic) (h a b C : F[X]) :
    stripped ψ N h a b C =
      ∑ E ∈ monicDivisors N,
        if E ∣ a ∧ E ∣ C ∧ IsCoprime (b) E then
          (Fintype.card F:ℂ)^E.natDegree *
          polyKloostermanSum ψ (N/E) h ((a/E)*b*(C/E)) else 0 := by
  unfold stripped
  rw [sum_congr rfl (fun J hJ => strip_term hψ hn h a b C J hJ),
    chain_sum hn]
  refine sum_congr rfl fun E hE => ?_
  have he := ((mem_monicDivisors_iff hn.ne_zero).mp hE).1
  have hassoc (J : F[X]) (hj : J ∈ monicDivisors E) : J*(E/J) = E :=
    (div_monic_of_mem_monicDivisors he hj).2.1
  rw [sum_congr (g := fun J => (if J ∣ b then (moebius F J:ℂ) else 0) *
       (if E ∣ a*b ∧ E ∣ C then (Fintype.card F:ℂ)^E.natDegree *
        polyKloostermanSum ψ (N/E) h ((a*b/E)*(C/E)) else 0)) rfl (fun J hj => by rw [hassoc J hj]),
    ← sum_mul,← coprime_indicator_eq_sum_monicDivisors he]
  by_cases hc : IsCoprime b E
  · rw [if_pos hc,one_mul]
    have hd : E ∣ a*b ↔ E ∣ a :=
      ⟨hc.symm.dvd_of_dvd_mul_right,fun ha => dvd_mul_of_dvd_left ha _⟩
    simp only [hd,hc,and_true]
    split_ifs with ha
    · have hx : a*b/E = a/E*b := by
        apply mul_left_cancel₀ he.ne_zero
        rw [EuclideanDomain.mul_div_cancel' he.ne_zero (dvd_mul_of_dvd_left ha.1 b),
          ← mul_assoc,EuclideanDomain.mul_div_cancel' he.ne_zero ha.1]
      rw [hx]
    · rfl
  · simp [hc]

end FruitG1Affine.Cusp
end
end

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin CGU

noncomputable section
namespace FruitG1Affine.Cusp

variable {F : Type} [Field F] [Fintype F]

def pairing (ψ : AddChar F ℂ) (L h : F[X]) (d g : ℕ) {f : ℕ}
    (w : (Fin f → F) → ℂ) : ℂ :=
  ∑ s : F, ∑ y : Fin f → F,
    (Tc L h d (g+1) f (lastDigit g s) y : ℂ) * ψ s * w y

lemma paired_reindex (ψ : AddChar F ℂ) {L h : F[X]} (hl : L.Monic)
    (hh : h ≠ 0) (hcop : IsCoprime L h) {d f g k : ℕ}
    (heq : g+1+k+f+h.natDegree = 2*d) (w : (Fin f → F) → ℂ) :
    pairing ψ L h d g w =
      ∑ a : RightIndex h k, ∑ y : Fin f → F,
        (Nat.card (Sg L (rightMatrix h g k a)
          ((algebraMap F[X] (RatFunc F) h * algebraMap F[X] (RatFunc F) X ^ f * tt ^ d) •
            test f (-1) y)) : ℂ) * ψ a.1.1 * w y := by
  unfold pairing RightIndex
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  have hc (y : Fin f → F) :=
    cross_count L h hl hh hcop (g+1) f k d heq (lastDigit g s) y
  simp_rw [← hc, Nat.cast_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_comm

set_option maxHeartbeats 2000000 in
theorem paired_bound (ψ : AddChar F ℂ) {L h : F[X]} (hl : L.Monic)
    (hh : h ≠ 0) (hcop : IsCoprime L h) {d f g k : ℕ}
    (heq : g+1+k+f+h.natDegree = 2*d) (w : (Fin f → F) → ℂ) :
    ‖pairing ψ L h d g w‖^2 ≤ ‖rightGram ψ L h g k‖ * ‖leftGram L w‖ := by
  let μ : RatFunc F :=
    algebraMap F[X] (RatFunc F) h * algebraMap F[X] (RatFunc F) X ^ f * tt ^ d
  have hμ : μ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ef_rat_ne _ hh) (pow_ne_zero _ (ef_rat_ne _ X_ne_zero)))
      (pow_ne_zero _ ef_tt_ne)
  have h₁ (a : RightIndex h k) : (rightMatrix h g k a).det ≠ 0 := by
    rw [rightMatrix,Matrix.det_mul,Matrix.det_mul,ef_det_test,ef_det_WW]
    exact mul_ne_zero (ef_det_Bt h hh a.2) (mul_ne_zero (pow_ne_zero _ ef_tt_ne)
      (mul_ne_zero (ef_rat_ne _ (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hh)))
        (pow_ne_zero _ ef_tt_ne)))
  have h₂ (y : Fin f → F) : (μ • test f (-1) y).det ≠ 0 := by
    rw [Matrix.det_smul,ef_det_test]
    exact mul_ne_zero (pow_ne_zero _ hμ) (pow_ne_zero _ ef_tt_ne)
  have hcs := psd_cs L (rightMatrix h g k) (fun y => μ • test f (-1) y)
    h₁ h₂ (fun a => ψ (-a.1.1)) w
  have hp (x : F) : conj (ψ (-x)) = ψ x := by rw [AddChar.map_neg_eq_conj,Complex.conj_conj]
  simp only [hp,sg_smul _ _ _ μ hμ] at hcs
  rw [paired_reindex ψ hl hh hcop heq]
  exact hcs.trans (mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
    (abs_nonneg _) (norm_nonneg _))

end FruitG1Affine.Cusp
end
end

section
section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Selberg

noncomputable section
namespace FruitG1Affine.Cusp

variable {F : Type} [Field F] {D E N : F[X]}

lemma content_unit (hd : D.Monic) (he : E.Monic) {x : F[X]} :
    content (D*E) x = D ↔ D ∣ x ∧ IsCoprime (x/D) E := by
  constructor
  · intro hc
    obtain ⟨_,hdx,a,b,h⟩ := content_spec (hd.mul he) x
    rw [hc] at hdx h
    refine ⟨hdx,a,b,mul_left_cancel₀ hd.ne_zero ?_⟩
    rw [mul_add,mul_left_comm D a,EuclideanDomain.mul_div_cancel' hd.ne_zero hdx,
      mul_left_comm D b,mul_one]
    exact h.symm
  · rintro ⟨hdx,hcop⟩
    have ht := content_eq hd he hcop
    rwa [EuclideanDomain.mul_div_cancel' hd.ne_zero hdx] at ht

lemma factor_test (hd : D.Monic) (he : E.Monic) (a x C : F[X]) :
    (D ∣ a ∧ D ∣ x) ∧ E ∣ a/D ∧ E ∣ C ∧ IsCoprime (x/D) E ↔
      content (D*E) x = D ∧ D*E ∣ a ∧ D*E ∣ C*x := by
  rw [content_unit hd he]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩
    exact ⟨⟨h₂,h₅⟩,(remove_factor hd.ne_zero h₁ E).mp h₃,
      by rw [mul_comm C]; exact mul_dvd_mul h₂ h₄⟩
  · rintro ⟨⟨h₂,h₅⟩,ha,hb⟩
    have h₁ := (dvd_mul_right D E).trans ha
    refine ⟨⟨h₁,h₂⟩,(remove_factor hd.ne_zero h₁ E).mpr ha,?_,h₅⟩
    apply h₅.symm.dvd_of_dvd_mul_right
    apply (mul_dvd_mul_iff_left hd.ne_zero).mp
    rwa [mul_left_comm D C,EuclideanDomain.mul_div_cancel' hd.ne_zero h₂]

lemma div_twice (hd : D.Monic) (he : E.Monic) {a : F[X]} (ha : D*E ∣ a) :
    a/D/E = a/(D*E) := by
  have h₁ := (dvd_mul_right D E).trans ha
  apply mul_left_cancel₀ (hd.mul he).ne_zero
  rw [mul_assoc,EuclideanDomain.mul_div_cancel' he.ne_zero
    ((remove_factor hd.ne_zero h₁ E).mpr ha),
    EuclideanDomain.mul_div_cancel' hd.ne_zero h₁,
    EuclideanDomain.mul_div_cancel' (hd.mul he).ne_zero ha]

variable [Fintype F]

def expanded (ψ : AddChar F ℂ) (N h a b R : F[X]) : ℂ :=
  if R ∣ a ∧ R ∣ b then
    (Fintype.card F:ℂ)^R.natDegree *
      polyKloostermanSum ψ (N/R) h ((a/R)*(b/R)) else 0

lemma factor_term (ψ : AddChar F ℂ) (hn : D*E ∣ N) (hd : D.Monic) (he : E.Monic)
    (h a x C : F[X]) :
    (if D ∣ a ∧ D ∣ x then
      (Fintype.card F:ℂ)^D.natDegree *
        (if E ∣ a/D ∧ E ∣ C ∧ IsCoprime (x/D) E then
          (Fintype.card F:ℂ)^E.natDegree *
            polyKloostermanSum ψ (N/D/E) h ((a/D/E)*(x/D)*(C/E)) else 0)
     else 0) =
     if content (D*E) x = D then expanded ψ N h a (C*x) (D*E) else 0 := by
  rw [expanded,mul_ite,mul_zero,← ite_and,← ite_and]
  simp only [factor_test hd he a x C]
  split
  · rename_i hv
    obtain ⟨⟨_,hx⟩,_,hc,_⟩ := (factor_test hd he a x C).mpr hv
    have eq : C*x/(D*E) = (x/D)*(C/E) := by
      apply mul_left_cancel₀ (hd.mul he).ne_zero
      rw [EuclideanDomain.mul_div_cancel' (hd.mul he).ne_zero hv.2.2,
        mul_mul_mul_comm,EuclideanDomain.mul_div_cancel' hd.ne_zero hx,
        EuclideanDomain.mul_div_cancel' he.ne_zero hc,mul_comm]
    rw [div_twice hd he hn,div_twice hd he hv.2.1,eq,hd.natDegree_mul he,pow_add]
    simp only [mul_assoc]
  · rfl

theorem transfer (hN : N.Monic) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (h a x C : F[X]) :
    determinant ψ N h a (C*x) =
      ∑ D ∈ monicDivisors N, if D ∣ a ∧ D ∣ x then
        (Fintype.card F:ℂ)^D.natDegree * stripped ψ (N/D) h (a/D) (x/D) C else 0 := by
  let w (D E : F[X]) := if content (D*E) x = D then expanded ψ N h a (C*x) (D*E) else 0
  symm
  calc
    _ = ∑ D ∈ monicDivisors N, ∑ E ∈ monicDivisors (N/D), w D E := by
      refine sum_congr rfl fun D hD => ?_
      obtain ⟨hd,hdn⟩ := (mem_monicDivisors_iff hN.ne_zero).mp hD
      have hm := (div_monic_of_mem_monicDivisors hN hD).1
      have hs (p : Prop) [Decidable p] (f : F[X] → ℂ) :
          (if p then ∑ E ∈ monicDivisors (N/D), f E else 0) =
          ∑ E ∈ monicDivisors (N/D), if p then f E else 0 := by
        by_cases hh : p <;> simp [hh]
      rw [strip_eval hψ hm,mul_sum,hs]
      refine sum_congr rfl fun E hE => ?_
      obtain ⟨he,hen⟩ := (mem_monicDivisors_iff hm.ne_zero).mp hE
      exact factor_term ψ ((remove_factor hd.ne_zero hdn E).mp hen) hd he h a x C
    _ = _ := by
      rw [chain_sum hN,expand_mod hψ hN]
      refine sum_congr rfl fun R hR => ?_
      have hr := ((mem_monicDivisors_iff hN.ne_zero).mp hR).1
      rw [sum_eq_single_of_mem (content R x) (content_spec hr x).1]
      · unfold w
        rw [(div_monic_of_mem_monicDivisors hr (content_spec hr x).1).2.1,ite_eq_left rfl]
        rfl
      · intro D hd hne
        unfold w
        rw [(div_monic_of_mem_monicDivisors hr hd).2.1,ite_eq_right (Ne.symm hne)]

end FruitG1Affine.Cusp
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Dispersion FruitG1Affine.Selberg FruitG1Affine.Collapse

noncomputable section
namespace FruitG1Affine.Cusp

variable {F : Type} [Field F] [Fintype F] {N I Q W : F[X]} {b d t Y z : ℕ}

lemma split_degree (hn : N.Monic) (p : F[X] → Prop) [DecidablePred p]
    (ht : ∀ D, p D → D.natDegree < t) (f : F[X] → ℂ) :
    (∑ D ∈ monicDivisors N, if p D then f D else 0) =
      ∑ r ∈ range t, ∑ D : M F r, if p D.val ∧ D.val ∣ N then f D.val else 0 := by
  have hm : ∀ D ∈ (monicDivisors N).filter p, D.natDegree ∈ range t :=
    fun D hD => mem_range.mpr (ht D (mem_filter.mp hD).2)
  rw [← sum_filter,← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_filter]
  symm
  refine sum_bij (fun D _ => D.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro D hD
    have h := (mem_filter.mp hD).2
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨(mem_monicDivisors_iff hn.ne_zero).mpr ⟨D.property.1,h.2⟩,h.1⟩,D.property.2⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro D hD
    obtain ⟨ha,hb⟩ := mem_filter.mp hD
    obtain ⟨hc,hp⟩ := mem_filter.mp ha
    obtain ⟨hm',hd⟩ := (mem_monicDivisors_iff hn.ne_zero).mp hc
    exact ⟨⟨D,hm',hb⟩,mem_filter.mpr ⟨mem_univ _,hp,hd⟩,rfl⟩

lemma monic_multiple (hi : I.Monic) (ht : I.natDegree+t = d) (f : F[X] → ℂ) :
    (∑ U ∈ (univ : Finset (M F d)).filter (fun U => I ∣ U.val), f U.val) =
      ∑ u : M F t, f (I*u.val) := by
  let g : M F t → M F d := fun u => ⟨I*u.val,hi.mul u.property.1,
    by rw [hi.natDegree_mul u.property.1,u.property.2,ht]⟩
  symm
  refine sum_bij (fun u _ => g u) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun u _ => mem_filter.mpr ⟨mem_univ _,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Subtype.ext (mul_left_cancel₀ hi.ne_zero (congrArg Subtype.val he))
  · intro U hU
    obtain ⟨u,he⟩ := (mem_filter.mp hU).2
    have hm := hi.of_mul_monic_left (show (I*u).Monic by rw [← he]; exact U.property.1)
    have hd := U.property.2
    rw [he,hi.natDegree_mul hm] at hd
    exact ⟨⟨u,hm,by omega⟩,mem_univ _,Subtype.ext he.symm⟩

lemma frequency_multiple (hi : I.Monic) (ht : I.natDegree+t = b) (f : F[X] → ℂ) :
    (∑ ξ ∈ frequencies F b, if I ∣ ξ.val then f (ξ.val/I) else 0) =
      ∑ a ∈ frequencies F t, f a.val := by
  have hm (a : V F t) : I*a.val ∈ V F b := by
    rw [mem_degreeLT,degree_mul,degree_eq_natDegree hi.ne_zero,← ht,Nat.cast_add]
    exact WithBot.add_lt_add_left WithBot.coe_ne_bot (mem_degreeLT.mp a.property)
  rw [← sum_filter]
  symm
  refine sum_bij (fun a _ => (⟨I*a.val,hm a⟩ : V F b)) ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      mul_ne_zero hi.ne_zero (mem_filter.mp ha).2⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Subtype.ext (mul_left_cancel₀ hi.ne_zero (congrArg Subtype.val he))
  · intro ξ hξ
    obtain ⟨hx,hd⟩ := mem_filter.mp hξ
    have hn := (mem_filter.mp hx).2
    have hlt := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp ξ.property)
    have hdg := div_lt hn hd hi hlt
    have hq := div_ne hn hd hi
    exact ⟨⟨ξ.val/I,mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt hq).mp (by omega))⟩,
      mem_filter.mpr ⟨mem_univ _,hq⟩,Subtype.ext (EuclideanDomain.mul_div_cancel' hi.ne_zero hd)⟩
  · intro a _
    exact congrArg f (divide_left hi.ne_zero a.val).symm

def levelMod (Q W I : F[X]) : F[X] := Q * (W / content W I)

omit [Fintype F] in
lemma level_spec (hq : Q.Monic) (hw : W.Monic) (hi : I.Monic) :
    (levelMod Q W I).Monic ∧ Q ∣ levelMod Q W I ∧ levelMod Q W I ∣ Q*W := by
  have hs := (ZeroB.content_factors hw hi).1
  obtain ⟨hm,he,_⟩ := div_monic_of_mem_monicDivisors hw hs
  exact ⟨hq.mul hm,dvd_mul_right _ _,mul_dvd_mul_left Q ⟨_,by rw [mul_comm,he]⟩⟩

lemma modulus_multiple (hq : Q.Monic) (hw : W.Monic) (hi : I.Monic)
    (hc : IsCoprime I Q) (hy : I.natDegree ≤ Y)
    (hd : d+I.natDegree = Q.natDegree + W.natDegree + Y) (f : F[X] → ℂ) :
    (∑ U : M F Y, if I ∣ Q*W*U.val then f (Q*W*U.val/I) else 0) =
      ∑ N ∈ (univ : Finset (M F d)).filter (fun N => levelMod Q W I ∣ N.val),
        f N.val := by
  let I₀ := content W I
  let I₁ := I/I₀
  obtain ⟨h₀,h₁,he,_,hiff⟩ := ZeroB.content_factors hw hi
  have hm : I₀.Monic := ((mem_monicDivisors_iff hw.ne_zero).mp h₀).1
  have hm' : I₁.Monic := h₁
  have heq : I₀ * I₁ = I := he
  obtain ⟨hr,hw₀,_⟩ := div_monic_of_mem_monicDivisors hw h₀
  have hd₁ : I₀.natDegree + I₁.natDegree = I.natDegree := by
    rw [← hm.natDegree_mul hm',heq]
  have hd₂ : I₀.natDegree + (W/I₀).natDegree = W.natDegree := by
    rw [← hm.natDegree_mul hr,hw₀]
  have hl : (levelMod Q W I).natDegree + (Y-I₁.natDegree) = d := by
    change (Q*(W/I₀)).natDegree + _ = _
    rw [hq.natDegree_mul hr]
    change Q.natDegree + (W/I₀).natDegree + (Y-I₁.natDegree) = d
    omega
  have hs (U : M F Y) : I ∣ Q*W*U.val ↔ I₁ ∣ U.val := by
    rw [mul_assoc,mul_comm W]
    exact Iff.trans ⟨hc.dvd_of_dvd_mul_left,fun hv => dvd_mul_of_dvd_right hv Q⟩ (hiff _)
  simp_rw [hs]
  rw [← sum_filter,monic_multiple hm' (show I₁.natDegree+(Y-I₁.natDegree) = Y by omega)
    (fun u => f (Q*W*u/I)),monic_multiple (level_spec hq hw hi).1 hl]
  refine sum_congr rfl fun u _ => congrArg f ?_
  have ha : Q*W*(I₁*u.val) = I*(levelMod Q W I*u.val) := by
    change _ = I*(Q*(W/I₀)*u.val)
    calc
      _ = Q*(I₀*(W/I₀))*(I₁*u.val) := by rw [hw₀]
      _ = I₀*I₁*(Q*(W/I₀)*u.val) := by ring
      _ = _ := by rw [heq]
  rw [ha,divide_left hi.ne_zero]

lemma small_unit {h : F[X]} {p : M F z × M F z} (hp : p ∈ modPairs z h)
    (hi : I.Monic) (hz : I.natDegree < z) : IsCoprime I (p.1.val*p.2.val) := by
  have hc {P : M F z} (hP : P ∈ primes z h) : IsCoprime P.val I :=
    (mem_filter.mp hP).2.1.coprime_iff_not_dvd.mpr fun hd =>
      hz.not_ge (P.property.2.symm.trans_le (natDegree_le_of_dvd hd hi.ne_zero))
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  exact ((hc h₁).mul_left (hc h₂)).symm

end FruitG1Affine.Cusp
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Dispersion FruitG1Affine.Selberg FruitG1Affine.Collapse

noncomputable section
namespace FruitG1Affine.Cusp

variable {F : Type} [Field F] [Fintype F] {N : F[X]} {b k r s : ℕ}

def strata (F : Type) [Field F] [Fintype F] (b k : ℕ)
    (f : ∀ r s, M F s → M F r → ℂ) : ℂ :=
  ∑ r ∈ range b, ∑ s ∈ range (min (k+1) (b-r)), ∑ J : M F s, ∑ D : M F r, f r s J D

lemma strata_sum {α : Type} (S : Finset α) (f : α → ∀ r s, M F s → M F r → ℂ) :
    (∑ a ∈ S, strata F b k (f a)) = strata F b k fun r s J D => ∑ a ∈ S, f a r s J D := by
  unfold strata
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun J _ => sum_comm

lemma mul_strata (c : ℂ) (f : ∀ r s, M F s → M F r → ℂ) :
    c * strata F b k f = strata F b k fun r s J D => c * f r s J D := by
  simp only [strata,mul_sum]

def layerTerm (ψ : AddChar F ℂ) (N h a x C : F[X]) (J : M F s) (D : M F r) : ℂ :=
  if D.val ∣ a ∧ J.val ∣ C ∧ D.val*J.val ∣ x ∧ D.val*J.val ∣ N then
    (moebius F J.val:ℂ) * (Fintype.card F:ℂ)^(r+s) *
      determinant ψ (N/(D.val*J.val)) h (x/(D.val*J.val)*(a/D.val)) (C/J.val) else 0

lemma layer_single (hn : N.Monic) (ψ : AddChar F ℂ) (h a : F[X])
    (x : V F b) (hx : x.val ≠ 0) (C : M F k) (D : M F r) :
    (if (D.val ∣ a ∧ D.val ∣ x.val) ∧ D.val ∣ N then
        (Fintype.card F:ℂ)^D.val.natDegree * stripped ψ (N/D.val) h (a/D.val) (x.val/D.val) C.val
      else 0) =
      ∑ s ∈ range (min (k+1) (b-r)), ∑ J : M F s, layerTerm ψ N h a x.val C.val J D := by
  split
  · rename_i hs
    obtain ⟨⟨ha,hd⟩,hdn⟩ := hs
    have hm := (div_monic_of_mem_monicDivisors hn
      ((mem_monicDivisors_iff hn.ne_zero).mpr ⟨D.2.1,hdn⟩)).1
    have ht (J : F[X]) (hj : J ∣ C.val ∧ J ∣ x.val/D.val) :
        J.natDegree < min (k+1) (b-r) := by
      have hc := (natDegree_le_of_dvd hj.1 C.2.1.ne_zero).trans_eq C.2.2
      have hq := natDegree_le_of_dvd hj.2 (div_ne hx hd D.2.1)
      have hb := div_lt hx hd D.2.1 ((natDegree_lt_iff_degree_lt hx).mpr (mem_degreeLT.mp x.2))
      rw [D.2.2] at hb
      omega
    rw [stripped,split_degree hm _ ht,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun J _ => ?_
    rw [layerTerm,remove_factor D.2.1.ne_zero hd,remove_factor D.2.1.ne_zero hdn,
      mul_ite,mul_zero]
    simp only [ha,true_and,and_assoc]
    split
    · rename_i hs
      rw [div_twice D.2.1 J.2.1 hs.2.2,div_twice D.2.1 J.2.1 hs.2.1,
        D.2.2,J.2.2,mul_comm (a/D.val),pow_add]
      ring
    · rfl
  · rename_i hneg
    symm
    refine sum_eq_zero fun s _ => sum_eq_zero fun J _ => ?_
    exact ite_eq_right fun ha => hneg
      ⟨⟨ha.1,(dvd_mul_right _ _).trans ha.2.2.1⟩,(dvd_mul_right _ _).trans ha.2.2.2⟩

theorem transfer_layers (hn : N.Monic) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (h a : F[X])
    (x : V F b) (hx : x.val ≠ 0) (C : M F k) :
    determinant ψ N h a (C.val*x.val) =
      strata F b k fun _ _ J D => layerTerm ψ N h a x.val C.val J D := by
  have ht (D : F[X]) (hd : D ∣ a ∧ D ∣ x.val) : D.natDegree < b :=
    (natDegree_le_of_dvd hd.2 hx).trans_lt
      ((natDegree_lt_iff_degree_lt hx).mpr (mem_degreeLT.mp x.2))
  rw [transfer hn hψ,split_degree hn _ ht,strata]
  refine sum_congr rfl fun r _ => ?_
  simp_rw [layer_single hn ψ h a x hx C]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_comm

end FruitG1Affine.Cusp
end
end

section
section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine CGU
open FruitG1Affine.Selberg

noncomputable section
namespace FruitG1Affine.Cusp

variable {F : Type} [Field F]

def toShort (F : Type) [Field F] (d : ℕ) : (Fin d → F) ≃ V F d where
  toFun y := ⟨mkV d y,mkV_mem d y⟩
  invFun v := toV d v.val
  left_inv := toV_mkV d
  right_inv v := Subtype.ext (mkV_toV d _ v.property)

def toMonics (F : Type) [Field F] (d : ℕ) : (Fin d → F) ≃ M F d where
  toFun y := ⟨mkM d y,mkM_monic d y⟩
  invFun v := toV d v.val
  left_inv := toV_mkM d
  right_inv v := Subtype.ext (mkM_toV d _
    ((mem_M_iff_sub_X_pow_mem_V F).mp v.property))

lemma digits_mkV (N x : F[X]) {d : ℕ} (w : Fin d → F) :
    residueCoeff F N (mkV d w * x) = ∑ i : Fin d, w i * dig d N x i := by
  change (modByMonicHom N (mkV d w * x)).coeff _ = _
  rw [mkV,sum_mul,map_sum,finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← smul_eq_C_mul, map_smul,smul_eq_C_mul,coeff_C_mul]
  rfl

lemma head_char (ψ : AddChar F ℂ) {d : ℕ} {A : F[X]} (ha : A ∈ V F d)
    (N x : F[X]) : evalHead ψ A (dig d N x) = residueChar F ψ N (A*x) := by
  have hd := digits_mkV N x (toV d A)
  rw [mkV_toV d A ha] at hd
  exact congrArg ψ hd.symm

variable [Fintype F]

lemma short_orth {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {g : ℕ} (u : Fin g → F) :
    (∑ v : Fin g → F, ψ (∑ i : Fin g, v i * u i)) =
      if u = 0 then (Fintype.card F:ℂ)^g else 0 := by
  split_ifs with hu
  · subst u
    simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  let l : (Fin g → F) →+ F :=
    { toFun := fun v => ∑ j, v j * u j
      map_zero' := by simp
      map_add' := by intros; simp [add_mul,sum_add_distrib] }
  have hn : ψ.compAddMonoidHom l ≠ 1 := by
    obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp hψ
    refine AddChar.ne_one_iff.mpr ⟨Pi.single i (a / u i),?_⟩
    change ψ (∑ j : Fin g, (Pi.single i (a/u i) : Fin g → F) j * u j) ≠ 1
    rw [sum_eq_single i]
    · rwa [Pi.single_eq_same,div_mul_cancel₀ _ hi]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,zero_mul]
    · simp
  exact AddChar.sum_eq_zero_of_ne_one hn

omit [Fintype F] in
lemma digits_last (g : ℕ) (N x : F[X]) (s : F) :
    dig (g+1) N x = lastDigit g s ↔ dig g N x = 0 ∧ dig (g+1) N x (Fin.last g) = s := by
  constructor
  · intro hh
    refine ⟨?_, by rw [hh]; simp [lastDigit]⟩
    funext i
    change dig (g+1) N x i.castSucc = 0
    rw [hh,lastDigit,ite_eq_right (by simp [i.isLt.ne])]
  · rintro ⟨ha,hb⟩
    funext i
    by_cases hi : i.val = g
    · have he : i = Fin.last g := Fin.ext hi
      subst i
      simpa [lastDigit] using hb
    · rw [lastDigit,ite_eq_right hi]
      exact congrFun ha ⟨i.val, by omega⟩

lemma sum_head {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (g : ℕ) (N x : F[X]) :
    (∑ C : M F g, residueChar F ψ N (C.val*x)) =
      (Fintype.card F:ℂ)^g * ∑ s : F, if dig (g+1) N x = lastDigit g s then ψ s else 0 := by
  rw [← Equiv.sum_comp (toMonics F g)]
  change (∑ v : Fin g → F, residueChar F ψ N (mkM g v*x)) = _
  have hline (v : Fin g → F) :
      residueChar F ψ N (mkM g v*x) = ψ (dig (g+1) N x (Fin.last g)) *
        ψ (∑ i, v i * dig g N x i) := by
    rw [mkM,add_mul,residueChar_add,residueChar,residueChar,digits_mkV]
    rfl
  simp_rw [hline,digits_last]
  rw [← mul_sum,short_orth hψ]
  by_cases hu : dig g N x = 0
  · simp [hu,mul_comm]
  · simp [hu]

def entry (ψ : AddChar F ℂ) (L h : F[X]) (d g : ℕ) {f : ℕ}
    (w : (Fin f → F) → ℂ) : ℂ :=
  ∑ N ∈ (univ : Finset (M F d)).filter (fun N => L ∣ N.val),
    ∑ x : V F d, ∑ y : V F d, if N.val ∣ x.val*y.val-h then
      (∑ C : M F g, residueChar F ψ N.val (C.val*x.val)) * w (dig f N.val y.val) else 0

theorem entry_eq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (L h : F[X]) (d g : ℕ) {f : ℕ} (w : (Fin f → F) → ℂ) :
    entry ψ L h d g w =
      (Fintype.card F:ℂ)^g * ∑ s : F, ∑ y : Fin f → F,
        (Tc L h d (g+1) f (lastDigit g s) y : ℂ) * ψ s * w y := by
  have htc (s : F) :
      (∑ y : Fin f → F, (Tc L h d (g+1) f (lastDigit g s) y : ℂ) * ψ s * w y) =
      ψ s * ∑ N ∈ (univ : Finset (Fin d → F)).filter (fun N => L ∣ mkM d N),
        ∑ x : Fin d → F, ∑ y : Fin d → F,
          if mkM d N ∣ mkV d x * mkV d y - h ∧ dig (g+1) (mkM d N) (mkV d x) = lastDigit g s
          then w (dig f (mkM d N) (mkV d y)) else 0 := by
    rw [T_split,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [htc]
  simp only [mul_sum]
  rw [entry,sum_filter,← Equiv.sum_comp (toMonics F d)]
  simp only [sum_filter,mul_ite,mul_zero]
  rw [sum_comm (s := (univ : Finset F))]
  refine sum_congr rfl fun N _ => ?_
  change (if L ∣ mkM d N then ∑ x : V F d, ∑ y : V F d, if mkM d N ∣ x.val*y.val-h then
    (∑ C : M F g, residueChar F ψ (mkM d N) (C.val*x.val)) * w (dig f (mkM d N) y.val) else 0
    else 0) = _
  by_cases hl : L ∣ mkM d N
  · simp only [hl,ite_true]
    rw [← Equiv.sum_comp (toShort F d),sum_comm (s := (univ : Finset F))]
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (toShort F d),sum_comm (s := (univ : Finset F))]
    refine sum_congr rfl fun y _ => ?_
    simp only [show ∀ a, (toShort F d a).val = mkV d a from fun _ => rfl]
    rw [sum_head hψ]
    by_cases ha : mkM d N ∣ mkV d x * mkV d y - h
    · simp only [ha,ite_true,true_and,mul_sum,sum_mul]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    · simp [ha]
  · simp [hl]

end FruitG1Affine.Cusp
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine CGU
open FruitG1Affine.Dispersion FruitG1Affine.Selberg FruitG1Affine.Collapse

noncomputable section
namespace FruitG1Affine.Cusp

variable {F : Type} [Field F] [Fintype F] {H b f r z : ℕ}

def completeSum (ψ : AddChar F ℂ) (L h : F[X]) (d g : ℕ) (A : F[X]) : ℂ :=
  ∑ N ∈ (univ : Finset (M F d)).filter (fun N => L ∣ N.val),
    ∑ C : M F g, determinant ψ N.val h A C.val

lemma entry_wave (ψ : AddChar F ℂ) (L h : F[X]) (d g : ℕ) (c : ℂ) {A : F[X]}
    (ha : A ∈ V F f) :
    entry ψ L h d g (f := f) (fun y => c * evalHead ψ A y) = c * completeSum ψ L h d g A := by
  unfold entry completeSum
  rw [mul_sum]
  refine sum_congr rfl fun N _ => ?_
  unfold determinant
  rw [N.2.2,sum_comm (s := (univ : Finset (M F g))),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := (univ : Finset (M F g))),mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : N.val ∣ x.val*y.val-h
  · simp only [mul_comm y.val x.val,hx,ite_true,head_char ψ ha,residueChar_add,sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · simp [mul_comm y.val x.val,hx]

lemma entry_sum (ψ : AddChar F ℂ) (L h : F[X]) (d g : ℕ)
    {α : Type} (S : Finset α) (w : α → (Fin f → F) → ℂ) :
    entry ψ L h d g (fun y => ∑ a ∈ S, w a y) = ∑ a ∈ S, entry ψ L h d g (w a) := by
  unfold entry
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun N _ => ?_
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun y _ => ?_
  split <;> simp_all only [mul_sum,sum_const_zero]

omit [Fintype F] in
lemma short_product (P R : M F z) (D : M F r) {t t' : V F H}
    (hf : f + 2*r + 1 = z + H + b)
    (hd : D.val ∣ delta P.val R.val t.val t'.val)
    (x : V F (b-r)) (hx : x.val ≠ 0) :
    x.val * (delta P.val R.val t.val t'.val / D.val) ∈ V F f := by
  by_cases hn : delta P.val R.val t.val t'.val = 0
  · rw [hn,EuclideanDomain.zero_div,mul_zero]
    exact (V F f).zero_mem
  have ht := div_lt hn hd D.2.1 (det_degree (P := P) (R := R) (t,t') hn)
  have hq := div_ne hn hd D.2.1
  have hl := (natDegree_lt_iff_degree_lt hx).mpr (mem_degreeLT.mp x.2)
  rw [D.2.2] at ht
  rw [mem_degreeLT,← natDegree_lt_iff_degree_lt (mul_ne_zero hx hq),natDegree_mul hx hq]
  omega

def weightedSum (ψ : AddChar F ℂ) (L h : F[X]) (d g H b : ℕ)
    (P R : M F z) (D : M F r) : ℂ :=
  ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H,
    signs ψ t t' * (if D.val ∣ delta P.val R.val t.val t'.val then
      ∑ x ∈ frequencies F (b-r),
        completeSum ψ L h d g (x.val * (delta P.val R.val t.val t'.val/D.val))
      else 0)

lemma weighted_eq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (L h : F[X]) (d g : ℕ)
    (P R : M F z) (D : M F r) (hf : f + 2*r + 1 = z + H + b) :
    weightedSum ψ L h d g H b P R D =
      (Fintype.card F:ℂ)^g * pairing ψ L h d g (weight ψ P.val R.val D.val H b f) := by
  rw [pairing,← entry_eq hψ]
  have hw : weight ψ P.val R.val D.val H b f =
      fun y : Fin f → F => ∑ x ∈ frequencies F (b-r),
        ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H,
          if D.val ∣ delta P.val R.val t.val t'.val then
            signs ψ t t' * evalHead ψ (x.val * (delta P.val R.val t.val t'.val/D.val)) y
          else 0 := by
    funext y
    rw [weight,D.2.2]
  rw [hw]
  simp_rw [entry_sum]
  unfold weightedSum
  rw [sum_comm (s := frequencies F (b-r))]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm (s := frequencies F (b-r))]
  refine sum_congr rfl fun t' _ => ?_
  by_cases hd : D.val ∣ delta P.val R.val t.val t'.val
  · simp only [hd,ite_true,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    exact (entry_wave ψ L h d g (signs ψ t t') (short_product P R D hf hd x
      (mem_filter.mp hx).2)).symm
  · simp [hd,entry]

end FruitG1Affine.Cusp
end
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Dispersion FruitG1Affine.Selberg FruitG1Affine.Collapse

noncomputable section
namespace FruitG1Affine.Cusp

variable {F : Type} [Field F] [Fintype F] {d g t Y H z b k r s : ℕ}
  {Q W I h : F[X]} {ψ : AddChar F ℂ}

lemma sum_when {α : Type} (S : Finset α) (p : Prop) [Decidable p] (f : α → ℂ) :
    (∑ x ∈ S, if p then f x else 0) = if p then ∑ x ∈ S, f x else 0 := by
  by_cases hp : p <;> simp [hp]

lemma sum_scale (J : M F s) (hg : s+g = k) (f : F[X] → ℂ) :
    (∑ C : M F k, if J.val ∣ C.val then f (C.val/J.val) else 0) = ∑ c : M F g, f c.val := by
  rw [← sum_filter,monic_multiple J.2.1 (show J.val.natDegree+g = k by rw [J.2.2,hg])
    (fun x => f (x/J.val))]
  exact sum_congr rfl fun _ _ => congrArg f (divide_left J.2.1.ne_zero _)

lemma sum_triple (hq : Q.Monic) (hw : W.Monic) (hi : I.Monic)
    (hc : IsCoprime I Q) (hy : I.natDegree ≤ Y)
    (hd : d+I.natDegree = Q.natDegree + W.natDegree + Y)
    (ht : I.natDegree+t = b) (J : M F s) (hg : s+g = k)
    (f : F[X] → F[X] → F[X] → ℂ) :
    (∑ C : M F k, ∑ ξ ∈ frequencies F b, ∑ U : M F Y,
      if J.val ∣ C.val ∧ I ∣ ξ.val ∧ I ∣ Q*W*U.val then
        f (C.val/J.val) (ξ.val/I) (Q*W*U.val/I) else 0) =
      ∑ a ∈ frequencies F t,
        ∑ N ∈ (univ : Finset (M F d)).filter (fun N => levelMod Q W I ∣ N.val),
          ∑ c : M F g, f c.val a.val N.val := by
  simp only [ite_and,sum_when]
  rw [sum_scale J hg (fun C => ∑ ξ ∈ frequencies F b, if I ∣ ξ.val then
     ∑ U : M F Y, if I ∣ Q*W*U.val then f C (ξ.val/I) (Q*W*U.val/I) else 0 else 0)]
  rw [sum_comm]
  rw [← frequency_multiple hi ht (fun a =>
    ∑ N ∈ (univ : Finset (M F d)).filter (fun N => levelMod Q W I ∣ N.val),
      ∑ c : M F g, f c.val a N.val)]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_when]
  split
  · rw [sum_comm]
    simp only [sum_when]
    exact modulus_multiple hq hw hi hc hy hd (fun N => ∑ c : M F g, f c.val (ξ.val/I) N)
  · rfl

lemma layer_sum (ψ : AddChar F ℂ) (h a : F[X]) (hq : Q.Monic) (hw : W.Monic)
    (D : M F r) (J : M F s) (hc : IsCoprime (D.val*J.val) Q)
    (hy : r+s ≤ Y) (hd : d+(r+s) = Q.natDegree + W.natDegree + Y)
    (ht : r+s+t = b) (hg : s+g = k) :
    (∑ C : M F k, ∑ ξ ∈ frequencies F b, ∑ U : M F Y,
      layerTerm ψ (Q*W*U.val) h a ξ.val C.val J D) =
      (moebius F J.val:ℂ) * (Fintype.card F:ℂ)^(r+s) *
        (if D.val ∣ a then ∑ x ∈ frequencies F t,
          completeSum ψ (levelMod Q W (D.val*J.val)) h d g (x.val*(a/D.val)) else 0) := by
  by_cases ha : D.val ∣ a
  · have hi := D.2.1.mul J.2.1
    have he : (D.val*J.val).natDegree = r+s := by rw [D.2.1.natDegree_mul J.2.1,D.2.2,J.2.2]
    have eq := sum_triple (d := d) (t := t) (b := b) hq hw hi hc (he.trans_le hy)
      (by rw [he]; exact hd)
      (by rw [he]; exact ht) J hg
      (fun C x N => (moebius F J.val:ℂ) * (Fintype.card F:ℂ)^(r+s) *
        determinant ψ N h (x*(a/D.val)) C)
    simp only [layerTerm,ha,true_and,ite_true,completeSum,mul_sum]
    exact eq
  · simp [layerTerm,ha]

def component (ψ : AddChar F ℂ) (Y H b k : ℕ) (W h : F[X]) (p : M F z × M F z)
    (J : M F s) (D : M F r) : ℂ :=
  ∑ C : M F k, ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H,
    signs ψ t t' * ∑ ξ ∈ frequencies F b, ∑ U : M F Y,
      layerTerm ψ (p.1.val*p.2.val*W*U.val) h (delta p.1.val p.2.val t.val t'.val)
        ξ.val C.val J D

lemma component_eq (hψ : ψ ≠ 1) (hw : W.Monic)
    {p : M F z × M F z} (hp : p ∈ modPairs z h) (D : M F r) (J : M F s)
    (hz : b < z) (hy : z ≤ Y) (hr : r+s < b) (hs : s ≤ k)
    (hd : d+(r+s) = 2*z+W.natDegree+Y) {f : ℕ} (hf : f+2*r+1 = z+H+(b-s)) :
    component ψ Y H b k W h p J D =
      (moebius F J.val:ℂ) * (Fintype.card F:ℂ)^(r+k) *
        pairing ψ (levelMod (p.1.val*p.2.val) W (D.val*J.val)) h d (k-s)
          (weight ψ p.1.val p.2.val D.val H (b-s) f) := by
  have hi := D.2.1.mul J.2.1
  have hq := p.1.2.1.mul p.2.2.1
  have hc := small_unit hp hi (by rw [D.2.1.natDegree_mul J.2.1,D.2.2,J.2.2]; omega)
  have he : (p.1.val*p.2.val).natDegree = 2*z := by
    rw [p.1.2.1.natDegree_mul p.2.2.1,p.1.2.2,p.2.2.2,two_mul]
  have hsum (a : F[X]) := layer_sum (d := d) ψ h a hq hw D J hc
    (show r+s ≤ Y by omega) (by rw [he]; exact hd)
    (show r+s+(b-s-r) = b by omega) (show s+(k-s) = k by omega)
  let L := levelMod (p.1.val*p.2.val) W (D.val*J.val)
  calc
    _ = (moebius F J.val:ℂ) * (Fintype.card F:ℂ)^(r+s) *
        weightedSum ψ L h d (k-s) H (b-s) p.1 p.2 D := by
      rw [component,weightedSum,sum_comm,mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun t' _ => ?_
      rw [← mul_sum,hsum,mul_left_comm]
    _ = _ := by
      rw [weighted_eq hψ L h d (k-s) p.1 p.2 D hf,← mul_assoc, mul_assoc
        (moebius F J.val:ℂ),← pow_add,show r+s+(k-s) = r+k by omega]

end FruitG1Affine.Cusp
end
end
end

section
section
open scoped Polynomial
open Polynomial
open FruitG1Affine.Dispersion

namespace FruitG1Affine.Cusp

noncomputable section

structure Window (n z Y H V c w d u v : ℝ) : Prop where
  unit : 1 ≤ d
  fine : 10000000*d ≤ n
  floor : 2*n/5 + 90000*d ≤ u
  region : (u ≤ 3*n/7 + d ∧ n+3*u ≤ 5*v+8*d) ∨
    (3*n/7 ≤ u ∧ z ≤ 3*n/2-u-2*v+d)
  gap : u + 40000*d ≤ v
  top : v ≤ 19*n/40
  level : z+Y = n-v
  order : z ≤ Y
  column : V = n-u
  short : V ≤ c+d
  frequency : H = n-u-v+w
  low : n-2*u-5*d ≤ z
  cost : 0 ≤ w
  width : w ≤ d

namespace Window

variable {n z Y H V c w d u v b k : ℝ}

set_option maxHeartbeats 3000000 in
lemma lengths (h : Window n z Y H V c w d u v) :
    1+V ≤ 2*z+Y+w ∧ z+Y+w ≤ V ∧ H+10000*d ≤ z ∧ 0 < H ∧
    z < n ∧ w < z ∧ z+H < n := by
  obtain ⟨hu,hf,ha,hr,hg,ht,hl,ho,hv,_,hh,hz,hw,he⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 3000000 in
lemma diagonal (h : Window n z Y H V c w d u v)
    (hj : b+k+1+V = 2*z+Y+w) (hk : k = 0 ∨ z+H ≤ 2*b+1) :
    z+Y+(V+(k+1))+H+1000*d ≤ 2*z+Y+c := by
  obtain ⟨hu,hf,ha,hr,hg,ht,hl,ho,hv,hc,hh,hz,hw,he⟩ := h
  rcases hk with hk|hk <;> linarith

set_option maxHeartbeats 3000000 in
lemma zero (h : Window n z Y H V c w d u v) (hb : 0 ≤ b) :
    2*z+2*H+Y+w+1000*d ≤ b+2*z+Y+c := by
  obtain ⟨hu,hf,ha,hr,hg,ht,hl,ho,hv,hc,hh,hz,hw,he⟩ := h
  linarith

set_option maxHeartbeats 3000000 in
lemma margin (h : Window n z Y H V c w d u v)
    (hj : b+k+1+V = 2*z+Y+w) (hk : k = 0 ∨ z+H ≤ 2*b+1) (hn : 0 ≤ k) :
    max 0 (b-2*(z-H)) + max 0 ((n+1+3*k)/2-2*z) + 1000*d ≤
      2*Y+2*c-z-3*H-n := by
  obtain ⟨hu,hf,ha,hr,hg,ht,hl,ho,hv,hc,hh,hz,hw,he⟩ := h
  have hwide : 3*n+10000*d ≤ 2*u+5*v := by
    rcases hr with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> linarith
  have hcross : 5*u+7*z+10000*d ≤ n+7*v := by
    rcases hr with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> linarith
  have htop : 9*n+z+10000*d ≤ 5*u+17*v := by
    rcases hr with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> linarith
  have h₁ : 0+0+1000*d ≤ 2*Y+2*c-z-3*H-n := by linarith
  have h₂ : b-2*(z-H)+0+1000*d ≤ 2*Y+2*c-z-3*H-n := by linarith
  have h₃ : 0+((n+1+3*k)/2-2*z)+1000*d ≤ 2*Y+2*c-z-3*H-n := by
    rcases hk with hk|hk <;> linarith
  have h₄ : b-2*(z-H)+((n+1+3*k)/2-2*z)+1000*d ≤ 2*Y+2*c-z-3*H-n := by
    rcases hk with hk|hk <;> linarith
  rcases le_total (b-2*(z-H)) 0 with h|h
  · rw [max_eq_left h]
    rcases le_total ((n+1+3*k)/2-2*z) 0 with h'|h'
    · rw [max_eq_left h']; exact h₁
    · rw [max_eq_right h']; exact h₃
  · rw [max_eq_right h]
    rcases le_total ((n+1+3*k)/2-2*z) 0 with h'|h'
    · rw [max_eq_left h']; exact h₂
    · rw [max_eq_right h']; exact h₄

end Window

variable {F : Type} [Field F] {n z Y H c : ℕ} {W T h : F[X]} {u v η r : ℝ}

set_option maxHeartbeats 3000000 in
theorem of_cell (s : Cell n z Y H c W T h u v η r) (hd : 1 ≤ η*n)
    (he : η ≤ 1/10000000) (ha : 2/5+90000*η ≤ u)
    (hg : u+40000*η ≤ v) (ht : v ≤ 19/40) (hl : 1-2*u-5*η ≤ r)
    (hr : (u ≤ 3/7+η ∧ 1+3*u ≤ 5*v+8*η) ∨
      (3/7 ≤ u ∧ (z:ℝ) ≤ (3/2-u-2*v+η)*n)) :
    Window n z Y H (T.natDegree+c:ℕ) c W.natDegree (η*n) (u*n) (v*n) := by
  have hp := Nat.cast_nonneg n (α := ℝ)
  refine ⟨hd,?_,?_,?_,?_,?_,?_,by exact_mod_cast s.order,?_,?_,?_,?_,
    Nat.cast_nonneg _,s.width⟩
  · linarith only [mul_le_mul_of_nonneg_right he hp]
  · linarith only [mul_le_mul_of_nonneg_right ha hp]
  · rcases hr with ⟨hb,hs⟩|⟨hu,hz⟩
    · exact Or.inl ⟨by linarith only [mul_le_mul_of_nonneg_right hb hp],
        by linarith only [mul_le_mul_of_nonneg_right hs hp]⟩
    · exact Or.inr ⟨by linarith only [mul_le_mul_of_nonneg_right hu hp],by linarith only [hz]⟩
  · linarith only [mul_le_mul_of_nonneg_right hg hp]
  · linarith only [mul_le_mul_of_nonneg_right ht hp]
  · have hl' := s.two
    rw [Nat.cast_add] at hl'
    linarith only [hl']
  · linarith only [s.one]
  · rw [Nat.cast_add]
    linarith only [s.height]
  · linarith only [s.frequency]
  · linarith only [mul_le_mul_of_nonneg_right hl hp,s.low]

structure Lengths (n z Y H V w b k : ℕ) : Prop where
  order : z ≤ Y
  size : z ≤ n
  pos : 0 < H
  short : H < z
  height : w < z
  low : z+Y+w ≤ V
  dual : b+k+1+V = 2*z+Y+w
  width : 2*b ≤ z+H
  maximal : k = 0 ∨ z+H ≤ 2*b+1
  freq : b < z
  mult : k < z
  relation : z+Y+w+V = n+H

lemma choose_lengths (s : Cell n z Y H c W T h u v η r)
    (hw : Window n z Y H (T.natDegree+c:ℕ) c W.natDegree (η*n) (u*n) (v*n)) :
    ∃ b k, Lengths n z Y H (T.natDegree+c) W.natDegree b k := by
  obtain ⟨h₁,h₂,h₃,_,h₄,h₅,_⟩ := hw.lengths
  have hpos : 1+(T.natDegree+c) ≤ 2*z+Y+W.natDegree := by exact_mod_cast h₁
  have hlow : z+Y+W.natDegree ≤ T.natDegree+c := by exact_mod_cast h₂
  have hhz : H < z := by
    have hlt : (H:ℝ) < z := by linarith only [h₃,hw.unit]
    exact_mod_cast hlt
  let j := 2*z+Y+W.natDegree-(T.natDegree+c)
  let b := min (j-1) ((z+H)/2)
  let k := j-1-b
  refine ⟨b,k,s.order,by exact_mod_cast h₄.le,s.freq,hhz,by exact_mod_cast h₅,hlow,
    ?_,?_,?_,?_,?_,s.rel⟩ <;> dsimp only [k,b,j] <;> omega

end
end FruitG1Affine.Cusp
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Dispersion FruitG1Affine.Collapse

noncomputable section
namespace FruitG1Affine.Cusp

variable {F : Type} [Field F] [Fintype F]

def LeftBound (ψ : AddChar F ℂ) (n : ℕ) (e : ℝ) : Prop :=
  ∀ {z H b f r : ℕ}, z ≤ n → 0 < H → H < z → b < z → r < b →
    f+2*r+1 = z+H+b → 2*b ≤ z+H → ∀ (h : F[X])
    (L : M F z × M F z → M F r → F[X]),
    (∀ p ∈ modPairs z h, ∀ D, p.1.val*p.2.val ∣ L p D) →
    (∑ p ∈ modPairs z h, ∑ D : M F r,
      ‖leftGram (L p D) (weight ψ p.1.val p.2.val D.val H b f)‖) ≤
    (Fintype.card F:ℝ)^(((2*z+f+2*H+b-r+(b-2*(z-H)):ℕ):ℝ)+100*e)

def RightBound (ψ : AddChar F ℂ) (n : ℕ) (e : ℝ) : Prop :=
  ∀ (L h : F[X]) (g K : ℕ), L.Monic → h ≠ 0 → IsCoprime L h →
    h.natDegree + K = n+1 → g ≤ n+1 → 2*g+1 ≤ L.natDegree →
    ‖rightGram ψ L h g K‖ ≤ (Fintype.card F:ℝ)^
      ((n:ℝ)+1+max 0 (((n:ℝ)+1+3*g)/2-L.natDegree)+2*e)

lemma cauchy_two {α β : Type} (S : Finset α) (T : Finset β)
    (A : α → β → ℂ) (B : α → β → ℝ) {K : ℝ}
    (h : ∀ a ∈ S, ∀ b ∈ T, ‖A a b‖^2 ≤ K * B a b) :
    ‖∑ a ∈ S, ∑ b ∈ T, A a b‖^2 ≤
      (S.card:ℝ)*T.card*(K*∑ a ∈ S, ∑ b ∈ T, B a b) := by
  have hs := weighted_cauchy (S ×ˢ T) (fun _ => (1:ℂ)) (fun p => A p.1 p.2)
    (fun _ _ => le_of_eq norm_one)
  simp only [one_mul,sum_product,card_product,Nat.cast_mul] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [mul_sum]
  exact sum_le_sum fun a ha => sum_le_sum (h a ha)

variable {n z Y H b k r s d f K : ℕ} {e : ℝ} {h : F[X]} {ψ : AddChar F ℂ}

lemma pair_sum (hl : LeftBound ψ n e) (hr : RightBound ψ n e)
    (hz : z ≤ n) (ht : 0 < H) (hhz : H < z) (hb : b < z) (hw : 2*b ≤ z+H)
    (hrs : r+s < b) (hsk : s ≤ k) (hk : k < z)
    (hf : f+2*r+1 = z+H+(b-s)) (hh : h ≠ 0) (hd : h.natDegree+K = n+1)
    (heq : k-s+1+K+f+h.natDegree = 2*d)
    (L : M F z × M F z → M F r → F[X])
    (hs : ∀ p ∈ modPairs z h, ∀ D, (L p D).Monic ∧
      p.1.val*p.2.val ∣ L p D ∧ IsCoprime (L p D) h) :
    ‖∑ p ∈ modPairs z h, ∑ D : M F r,
      pairing ψ (L p D) h d (k-s) (weight ψ p.1.val p.2.val D.val H (b-s) f)‖^2 ≤
      (Fintype.card F:ℝ)^(2*z+r) *
        ((Fintype.card F:ℝ)^((n:ℝ)+1+max 0 (((n:ℝ)+1+3*k)/2-2*z)+2*e) *
        (Fintype.card F:ℝ)^(((2*z+f+2*H+(b-s)-r+(b-s-2*(z-H)):ℕ):ℝ)+100*e)) := by
  let R := (Fintype.card F:ℝ)^((n:ℝ)+1+max 0 (((n:ℝ)+1+3*k)/2-2*z)+2*e)
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hu (p : M F z × M F z) (hp : p ∈ modPairs z h) (D : M F r) :
      ‖rightGram ψ (L p D) h (k-s) K‖ ≤ R := by
    obtain ⟨hm,hdv,hc⟩ := hs p hp D
    have hdeg := natDegree_le_of_dvd hdv hm.ne_zero
    rw [p.1.2.1.natDegree_mul p.2.2.1,p.1.2.2,p.2.2.2] at hdeg
    refine (hr _ _ _ _ hm hh hc hd (by omega) (by omega)).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    refine add_le_add (add_le_add le_rfl ?_) le_rfl
    apply max_le_max le_rfl
    rw [Nat.cast_sub hsk]
    have h₂ : (z:ℝ)+z ≤ (L p D).natDegree := by exact_mod_cast hdeg
    linarith only [h₂,Nat.cast_nonneg s (α := ℝ)]
  have hv := hl (b := b-s) (r := r) (f := f) hz ht hhz (by omega)
    (by omega) hf (by omega) h L (fun p hp D => (hs p hp D).2.1)
  apply (cauchy_two _ _ _
    (fun p D => ‖leftGram (L p D) (weight ψ p.1.val p.2.val D.val H (b-s) f)‖)
    (K := R) (fun p hp D _ =>
      (paired_bound ψ (hs p hp D).1 hh (hs p hp D).2.2 heq _).trans
        (mul_le_mul_of_nonneg_right (hu p hp D) (norm_nonneg _)))).trans
  have hn : 0 ≤ R := by unfold R; positivity
  refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hv hn) (by positivity) (by positivity)
  rw [card_univ,card_M,Nat.cast_pow,pow_add]
  exact mul_le_mul_of_nonneg_right (modPairs_card z h) (by positivity)

lemma scaled_power {q : ℝ} (hq : 1 < q) (he : 1 ≤ e) (hz : H ≤ z)
    (hrs : r+s < b) (hf : f+2*r+1 = z+H+(b-s)) :
    (q^(r+k))^2 * (q^(2*z+r) *
        (q^((n:ℝ)+1+max 0 (((n:ℝ)+1+3*k)/2-2*z)+2*e) *
        q^(((2*z+f+2*H+(b-s)-r+(b-s-2*(z-H)):ℕ):ℝ)+100*e))) ≤
      (q^((5*(z:ℝ)+3*H+2*b+2*k+n+max 0 ((b:ℝ)-2*((z:ℝ)-H))+
        max 0 (((n:ℝ)+1+3*k)/2-2*z)+102*e)/2-s))^2 := by
  have hp := zero_lt_one.trans hq
  have ht : ((b-s-2*(z-H):ℕ):ℝ) ≤ max 0 ((b:ℝ)-2*((z:ℝ)-H)) := by
    rcases le_total (b-s) (2*(z-H)) with ht|ht
    · rw [Nat.sub_eq_zero_of_le ht,Nat.cast_zero]
      exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      rw [Nat.cast_sub ht,Nat.cast_sub (show s ≤ b by omega),Nat.cast_mul,
        Nat.cast_ofNat,Nat.cast_sub hz]
      linarith only [Nat.cast_nonneg s (α := ℝ)]
  have hf' : (f:ℝ)+2*r+1 = z+H+((b-s:ℕ):ℝ) := by exact_mod_cast hf
  rw [Nat.cast_sub (show s ≤ b by omega)] at hf'
  rw [← Real.rpow_natCast q (r+k),← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_natCast q (2*z+r),← Real.rpow_add hp,← Real.rpow_add hp,
    ← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  rw [Nat.cast_add (2*z+f+2*H+(b-s)-r),Nat.cast_sub (show r ≤ 2*z+f+2*H+(b-s) by omega)]
  push_cast
  rw [Nat.cast_sub (show s ≤ b by omega)]
  linarith only [hf',ht,he]

end FruitG1Affine.Cusp
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Dispersion FruitG1Affine.Selberg FruitG1Affine.Collapse
open Conjectures.Goldbach.DswProp26Analytic

namespace FruitG1Affine.Cusp

noncomputable section
variable {F : Type} [Field F] [Fintype F] {ψ : AddChar F ℂ}
  {Q W h Δ : F[X]} {Y H z B : ℕ}

private theorem zero_majorant (hψ : ψ ≠ 1) (hQ : Q.Monic) (hW : W.Monic)
    (hh : h ≠ 0) (hd : Δ ≠ 0) (hc : IsCoprime h Q) (ha : IsCoprime Δ Q) :
    ‖determinant ψ (Q*W) h Δ 0‖ ≤
      ∑ D ∈ monicDivisors h, ∑ E ∈ monicDivisors Δ,
        if D*E ∣ W then (Fintype.card F:ℝ)^(D*E).natDegree else 0 := by
  have hm := hQ.mul hW
  rw [determinant_swap,determinant_expand hm hψ]
  apply (norm_sum_le _ _).trans
  let S := (monicDivisors (Q*W)).filter fun D => D ∣ h ∧ D ∣ (0:F[X])
  refine le_trans (b := ∑ D ∈ S, ∑ E ∈ monicDivisors Δ,
    if D*E ∣ W then (Fintype.card F:ℝ)^(D*E).natDegree else 0) ?_ ?_
  · refine sum_le_sum fun D hD => ?_
    obtain ⟨hmD,hhD,_⟩ := mem_filter.mp hD
    have hdm := ((mem_monicDivisors_iff hm.ne_zero).mp hmD).1
    have hr := (div_monic_of_mem_monicDivisors hm hmD).1
    have he := (div_monic_of_mem_monicDivisors hm hmD).2.1
    let N : M F (Q*W/D).natDegree := ⟨_,hr,rfl⟩
    have hl : polyKloostermanSum ψ (Q*W/D) Δ 0 = ramanujanSum ψ N Δ := by
      unfold polyKloostermanSum ramanujanSum
      refine sum_congr rfl fun x _ => ?_
      rw [zero_mul,add_zero,mul_comm Δ]
    rw [EuclideanDomain.zero_div,zero_mul,hl,norm_mul,norm_pow,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (norm_ramanujanSum_le_sum_divisors ψ hψ N Δ)
      (by positivity : 0 ≤ (Fintype.card F:ℝ)^D.natDegree)).trans
    rw [mul_sum,← sum_filter]
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (show ((monicDivisors N.val).filter (fun E => E ∣ Δ)) ⊆
        (monicDivisors Δ).filter (fun E => D*E ∣ W) from ?_)
      (fun _ _ _ => by positivity)) ?_
    · intro E hE
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hE
      obtain ⟨hem,heN⟩ := (mem_monicDivisors_iff hr.ne_zero).mp h₁
      have hcop := (hc.of_isCoprime_of_dvd_left hhD).mul_left
        (ha.of_isCoprime_of_dvd_left h₂)
      refine mem_filter.mpr ⟨(mem_monicDivisors_iff hd).mpr ⟨hem,h₂⟩,
        hcop.dvd_of_dvd_mul_left ?_⟩
      have hde : D*E ∣ D*(Q*W/D) := mul_dvd_mul_left D heN
      rwa [he] at hde
    · refine sum_le_sum fun E hE => le_of_eq ?_
      have hem := ((mem_monicDivisors_iff hd).mp (mem_filter.mp hE).1).1
      rw [hdm.natDegree_mul hem,pow_add]
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro D hD
    obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hD
    exact (mem_monicDivisors_iff hh).mpr
      ⟨((mem_monicDivisors_iff hm.ne_zero).mp h₁).1,h₂⟩

theorem zero_line (hψ : ψ ≠ 1) (hQ : Q.Monic) (hW : W.Monic)
    (hh : h ≠ 0) (hd : Δ ≠ 0) (hc : IsCoprime h Q) (ha : IsCoprime Δ Q) (Y : ℕ) :
    ‖∑ U : M F Y, determinant ψ (Q*W*U.val) h Δ 0‖ ≤
      ((monicDivisors h).card:ℝ) * ((monicDivisors Δ).card:ℝ) *
        (Fintype.card F:ℝ)^(Y+W.natDegree) := by
  apply (norm_sum_le _ _).trans
  simp_rw [mul_assoc Q W,mul_comm W]
  apply (sum_le_sum (fun U _ => zero_majorant hψ hQ (U.2.1.mul hW) hh hd hc ha)).trans
  rw [sum_comm]
  have hb (D : F[X]) (hD : D ∈ monicDivisors h) :
      (∑ U : M F Y, ∑ E ∈ monicDivisors Δ,
        if D*E ∣ U.val*W then (Fintype.card F:ℝ)^(D*E).natDegree else 0) ≤
      ((monicDivisors Δ).card:ℝ) * (Fintype.card F:ℝ)^(Y+W.natDegree) := by
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun E he => ZeroB.weighted_multiples _ hW
      (((mem_monicDivisors_iff hh).mp hD).1.mul ((mem_monicDivisors_iff hd).mp he).1)
  apply (sum_le_sum hb).trans_eq
  rw [sum_const,nsmul_eq_mul,mul_assoc]

omit [Fintype F] in
lemma delta_short {P R : M F z} (hc : IsCoprime P.val R.val) (hz : H ≤ z)
    {t t' : V F H} (ht : t.val ≠ 0) :
    delta P.val R.val t.val t'.val ≠ 0 := by
  intro he
  have he' : det P.val R.val (t,t') = det P.val R.val ((0,0) : V F H × V F H) := by
    change delta P.val R.val t.val t'.val = _
    rw [he]
    simp [det,delta]
  have ht' := det_injective hc hz he'
  exact ht (by rw [show t = 0 from congrArg Prod.fst ht']; rfl)

def central (ψ : AddChar F ℂ) (z Y H : ℕ) (W h : F[X]) : ℂ :=
  ∑ p ∈ modPairs z h, ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H,
    signs ψ t t' * ∑ U : M F Y, determinant ψ (p.1.val*p.2.val*W*U.val)
      h (delta p.1.val p.2.val t.val t'.val) 0

variable {n : ℕ} {e : ℝ}

lemma divisors (bud : Budget F n e B) {A : F[X]} (ha : A ≠ 0) (hd : A.natDegree ≤ 20*n) :
    ((monicDivisors A).card:ℝ) ≤ (Fintype.card F:ℝ)^e :=
  (Nat.cast_le.mpr (bud.loss A ha hd)).trans bud.bound

lemma central_bound (hψ : ψ ≠ 1) (hw : W.Monic) (hh : h ≠ 0)
    (bud : Budget F n e B) (hd : h.natDegree ≤ n)
    (hz : z ≤ n) (ht : H ≤ z) (Y : ℕ) :
    ‖central ψ z Y H W h‖ ≤ (Fintype.card F:ℝ)^
      (2*(z:ℝ)+2*H+Y+W.natDegree+2*e) := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hc : ((frequencies F H).card:ℝ) ≤ q^H := by
    have h₀ := card_le_univ (frequencies F H)
    rw [card_V] at h₀
    unfold q
    exact_mod_cast h₀
  let K := q^e*q^e*q^(Y+W.natDegree)
  have hK : 0 ≤ K := by unfold K; positivity
  have hf (p : M F z × M F z) (hp : p ∈ modPairs z h) (t : V F H)
      (hx : t ∈ frequencies F H) (t' : V F H) (hy : t' ∈ frequencies F H) :
      ‖signs ψ t t' * ∑ U : M F Y, determinant ψ (p.1.val*p.2.val*W*U.val)
        h (delta p.1.val p.2.val t.val t'.val) 0‖ ≤ K := by
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
    have hn := delta_short (t := t) (t' := t') (coprime_modPairs hp) ht (mem_filter.mp hx).2
    have hu := delta_unit (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1 (coprime_modPairs hp)
      (ht.trans_eq p.1.2.2.symm) (ht.trans_eq p.2.2.2.symm) (t := t) (t' := t')
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have hl : (delta p.1.val p.2.val t.val t'.val).natDegree < H+z :=
      det_degree (P := p.1) (R := p.2) (t,t') hn
    rw [norm_mul,norm_signs,one_mul]
    refine (zero_line hψ (p.1.2.1.mul p.2.2.1) hw hh hn
      ((mem_filter.mp ha).2.2.mul_left (mem_filter.mp hb).2.2).symm hu Y).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (divisors bud hh (by omega))
      (divisors bud hn (by omega)) (by positivity) (by positivity)) (by positivity)
  unfold central
  refine (sum_tame _ _ (q^H*(q^H*K)) (fun p hp => ?_)).trans
    ((mul_le_mul_of_nonneg_right (modPairs_card z h) (by positivity)).trans_eq ?_)
  · refine (sum_tame _ _ (q^H*K) (fun t hx => ?_)).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))
    exact (sum_tame _ _ K (hf p hp t hx)).trans (mul_le_mul_of_nonneg_right hc hK)
  · change q^(2*z)*(q^H*(q^H*(q^e*q^e*q^(Y+W.natDegree)))) = q^_
    rw [← Real.rpow_natCast q (2*z),← Real.rpow_natCast q H,
      ← Real.rpow_natCast q (Y+W.natDegree)]
    simp only [← Real.rpow_add hq]
    congr 1
    push_cast
    ring

end
end FruitG1Affine.Cusp
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Dispersion FruitG1Affine.Selberg FruitG1Affine.Collapse

noncomputable section
namespace FruitG1Affine.Cusp

variable {F : Type} [Field F] [Fintype F] {Q W h : F[X]} {Y H z b k : ℕ}
    {ψ : AddChar F ℂ}

lemma with_zero (f : V F b → ℂ) :
    (∑ x : V F b, f x) = f 0 + ∑ x ∈ frequencies F b, f x := by
  have hf : frequencies F b = univ.erase 0 := by
    ext x
    simp only [frequencies,mem_filter,mem_univ,true_and,mem_erase,and_true]
    exact not_congr (show x.val = 0 ↔ x = 0 from
      ⟨fun he => Subtype.ext he,fun he => by rw [he]; rfl⟩)
  rw [hf,add_sum_erase _ _ (mem_univ _)]

lemma split_column (hψ : ψ ≠ 1) (hq : Q.Monic) (h a : F[X]) (b Y : ℕ) (C : M F k) :
    (∑ ξ : V F b, ∑ U : M F Y, determinant ψ (Q*U.val) h a (C.val*ξ.val)) =
      (∑ U : M F Y, determinant ψ (Q*U.val) h a 0) +
      strata F b k fun _ _ J D => ∑ ξ ∈ frequencies F b, ∑ U : M F Y,
        layerTerm ψ (Q*U.val) h a ξ.val C.val J D := by
  rw [with_zero]
  simp only [Submodule.coe_zero,mul_zero]
  congr 1
  rw [← strata_sum]
  refine sum_congr rfl fun ξ hξ => ?_
  rw [← strata_sum]
  exact sum_congr rfl fun U _ =>
    transfer_layers (hq.mul U.2.1) hψ h a ξ (mem_filter.mp hξ).2 C

def mainTerm (ψ : AddChar F ℂ) (z Y H b k : ℕ) (W h : F[X]) : ℂ :=
  ∑ r ∈ range b, ∑ s ∈ range (min (k+1) (b-r)), ∑ J : M F s,
    ∑ p ∈ modPairs z h, ∑ D : M F r, component ψ Y H b k W h p J D

theorem average_off (hψ : ψ ≠ 1) (hw : W.Monic) (z Y H b k : ℕ) (h : F[X]) :
    (∑ C : M F k, CommonEnergy.off ψ z Y H b W h C) =
      (Fintype.card F:ℂ)^k * central ψ z Y H W h + mainTerm ψ z Y H b k W h := by
  have hp (p : M F z × M F z) := (p.1.2.1.mul p.2.2.1).mul hw
  unfold CommonEnergy.off
  have expand (p : M F z × M F z) (a : F[X]) (C : M F k) :=
    split_column hψ (hp p) h a b Y C
  simp_rw [expand,mul_add,sum_add_distrib]
  rw [sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow]
  congr 1
  rw [sum_comm (s := (univ : Finset (M F k)))]
  simp_rw [mul_strata,strata_sum]
  unfold strata mainTerm
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun J _ => ?_
  rw [sum_comm]
  rfl

end FruitG1Affine.Cusp
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final Conjectures.Goldbach.DswProp26Analytic
open FruitG1Affine.Dispersion FruitG1Affine.Collapse

noncomputable section
namespace FruitG1Affine.Cusp

variable {F : Type} [Field F] [Fintype F] {n z Y H b k r s c V B : ℕ}
    {u v e : ℝ} {h W : F[X]} {ψ : AddChar F ℂ}

lemma cut_lengths (hlen : Lengths n z Y H V W.natDegree b k)
    (hrs : r+s < b) (hsk : s ≤ k) (hd : h.natDegree ≤ n) :
    ∃ d f K : ℕ, d+(r+s) = 2*z+W.natDegree+Y ∧ f+2*r+1 = z+H+(b-s) ∧
      h.natDegree+K = n+1 ∧ k-s+1+K+f+h.natDegree = 2*d := by
  obtain ⟨_,_,_,_,_,_,hj,hw,_,hb,_,ha⟩ := hlen
  refine ⟨2*z+W.natDegree+Y-(r+s),z+H+(b-s)-(2*r+1),n+1-h.natDegree,?_⟩
  omega

lemma level_modulus (hw : W.Monic) (hhw : IsCoprime h W)
    (p : M F z × M F z) (hp : p ∈ modPairs z h) (D : M F r) (J : M F s) :
    let L := levelMod (p.1.val*p.2.val) W (D.val*J.val)
    L.Monic ∧ p.1.val*p.2.val ∣ L ∧ IsCoprime L h := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
  have hc := ((mem_filter.mp ha).2.2.mul_left (mem_filter.mp hb).2.2).mul_left hhw.symm
  obtain ⟨hm,hd,hle⟩ := level_spec (p.1.2.1.mul p.2.2.1) hw (D.2.1.mul J.2.1)
  exact ⟨hm,hd,hc.of_isCoprime_of_dvd_left hle⟩

set_option maxHeartbeats 1500000 in
lemma fixed_J (hl : LeftBound ψ n e) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W)
    (hd : h.natDegree ≤ n) (hlen : Lengths n z Y H V W.natDegree b k)
    (hwin : Window n z Y H V c W.natDegree e u v)
    (hrs : r+s < b) (hsk : s ≤ k) (J : M F s) :
    ‖∑ p ∈ modPairs z h, ∑ D : M F r, component ψ Y H b k W h p J D‖ ≤
      (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-200*e-s) := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  obtain ⟨d,f,K,hd',hf,hK,heq⟩ := cut_lengths hlen hrs hsk hd
  let L (p : M F z × M F z) (D : M F r) := levelMod (p.1.val*p.2.val) W (D.val*J.val)
  have hp := pair_sum hl hr hlen.size hlen.pos hlen.short hlen.freq hlen.width hrs hsk
    hlen.mult hf hh hK heq L (fun p hp D => level_modulus hw hhw p hp D J)
  have hj : (b:ℝ)+k+1+V = 2*z+Y+W.natDegree := by exact_mod_cast hlen.dual
  have hk : (k:ℝ) = 0 ∨ (z:ℝ)+H ≤ 2*b+1 := by exact_mod_cast hlen.maximal
  have hmargin := hwin.margin hj hk (Nat.cast_nonneg _)
  rw [sum_congr rfl (fun p hp => sum_congr rfl
    (fun D _ => component_eq hψ hw hp D J hlen.freq hlen.order hrs hsk hd' hf))]
  simp only [← mul_sum]
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  have hm := mul_le_of_le_one_left (show 0 ≤ (Fintype.card F:ℝ)^(r+k) by positivity)
    (norm_moebius_le_one J.val)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hm 2) hp
    (sq_nonneg _) (by positivity)).trans ?_
  apply (scaled_power hq hwin.unit hlen.short.le hrs hf).trans
  apply pow_le_pow_left₀ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  linarith only [hmargin,hwin.unit]

lemma main_bound (hl : LeftBound ψ n e) (hr : RightBound ψ n e)
    (hψ : ψ ≠ 1) (hw : W.Monic) (hh : h ≠ 0) (hhw : IsCoprime h W)
    (hd : h.natDegree ≤ n) (hlen : Lengths n z Y H V W.natDegree b k)
    (hwin : Window n z Y H V c W.natDegree e u v) (bud : Budget F n e B) :
    ‖mainTerm ψ z Y H b k W h‖ ≤ (Fintype.card F:ℝ)^((b:ℝ)+k+2*z+Y+c-198*e) := by
  let q := (Fintype.card F:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let A := (b:ℝ)+k+2*z+Y+c-200*e
  have hsum (r : ℕ) (_ : r ∈ range b) (s : ℕ) (hs : s ∈ range (min (k+1) (b-r))) :
      ‖∑ J : M F s, ∑ p ∈ modPairs z h, ∑ D : M F r,
        component ψ Y H b k W h p J D‖ ≤ q^A := by
    have hlt := mem_range.mp hs
    refine (sum_monic _ _ (show 0 ≤ q^(A-s) by positivity) (fun J _ =>
      fixed_J hl hr hψ hw hh hhw hd hlen hwin (by omega) (by omega) J)).trans_eq ?_
    change q^s*q^(A-s) = q^A
    rw [← Real.rpow_natCast q s,← Real.rpow_add hq]
    congr 1
    ring
  have hb : (b:ℝ) ≤ q^e :=
    (Nat.cast_le.mpr (hlen.freq.le.trans hlen.size)).trans bud.count
  unfold mainTerm
  refine (sum_tame _ _ (q^e*q^A) (fun r hr => ?_)).trans ?_
  · refine (sum_tame _ _ _ (hsum r hr)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [card_range]
    exact (Nat.cast_le.mpr ((min_le_right _ _).trans (Nat.sub_le _ _))).trans hb
  · rw [card_range]
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hq,← Real.rpow_add hq]
    change q^_ = q^_
    congr 1
    unfold A
    ring

end FruitG1Affine.Cusp
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Filter FruitG1Affine.Dispersion FruitG1Affine.Collapse

noncomputable section
namespace FruitG1Affine.Cusp

set_option maxHeartbeats 1500000 in
lemma absorb {n z Y H V c w e u v b k q E D Z M : ℝ} (hw : Window n z Y H V c w e u v)
    (hj : b+k+1+V = 2*z+Y+w) (hk : k = 0 ∨ z+H ≤ 2*b+1) (hb : 0 ≤ b)
    (hq : 1 < q) (h₃ : 3 ≤ q^e) (hd : D ≤ q^e)
    (hz : Z ≤ q^(2*z+2*H+Y+w+2*e)) (hm : M ≤ q^(b+k+2*z+Y+c-198*e))
    (h : q^k*E ≤ q^k*(D*q^(z+Y+(V+(k+1))+H)) + (q^b)⁻¹ * (q^k*Z+M)) :
    E ≤ q^(2*z+Y+c-2*e) := by
  have hp := zero_lt_one.trans hq
  let t := k+2*z+Y+c-3*e
  have h₁ : q^k*(D*q^(z+Y+(V+(k+1))+H)) ≤ q^t := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
      (by positivity)).trans
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold t
    linarith only [hw.diagonal hj hk,hw.unit]
  have h₂ : (q^b)⁻¹*(q^k*Z) ≤ q^t := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by positivity))
      (by positivity)).trans
    rw [← Real.rpow_neg hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold t
    linarith only [hw.zero hb,hw.unit]
  have h₄ : (q^b)⁻¹*M ≤ q^t := by
    apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans
    rw [← Real.rpow_neg hp.le,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold t
    linarith only [hw.unit]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp k)
  apply h.trans
  rw [mul_add (q^b)⁻¹]
  apply (add_le_add h₁ (add_le_add h₂ h₄)).trans
  rw [show q^t+(q^t+q^t) = 3*q^t by ring]
  apply (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ q^t)).trans_eq
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  congr 1
  unfold t
  ring

variable {F : Type} [Field F] [Fintype F] {n z Y H b k c V B : ℕ}
    {u v e η r : ℝ} {h W T : F[X]} {ψ : AddChar F ℂ}

lemma averaged_energy (hψ : ψ ≠ 1) (hw : W.Monic) (hh : h ≠ 0)
    (hl : Lengths n z Y H V W.natDegree b k) :
    (Fintype.card F:ℝ)^k * energy ψ z Y H V W h ≤
      (Fintype.card F:ℝ)^k * (((monicDivisors h).card:ℝ) *
        (Fintype.card F:ℝ)^(z+Y+(V+(k+1))+H)) +
      ((Fintype.card F:ℝ)^b)⁻¹ *
        ((Fintype.card F:ℝ)^k * ‖central ψ z Y H W h‖ + ‖mainTerm ψ z Y H b k W h‖) := by
  have hd := hl.dual
  have hv := hl.low
  have hs := sum_le_sum (s := univ) (fun C (_ : C ∈ (univ : Finset (M F k))) =>
    CommonEnergy.energy_bound (v := V) (Y := Y) (g := k+1) (b := b) hw hh hψ hl.pos hl.short
      (by omega) hl.mult (by omega) (by omega) C)
  rw [sum_add_distrib,sum_const,sum_const,card_univ,card_M,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_pow,← mul_sum,← Complex.re_sum,average_off hψ hw] at hs
  apply hs.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Complex.re_le_norm _).trans
  apply (norm_add_le _ _).trans_eq
  rw [norm_mul,norm_pow,Complex.norm_natCast]

theorem energy_small (hψ : ψ ≠ 1) (hw : W.Monic) (hh : h ≠ 0)
    (hhw : IsCoprime h W) (hd : h.natDegree ≤ n)
    (hlen : Lengths n z Y H V W.natDegree b k)
    (hwin : Window n z Y H V c W.natDegree e u v) (bud : Budget F n e B)
    (hl : LeftBound ψ n e) (hr : RightBound ψ n e) :
    energy ψ z Y H V W h ≤ (Fintype.card F:ℝ)^(2*(z:ℝ)+Y+c-2*e) := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hj : (b:ℝ)+k+1+V = 2*z+Y+W.natDegree := by exact_mod_cast hlen.dual
  have hk : (k:ℝ) = 0 ∨ (z:ℝ)+H ≤ 2*b+1 := by exact_mod_cast hlen.maximal
  refine absorb hwin hj hk (Nat.cast_nonneg _) hq bud.constant
    (divisors bud hh (by omega)) (central_bound hψ hw hh bud hd hlen.size hlen.short.le Y)
    (main_bound hl hr hψ hw hh hhw hd hlen hwin bud) ?_
  simpa only [Real.rpow_natCast,← Nat.cast_one (R := ℝ),← Nat.cast_add]
    using averaged_energy hψ hw hh hlen

theorem amplitude_small (hψ : ψ ≠ 1) (s : Cell n z Y H c W T h u v η r)
    (hwin : Window n z Y H (T.natDegree+c:ℕ) c W.natDegree (η*n) (u*n) (v*n))
    (bud : Budget F n (η*n) B) (hl : LeftBound ψ n (η*n)) (hr : RightBound ψ n (η*n)) :
    ‖amplitude ψ z Y H c W T h‖ ≤
      (Fintype.card F:ℝ)^(-η*(n:ℝ)) * (Fintype.card F:ℝ)^(z+Y+c) := by
  obtain ⟨b,k,hlen⟩ := choose_lengths s hwin
  have he := energy_small hψ s.left s.shift s.unit s.degree hlen hwin bud hl hr
  have hp : 0 < (Fintype.card F:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_sq_le_sq _ (by positivity)
  apply (square_bound ψ z Y H c s.right (coprime_tails s hlen.height)).trans
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq
  rw [← Real.rpow_natCast _ (Y+c),← Real.rpow_natCast _ (z+Y+c),← Real.rpow_add hp,
    ← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le]
  congr 1
  push_cast
  ring

def Estimates (ψ : AddChar F ℂ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    LeftBound ψ n (η*n) ∧ RightBound ψ n (η*n)

theorem amplitude_bound {a b l t w : ℝ} (hψ : ψ ≠ 1) (hest : Estimates ψ)
    (hw : 0 < w) (he : w ≤ 1/10000000) (ha : 2/5 + 100000*w ≤ a)
    (ha' : a ≤ 3/7) (ht : t ≤ 19/40) (hb : b-a ≤ w) (hl : t-l ≤ w)
    (hs : 1 ≤ 5*t-3*a) (hg : 1/200 ≤ l-b) :
    AmplitudeBound ψ (1-2*b-w) a b l t := by
  refine ⟨w,hw,?_⟩
  filter_upwards [hest w hw,eventually_budget F hw] with n hh hd
  intro u v hu hu' hv z Y H c W T h s
  obtain ⟨B,bud⟩ := hd
  obtain ⟨hv,hv'⟩ := hv
  refine amplitude_small hψ s (of_cell s bud.unit he ?_ ?_ ?_ ?_ (.inl ⟨?_,?_⟩)) bud hh.1 hh.2
  all_goals linarith

end FruitG1Affine.Cusp
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin Filter
open FruitG1Affine.Collapse (eventually_budget)
open FruitG1Affine.Average FruitG1Affine.Dispersion FruitG1Affine.Reduction

namespace FruitG1Affine.Cusp

variable {F : Type} [Field F] [Fintype F] {ψ : AddChar F ℂ}
  {P : ℝ → ℝ → ℝ → ℝ → Prop} {ρ : ℝ}

theorem low (hψ : ψ ≠ 1) (he : Estimates ψ) (tr : MeanTransfer F P) (hρ : 0 < ρ) :
    LowFive P ρ := by
  let w := min (ρ/100000) (1/10000000)
  have hw : 0 < w := lt_min (by positivity) (by norm_num)
  have hf : w ≤ 1/10000000 := min_le_right _ _
  have hs : w ≤ ρ/100000 := min_le_left _ _
  refine ⟨w,hw,?_⟩
  intro a b l t ha ha' hab hal hbt hlt ht hb hl _ h5 hg
  have hr : 0 < 1-2*b-w := by linarith only [hbt,ht,hf]
  have hrg : 1-a-l < 1-2*b-w := by linarith only [hb,hg,hf]
  apply tr (by linarith only [ha,hρ]) hab hal hbt hlt ht hr (by linarith) (by linarith)
  exact mean_ready hψ (hbt.trans ht) ht (wave_ready hr (by linarith) hrg
    (amplitude_bound hψ he hw hf (by linarith only [ha,hs]) ha' ht hb hl h5 hg))

lemma shrink_exp {q η θ : ℝ} (hq : 1 < q) (h : η ≤ θ) (n c : ℕ) :
    q^(-θ*(n:ℝ)) * q^c ≤ q^(-η*(n:ℝ)) * q^c :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq.le
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg n))) (by positivity)

theorem high_amplitude {a b l e w : ℝ} (input : Balanced.Input)
    (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (hf : Estimates ψ) (hw : 0 < w) (hc : w ≤ 1/1000000000)
    (ha : 3/7 < a) (ht : e ≤ 19/40) (hb : b-a ≤ w) (he : e-l ≤ w)
    (h9 : 2*a+9*l ≤ 5) (hg : 1000000*w ≤ l-b) :
    AmplitudeBound ψ (1-2*b-w) a b l e := by
  let δ := 20*w
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/10000000 := by unfold δ; linarith
  obtain ⟨θ,hθ,hbal⟩ := Balanced.balanced_of input F ho ψ hψ hd (by linarith)
  let η := min (a-3/7) (min w θ)
  have hη : 0 < η := lt_min (sub_pos.mpr ha) (lt_min hw hθ)
  have hηa : η ≤ a-3/7 := min_le_left _ _
  have hηw : η ≤ w := (min_le_right _ _).trans (min_le_left _ _)
  have hηθ : η ≤ θ := (min_le_right _ _).trans (min_le_right _ _)
  have hηδ : η ≤ δ := by unfold δ; linarith
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  refine ⟨η,hη,?_⟩
  filter_upwards [hf δ hd,eventually_budget F hd,hbal] with n hE hD hB
  intro u v hau hub hv z Y H c W T h s
  obtain ⟨hvl,hve⟩ := hv
  obtain ⟨D,hD⟩ := hD
  have hu : 3/7 ≤ u := by linarith only [hau,hηa]
  have huv : u+40000*δ ≤ v := by unfold δ; linarith only [hub,hvl,hg,hw]
  have hvt := hve.le.trans ht
  have hlow : 1-2*u-δ ≤ 1-2*b-w := by unfold δ; linarith only [hau,hb,hηw,hw]
  have htop : 2*u+9*v ≤ 5+δ := by unfold δ; linarith only [hub,hve,hb,he,h9,hw]
  rcases le_or_gt (z:ℝ) ((3/2-u-2*v+δ)*n) with hz|hz
  · have ha' : 2/5 + 90000*δ ≤ u := by linarith only [hd',hu]
    have hw' := of_cell (s.shrink hηδ) hD.unit hd' ha' huv hvt
      (by linarith only [hlow,hd]) (.inr ⟨hu,hz⟩)
    exact (amplitude_small hψ (s.shrink hηδ) hw' hD hE.1 hE.2).trans
      (shrink_exp hq hηδ _ _)
  obtain ⟨hy,hz',hyl,hyh⟩ :=
    Collapse.balanced_window (s.shrink hηδ) hd hu (by linarith only [huv,hd]) htop hlow hz
  exact (hB u v _ z Y H c W T h (s.shrink hηθ) (by linarith only [hu])
    (by linarith only [huv,hd]) hvt hy hz' hyl hyh).trans (shrink_exp hq hηθ _ _)

theorem upper (input : Balanced.Input) (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (hf : Estimates ψ) : ∃ w : ℝ, 0 < w ∧ Collapse.Upper F w := by
  let p := (ringChar F:ℝ)
  have hp3 : 3 ≤ p := by unfold p; exact_mod_cast odd_char_lower F ho
  have hp : 0 < p := by linarith
  let w := 1/(1000000000*p)
  have hw : 0 < w := by unfold w; positivity
  have heq : 25000000*w*p = 1/40 := by unfold w; field_simp; ring
  have hc : w ≤ 1/1000000000 := by
    unfold w
    rw [div_le_iff₀ (by positivity : 0 < 1000000000*p)]
    linarith
  refine ⟨w,hw,?_⟩
  intro a b l e ha hab hal hbe hle ht hb he h9 hgap
  have hg : 25000000*w ≤ l-b := by
    apply le_of_mul_le_mul_right _ hp
    rw [heq,mul_comm (l-b)]
    exact hgap
  let r := 1-2*b-w
  have hr : 0 < r := by unfold r; linarith
  have hrg : 1-a-l < r := by unfold r; linarith only [hb,hg,hw]
  refine ⟨r,hr,by unfold r; linarith,by unfold r; linarith,?_⟩
  exact mean_ready hψ (hbe.trans ht) ht (wave_ready hr (by linarith) hrg
    (high_amplitude input ho hψ hf hw hc ha ht hb he h9 (by linarith only [hg,hw])))

end FruitG1Affine.Cusp
end
end

section
open scoped Classical Polynomial
open Polynomial Filter

namespace FruitG1Affine.RightBound

theorem bound {F : Type} [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (L h : F[X]) (g k : ℕ), L.Monic → h ≠ 0 →
      IsCoprime L h → h.natDegree + k = n → g ≤ n → 2*g+1 ≤ L.natDegree →
      ‖FruitG1Affine.Cusp.rightGram ψ L h g k‖ ≤ (Fintype.card F : ℝ) ^
        ((n:ℝ) + max 0 (((n:ℝ) + 3*g)/2 - L.natDegree) + ε*n) := by
  filter_upwards [estimate ho hψ hε] with n hn
  intro L h g k hl hh hc he hg hr
  obtain ⟨N,S,ex⟩ := HighRows.expansion ψ hl hh hc g k
  exact hn L h g k hl hh hc he hg hr N S ex

end FruitG1Affine.RightBound
end

section
open scoped Classical Polynomial
open Polynomial Finset Filter OddTwin
open FruitG1Affine.Collapse

namespace FruitG1Affine.Cusp

variable {F : Type} [Field F] [Fintype F] {ψ : AddChar F ℂ}

theorem estimates (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) : Estimates ψ := by
  have hq : 1 < (Fintype.card F:ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  intro η hη
  have hR := FruitG1Affine.RightBound.bound ho hψ hη
  filter_upwards [eventually_budget F hη,(tendsto_add_atTop_nat 1).eventually hR,
    eventually_ge_atTop (1:ℕ)] with n hb hr hn
  obtain ⟨B,bud⟩ := hb
  constructor
  · intro z H b f r hz hh hhz hb hr hf hw h L hL
    apply (FruitG1Affine.LeftGram.left_bound bud hz hh hhz hb hr hf hw hψ h L hL).trans
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    linarith only [bud.unit]
  · intro L h g K hl hh hc he hg hgl
    apply (hr L h g K hl hh hc he hg hgl).trans
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    rw [Nat.cast_add,Nat.cast_one]
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_left h₁ hη.le]

end FruitG1Affine.Cusp
end

section
open scoped Classical Polynomial
open Polynomial Filter OddTwin
open Conjectures.Goldbach.DswProp26Analytic

namespace FruitG1Affine

theorem upper_control (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F)) :
    ∃ w : ℝ, 0 < w ∧ Collapse.Upper F w := by
  obtain ⟨ψ,hψ⟩ := exists_nontrivial_addChar (F := F) (ringChar F)
  exact Cusp.upper Conjectures.Goldbach.DswStepRoughFourthMoment ho hψ (Cusp.estimates ho hψ)

end FruitG1Affine
end
