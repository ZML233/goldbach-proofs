import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SampledLogKernelBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CandidatePairSum
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeCoarseFeatures
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeLogMeasure
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeAdditionWindow
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointCoefficientMass
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointSplitAverage
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsequencePositiveGraph

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/GeometricWindowKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter

noncomputable def geometricWindowKernel (m B : ℕ) (t L U : ℝ) (S : Finset ℤ)
    (V : ℤ → Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ)
    (i j : Fin (channelFineCount m B)) : ℝ :=
  (B : ℝ)*∑ k ∈ S, if i ∈ geometricHistogramWindow m B t L U k ∧
    j ∈ geometricHistogramWindow m B t L U k then V k i j else 0

theorem geometricWindow_pair_distance {m B : ℕ} (hm : 0 < m) (hB : 1 ≤ B)
    {t L U : ℝ} {k : ℤ} {i j : Fin (channelFineCount m B)}
    (hi : i ∈ geometricHistogramWindow m B t L U k)
    (hj : j ∈ geometricHistogramWindow m B t L U k) :
    |channelLower (channelFineCount m B) i-channelLower (channelFineCount m B) j| ≤
      (U-L+1)/B := by
  have hBpos : 0 < B := by omega
  have hBr : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hmesh : (B : ℝ)*channelMesh (channelFineCount m B) ≤ 1 :=
    (channelMesh_scale_bound hm hBpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ B by exact_mod_cast hB) (by norm_num : (-(1/10 : ℝ)) ≤ 0))
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  have hwi := channel_width (channelFineCount m B) i
  have hwj := channel_width (channelFineCount m B) j
  have hilo := (div_le_iff₀ hBr).mp hi'.2
  have hihi := (le_div_iff₀ hBr).mp hi'.1
  have hjlo := (div_le_iff₀ hBr).mp hj'.2
  have hjhi := (le_div_iff₀ hBr).mp hj'.1
  apply abs_le.mpr
  constructor
  · have hh : channelLower (channelFineCount m B) j-
        channelLower (channelFineCount m B) i ≤ (U-L+1)/B := by
      apply (le_div_iff₀ hBr).mpr
      nlinarith
    linarith
  · apply (le_div_iff₀ hBr).mpr
    nlinarith

theorem geometricWindowKernel_bounds {m B : ℕ} (hm : 0 < m) (hB : 1 ≤ B)
    {t L U M : ℝ} (ht : 0 < t) (hLU : L ≤ U) (hM : 0 ≤ M)
    (S : Finset ℤ)
    (V : ℤ → Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ)
    (hV : ∀ k ∈ S, ∀ i j, |V k i j| ≤ M) :
    (∀ i j, |geometricWindowKernel m B t L U S V i j| ≤ (((1+U-L)/t+1)*M)*B) ∧
    (∀ i j, geometricWindowKernel m B t L U S V i j ≠ 0 →
      |channelLower (channelFineCount m B) i-channelLower (channelFineCount m B) j| ≤
        (U-L+1)/B) := by
  classical
  have hBpos : 0 < B := by omega
  have hBr : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hmesh : (B : ℝ)*channelMesh (channelFineCount m B) ≤ 1 :=
    (channelMesh_scale_bound hm hBpos).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ B by exact_mod_cast hB) (by norm_num : (-(1/10 : ℝ)) ≤ 0))
  constructor
  · intro i j
    let A := S.filter (fun k => i ∈ geometricHistogramWindow m B t L U k)
    have hcard : (A.card : ℝ) ≤ (1+U-L)/t+1 :=
      (histogramWindow_overlap hBr ht hLU (channelFineCount_pos hm hBpos) S i).trans
        (by gcongr)
    have hterm (k : ℤ) (hk : k ∈ S) :
        |(if i ∈ geometricHistogramWindow m B t L U k ∧
          j ∈ geometricHistogramWindow m B t L U k then V k i j else 0)| ≤
          if i ∈ geometricHistogramWindow m B t L U k then M else 0 := by
      by_cases hi : i ∈ geometricHistogramWindow m B t L U k
      · by_cases hj : j ∈ geometricHistogramWindow m B t L U k
        · simpa only [hi,hj,and_self,ite_true] using hV k hk i j
        · simpa [hi,hj] using hM
      · simp [hi]
    unfold geometricWindowKernel
    rw [abs_mul,abs_of_pos hBr]
    calc
      _ ≤ (B : ℝ)*∑ k ∈ S, |(if i ∈ geometricHistogramWindow m B t L U k ∧
          j ∈ geometricHistogramWindow m B t L U k then V k i j else 0)| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hBr.le
      _ ≤ (B : ℝ)*∑ k ∈ S, if i ∈ geometricHistogramWindow m B t L U k then M else 0 :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) hBr.le
      _ = (B : ℝ)*((A.card : ℝ)*M) := by rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ (B : ℝ)*(((1+U-L)/t+1)*M) := by gcongr
      _ = _ := by ring
  · intro i j hne
    have hs : (∑ k ∈ S, if i ∈ geometricHistogramWindow m B t L U k ∧
        j ∈ geometricHistogramWindow m B t L U k then V k i j else 0) ≠ 0 := by
      intro hs
      exact hne (by simp [geometricWindowKernel,hs])
    obtain ⟨k,_hk,hkv⟩ := exists_ne_zero_of_sum_ne_zero hs
    have hij : i ∈ geometricHistogramWindow m B t L U k ∧
        j ∈ geometricHistogramWindow m B t L U k := by
      by_contra h
      exact hkv (ite_eq_right h)
    exact geometricWindow_pair_distance hm hB hij.1 hij.2

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/DischargedCoefficientMinorArc.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter
open scoped Topology

theorem coefficient_minorArc_bounded_log {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
    ∀ (Y : ℕ) (X θ V : ℝ), 0 < Y →
      (B:ℝ)/2 ≤ Real.log Y → Real.log Y ≤ 3*(B:ℝ) →
      (B:ℝ)^12 ≤ X → X ≤ (Y:ℝ)*(B:ℝ)^2 → (Y:ℝ) ≤ V*X →
      ¬ InRationalArc θ ((B:ℝ)^12) ((B:ℝ)^13/X) →
      ‖coefficientAdditivePartialSum B Y θ‖ ≤
        C*(1+2*Real.pi*V)*Y*(B:ℝ)^(-1/2+ε) := by
  obtain ⟨C,hC,hminor⟩ := squarefree_minor_arc_sum_bound
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_nat_log_linear 80,coefficientScale_power (half_pos hε),
    eventually_nat_one_add_log_power (half_pos hε),eventually_ge_atTop 2]
    with B hlinear hscale hlog hB
  intro Y X θ V hY hYlo hYhi hX hXY hYV hnot
  have hB0 : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hX0 : 0 < X := (pow_pos hB0 12).trans_le hX
  have hY0 : (0:ℝ) < Y := by exact_mod_cast hY
  have hV : 0 ≤ V := by nlinarith
  have hfactor : 0 ≤ 1+2*Real.pi*V := by positivity
  have hraw := hminor (roughSquarefreeWeight (Nat.primesLE (auxiliaryCutoff B)) (1/2))
    (roughSquarefreeWeight_isMultiplicative _ _)
    (roughSquarefreeWeight_half_bounded _)
    (by intro n hn; simp [roughSquarefreeWeight,squarefreeWeight,hn])
    Y B X θ V hY hB hlinear hYlo hYhi hX hXY hYV hnot
  have hi : Ioc 0 Y = Icc 1 Y := by
    ext n
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [hi] at hraw
  rw [coefficientAdditivePartialSum_factor,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (coefficientScale_nonneg B)]
  calc
    _ ≤ coefficientScale B*(C*(1+2*Real.pi*V)*Y*(1+Real.log B)/(B:ℝ)) :=
      mul_le_mul_of_nonneg_left hraw (coefficientScale_nonneg B)
    _ ≤ (B:ℝ)^(1/2+ε/2)*(C*(1+2*Real.pi*V)*Y*(2*(B:ℝ)^(ε/2))/(B:ℝ)) := by
      apply mul_le_mul hscale
      · gcongr
      · positivity
      · positivity
    _ = _ := by
      have hp : (B:ℝ)^(1/2+ε/2)*(B:ℝ)^(ε/2)/(B:ℝ) = (B:ℝ)^(-1/2+ε) := by
        calc
          _ = (B:ℝ)^((1/2+ε/2)+(ε/2))/(B:ℝ) := by rw [←Real.rpow_add hB0]
          _ = (B:ℝ)^((1/2+ε/2)+(ε/2))/(B:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by
            rw [←Real.rpow_sub hB0]
            congr 1
            ring
      calc
        _ = 2*C*(1+2*Real.pi*V)*Y*((B:ℝ)^(1/2+ε/2)*(B:ℝ)^(ε/2)/(B:ℝ)) := by ring
        _ = _ := by rw [hp]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/EndpointCoefficientTest.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
noncomputable def endpointCoefficientTest (B b j q a : ℕ) : ℝ :=
  ∑ c ∈ Ico q (4*q), if a = b+j*c ∧ (a : ℝ) ≤ Real.exp ((16/5 : ℝ)*B)
    then coefficientWeight B c else 0

theorem endpointCoefficientTest_nonneg (B b j q a : ℕ) :
    0 ≤ endpointCoefficientTest B b j q a := by
  apply sum_nonneg
  intro c _
  split_ifs
  · exact coefficientWeight_nonneg B c
  · rfl

theorem endpointCoefficientTest_ge {B b j q a c : ℕ}
    (hc : c ∈ Ico q (4*q)) (ha : a = b+j*c)
    (hsize : (a : ℝ) ≤ Real.exp ((16/5 : ℝ)*B)) :
    coefficientWeight B c ≤ endpointCoefficientTest B b j q a := by
  classical
  calc
    _ = (if a = b+j*c ∧ (a : ℝ) ≤ Real.exp ((16/5 : ℝ)*B)
        then coefficientWeight B c else 0) := by rw [ite_eq_left ⟨ha,hsize⟩]
    _ ≤ _ := single_le_sum (f := fun d => if a = b+j*d ∧ (a : ℝ) ≤ Real.exp ((16/5 : ℝ)*B) then coefficientWeight B d else 0) (fun d _ => by split_ifs; exact coefficientWeight_nonneg B d; rfl) hc


theorem endpointCoefficientTest_mean (B b j q : ℕ) :
    (∑ A ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2 : ℝ)/p) A*
        endpointCoefficientTest B b j q (∏ p ∈ A, p)) =
      endpointCoefficientMass B b j q := by
  classical
  unfold endpointCoefficientTest endpointCoefficientMass
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases hs : (b+j*c : ℕ) ≤ Real.exp ((16/5 : ℝ)*B)
  · simp only [hs,ite_true]
    unfold primeProductMass
    rw [sum_mul]
    apply sum_congr rfl
    intro A _
    by_cases ha : (∏ p ∈ A, p) = b+j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_true]
    · simp only [ha,false_and,ite_false,mul_zero,zero_mul]
  · rw [ite_eq_right hs]
    apply sum_eq_zero
    intro A _
    by_cases ha : (∏ p ∈ A, p) = b+j*c
    · rw [ha]
      simp only [eq_self,true_and,hs,ite_false,mul_zero]
    · simp only [ha,false_and,ite_false,mul_zero]


theorem independent_endpoint_coefficient_average {B L : ℕ} {τ C : ℝ}
    (hB : 1 < B) (b j q : ℕ) :
    (∑ S ∈ (auxiliaryPrimes B).powerset,
      bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) S*
      ∑ A ∈ endpointSplits B L τ C S,
        regularCoefficientWeight B L τ C (∏ p ∈ A, p)*
          regularResidueWeight B L τ C (S \ A)*
            endpointCoefficientTest B b j q (∏ p ∈ A, p)) ≤
      (B : ℝ)*endpointCoefficientMass B b j q := by
  simpa only [endpointCoefficientTest_mean] using
    independent_endpoint_split_average (L := L) (τ := τ) (C := C) hB
      (fun A => endpointCoefficientTest B b j q (∏ p ∈ A, p))
      (fun A _ => endpointCoefficientTest_nonneg B b j q _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PrefixOmissionWindow.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem omitted_prefix_count (A X Q : Finset ℕ) (hadd : X \ A ⊆ Q) :
    (((A \ X) ∩ Q).card : ℝ)-(X \ A).card = (A ∩ Q).card-(X ∩ Q).card := by
  have he₁ : (A ∩ Q) \ (X ∩ Q) = (A \ X) ∩ Q := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have he₂ : (X ∩ Q) \ (A ∩ Q) = X \ A := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    constructor
    · tauto
    · intro h
      exact ⟨⟨h.1,hadd (mem_sdiff.mpr h)⟩,by tauto⟩
  have h₁ := card_sdiff_add_card_inter (A ∩ Q) (X ∩ Q)
  have h₂ := card_sdiff_add_card_inter (X ∩ Q) (A ∩ Q)
  rw [he₁] at h₁
  rw [he₂,inter_comm (X ∩ Q)] at h₂
  have hc₁ : (((A \ X) ∩ Q).card : ℝ)+((A ∩ Q) ∩ (X ∩ Q)).card = (A ∩ Q).card := by exact_mod_cast h₁
  have hc₂ : ((X \ A).card : ℝ)+((A ∩ Q) ∩ (X ∩ Q)).card = (X ∩ Q).card := by exact_mod_cast h₂
  linarith

theorem regular_omission_prefix_window {B L k : ℕ} {τ C : ℝ} {A U X : Finset ℕ}
    (hk : k ∈ Icc 1 L) (hA : RegularPrimeSet B L τ C A)
    (hX : X ∈ regularSmallAlternatives B L k τ C A U) :
    |(((A \ X) ∩ primePrefix B ((k : ℝ)/L) (A ∪ U)).card : ℝ)-
      (X \ A).card| ≤ 2*τ*auxiliaryLogLength B := by
  obtain ⟨hsub,hreg,hadd⟩ := mem_filter.mp hX
  have hsub' := mem_powerset.mp hsub
  let Q := primePrefix B ((k : ℝ)/L) (A ∪ U)
  have hAQ : A ∩ Q = primePrefix B ((k : ℝ)/L) A := by
    dsimp [Q]
    rw [← primePrefix_inter,inter_eq_left.mpr subset_union_left]
  have hXQ : X ∩ Q = primePrefix B ((k : ℝ)/L) X := by
    dsimp [Q]
    rw [← primePrefix_inter,inter_eq_left.mpr hsub']
  have hcut : X \ A ⊆ Q := hadd.trans (primePrefix_mono B _ (sdiff_subset.trans hsub'))
  have he := omitted_prefix_count A X Q hcut
  rw [hAQ,hXQ] at he
  have ha := hA.1 k hk
  have hx := hreg.1 k hk
  apply abs_le.mpr
  constructor <;> linarith [ha.1,ha.2,hx.1,hx.2]

theorem regular_omission_clipped_window {B L k : ℕ} {τ C : ℝ} {A U X : Finset ℕ}
    (hk : k ∈ Icc 1 L) (hτ : 0 ≤ τ) (hℓ : 0 < auxiliaryLogLength B)
    (hA : RegularPrimeSet B L τ C A) (hU : RegularPrimeSet B L τ C U)
    (hX : X ∈ regularSmallAlternatives B L k τ C A U) :
    |(((A \ X) ∩ primePrefix B ((k : ℝ)/L) (A ∪ U)).card : ℝ)/auxiliaryLogLength B-
      ((k : ℝ)/L)*clippedAdditionDensity B ((k : ℝ)/L) (X \ A)| ≤ 3*τ := by
  let g : ℝ := (k : ℝ)/L
  let Z := X \ A
  let q : ℝ := (((A \ X) ∩ primePrefix B g (A ∪ U)).card : ℝ)
  have hkpos : 0 < k := by have := (mem_Icc.mp hk).1; omega
  have hLpos : 0 < L := by have := (mem_Icc.mp hk).2; omega
  have hg : 0 < g := div_pos (by exact_mod_cast hkpos) (by exact_mod_cast hLpos)
  have hpre := regular_omission_prefix_window hk hA hX
  have h₁ : |q/auxiliaryLogLength B-(Z.card : ℝ)/auxiliaryLogLength B| ≤ 2*τ := by
    rw [← sub_div,abs_div,abs_of_pos hℓ]
    exact (div_le_iff₀ hℓ).mpr (by simpa [q,Z,g] using hpre)
  have hZU : Z ⊆ U := by
    intro p hp
    have hx := (mem_powerset.mp (mem_filter.mp hX).1) (mem_sdiff.mp hp).1
    exact (mem_union.mp hx).resolve_left (mem_sdiff.mp hp).2
  have hZpre := (mem_filter.mp hX).2.2
  have hZprefix : Z ⊆ primePrefix B g U := hZpre.trans (primePrefix_mono B g hZU)
  have hcount : (Z.card : ℝ) ≤ (g/2+τ)*auxiliaryLogLength B := by
    exact (show (Z.card : ℝ) ≤ (primePrefix B g U).card by exact_mod_cast card_le_card hZprefix).trans
      (hU.1 k hk).2
  have hcount' : (Z.card : ℝ)/auxiliaryLogLength B ≤ g/2+τ := (div_le_iff₀ hℓ).mpr hcount
  have h₂ : |(Z.card : ℝ)/auxiliaryLogLength B-g*clippedAdditionDensity B g Z| ≤ τ := by
    unfold clippedAdditionDensity
    by_cases hs : (Z.card : ℝ)/(g*auxiliaryLogLength B) ≤ 1/2
    · rw [min_eq_left hs]
      have he : g*((Z.card : ℝ)/(g*auxiliaryLogLength B)) = (Z.card : ℝ)/auxiliaryLogLength B := by
        field_simp
      rw [he,sub_self,abs_zero]
      exact hτ
    · rw [min_eq_right (le_of_not_ge hs)]
      have hlo : g/2 ≤ (Z.card : ℝ)/auxiliaryLogLength B := by
        have hh := (le_div_iff₀ (mul_pos hg hℓ)).mp (le_of_not_ge hs)
        exact (le_div_iff₀ hℓ).mpr (by nlinarith)
      apply abs_le.mpr
      constructor <;> linarith
  have htri := abs_sub_le (q/auxiliaryLogLength B) ((Z.card : ℝ)/auxiliaryLogLength B)
    (g*clippedAdditionDensity B g Z)
  exact htri.trans (by linarith)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/GraphCoefficientReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def graphTriplePair (i : GraphCoefficientTriple) : ℕ × ℕ :=
  (∏ p ∈ i.2.2, p, ∏ p ∈ i.1, p)

open Classical in
noncomputable def supportedGraphTriples (B T : ℕ) (j : ℤ) : Finset GraphCoefficientTriple :=
  (arithmeticGraphTriples B T).filter (fun i => graphTripleLag i = j ∧
    (∏ p ∈ i.2.1, p, ∏ p ∈ i.1, p) ∈ amplificationCoefficientPairs B T ∧
    graphTriplePair i ∈ amplificationCoefficientPairs B T)

theorem graphTriple_subsets {B T : ℕ} {i : GraphCoefficientTriple}
    (hi : i ∈ arithmeticGraphTriples B T) :
    i.1 ⊆ auxiliaryPrimes B ∧ i.2.1 ⊆ auxiliaryPrimes B ∧ i.2.2 ⊆ auxiliaryPrimes B := by
  classical
  have h := mem_product.mp (mem_filter.mp hi).1
  exact ⟨mem_powerset.mp h.1, mem_powerset.mp (mem_product.mp h.2).1,
    mem_powerset.mp (mem_product.mp h.2).2⟩

theorem graphTriple_positive_relation {B T j : ℕ} {i : GraphCoefficientTriple}
    (hi : i ∈ supportedGraphTriples B T (j : ℤ)) :
    (∏ p ∈ i.2.1, p) = (∏ p ∈ i.2.2, p)+j*(∏ p ∈ i.1, p) := by
  classical
  have h := (mem_filter.mp (mem_filter.mp hi).1).2.2.2.2.1
  change ((∏ p ∈ i.2.1, p : ℕ) : ℤ)-(∏ p ∈ i.2.2, p : ℕ) =
    graphTripleLag i*(∏ p ∈ i.1, p : ℕ) at h
  rw [(mem_filter.mp hi).2.1] at h
  have h' : ((∏ p ∈ i.2.1, p : ℕ) : ℤ) =
      (∏ p ∈ i.2.2, p : ℕ)+(j : ℤ)*(∏ p ∈ i.1, p : ℕ) := by linarith
  exact_mod_cast h'

theorem graphTriplePair_injective {B T : ℕ} (j : ℤ) :
    Set.InjOn graphTriplePair (supportedGraphTriples B T j : Set GraphCoefficientTriple) := by
  classical
  intro i hi k hk hik
  have hi' := (mem_filter.mp hi).1
  have hk' := (mem_filter.mp hk).1
  have his := graphTriple_subsets hi'
  have hks := graphTriple_subsets hk'
  have hD : (∏ p ∈ i.1, p) = ∏ p ∈ k.1, p := congrArg Prod.snd hik
  have hE : (∏ p ∈ i.2.2, p) = ∏ p ∈ k.2.2, p := congrArg Prod.fst hik
  have hei := (mem_filter.mp hi').2.2.2.2.1
  have hek := (mem_filter.mp hk').2.2.2.2.1
  change ((∏ p ∈ i.2.1, p : ℕ) : ℤ)-(∏ p ∈ i.2.2, p : ℕ) =
    graphTripleLag i*(∏ p ∈ i.1, p : ℕ) at hei
  change ((∏ p ∈ k.2.1, p : ℕ) : ℤ)-(∏ p ∈ k.2.2, p : ℕ) =
    graphTripleLag k*(∏ p ∈ k.1, p : ℕ) at hek
  rw [(mem_filter.mp hi).2.1, hD, hE] at hei
  rw [(mem_filter.mp hk).2.1] at hek
  have hA : (∏ p ∈ i.2.1, p) = ∏ p ∈ k.2.1, p := by
    have h : ((∏ p ∈ i.2.1, p : ℕ) : ℤ) = (∏ p ∈ k.2.1, p : ℕ) := by linarith
    exact_mod_cast h
  apply Prod.ext
  · exact primeProduct_injective (auxiliaryPrimes_prime B) his.1 hks.1 hD
  · exact Prod.ext (primeProduct_injective (auxiliaryPrimes_prime B) his.2.1 hks.2.1 hA)
      (primeProduct_injective (auxiliaryPrimes_prime B) his.2.2 hks.2.2 hE)

theorem graphTriple_harmonic_le {B T j : ℕ} :
    (∑ i ∈ supportedGraphTriples B T (j : ℤ),
      (coefficientWeight B (∏ p ∈ i.1, p) * coefficientWeight B (∏ p ∈ i.2.1, p) *
        coefficientWeight B (∏ p ∈ i.2.2, p)) /
          (((∏ p ∈ i.2.1, p : ℕ) : ℝ)*(∏ p ∈ i.2.2, p : ℕ))) ≤
      ∑ bc ∈ amplificationCoefficientPairs B T, graphCoefficientHarmonicTerm B j bc := by
  classical
  have hinj := graphTriplePair_injective (B := B) (T := T) (j : ℤ)
  have hsub : (supportedGraphTriples B T (j : ℤ)).image graphTriplePair ⊆
      amplificationCoefficientPairs B T := by
    intro bc hbc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hbc
    exact (mem_filter.mp hi).2.2.2
  calc
    _ = ∑ i ∈ supportedGraphTriples B T (j : ℤ),
        graphCoefficientHarmonicTerm B j (graphTriplePair i) := by
      apply sum_congr rfl
      intro i hi
      rw [graphTriple_positive_relation hi]
      unfold graphCoefficientHarmonicTerm graphTriplePair
      push_cast
      ring
    _ = ∑ bc ∈ (supportedGraphTriples B T (j : ℤ)).image graphTriplePair,
        graphCoefficientHarmonicTerm B j bc := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (fun bc _ _ => graphCoefficientHarmonicTerm_nonneg B j bc)

theorem graphTriple_harmonic_bound
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      ∀ T j : ℕ, 0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      (∑ i ∈ supportedGraphTriples B T (j : ℤ),
        (coefficientWeight B (∏ p ∈ i.1, p) * coefficientWeight B (∏ p ∈ i.2.1, p) *
          coefficientWeight B (∏ p ∈ i.2.2, p)) /
            (((∏ p ∈ i.2.1, p : ℕ) : ℝ)*(∏ p ∈ i.2.2, p : ℕ))) ≤
        C*(B : ℝ)/(T : ℝ)*singularFactor 24 j := by
  obtain ⟨C,hC,hbound⟩ := graphCoefficientHarmonic_mass hFord hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with B hB
  intro T j hT hTs hj
  exact graphTriple_harmonic_le.trans (hB T j hT hTs hj)

end JointDickman

end OAI

end
