import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogErrorAllCutoffs
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorCutoff
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientProductSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SmoothCoefficientMinorArc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMajorant
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.AdditionProgressionGeometry
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeDivisorReciprocals

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ArcCoefficientIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem additivePhase_int (k : ℤ) : additivePhase (k : ℝ) = 1 := by
  unfold additivePhase
  have he : ((2*Real.pi*(k : ℝ) : ℝ) : ℂ)*Complex.I =
      (k : ℂ)*(2*(Real.pi : ℂ)*Complex.I) := by push_cast; ring
  rw [he,Complex.exp_int_mul_two_pi_mul_I]

theorem additivePhase_add_int (x : ℝ) (k : ℤ) : additivePhase (x+k) = additivePhase x := by
  rw [additivePhase_add,additivePhase_int,mul_one]

theorem finiteAdditiveSum_add_int (s : Finset ℕ) (c : ℕ → ℂ) (θ : ℝ) (k : ℤ) :
    finiteAdditiveSum s c (θ+k) = finiteAdditiveSum s c θ := by
  unfold finiteAdditiveSum
  apply sum_congr rfl
  intro n _
  have he : (n : ℝ)*(θ+k) = n*θ+((n : ℤ)*k : ℤ) := by push_cast; ring
  rw [he,additivePhase_add_int]

theorem finiteAdditiveSum_periodic (s : Finset ℕ) (c : ℕ → ℂ) :
    Function.Periodic (finiteAdditiveSum s c) 1 := by
  intro θ
  simpa only [Int.cast_one] using finiteAdditiveSum_add_int s c θ 1

theorem lifted_arc_coefficient_phase {j q : ℕ} [NeZero j] [NeZero q] [NeZero (j*q)]
    (t : Fin j) (r : Fin q) {X : ℝ} (hX : X ≠ 0) (ξ : ℝ)
    (C : Finset ℕ) (c : ℕ → ℂ) :
    finiteAdditiveSum C c (-(j : ℝ)*
      (((arcLiftEquiv j q (t,r)).val : ℝ)/(j*q : ℕ)+ξ/((j : ℝ)*X))) =
      finiteAdditiveSum C c (-(r.val : ℝ)/q-ξ/X) := by
  have hj : (j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne j
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [arcLiftEquiv_location]
  have he : -(j : ℝ)*(((r.val : ℝ)/q+t.val)/j+ξ/((j : ℝ)*X)) =
      (-(r.val : ℝ)/q-ξ/X)+(-(t.val : ℤ) : ℤ) := by
    push_cast
    field_simp
    ring
  rw [he,finiteAdditiveSum_add_int]

theorem coefficientExponentialSum_eq_smooth (B q : ℕ) [NeZero q]
    (u : (ZMod q)ˣ) (ξ X : ℝ) (w : ℝ → ℝ) :
    coefficientExponentialSum B q u ξ X w =
      smoothCoefficientAdditiveSum B X (((u : ZMod q).val : ℝ)/q+ξ/X) w := by
  unfold coefficientExponentialSum smoothCoefficientAdditiveSum
  apply tsum_congr
  intro n
  congr 2
  ring

theorem coefficientExponentialSum_neg_unit (B q : ℕ) [NeZero q]
    (u : (ZMod q)ˣ) (ξ X : ℝ) (w : ℝ → ℝ) :
    coefficientExponentialSum B q (-u) ξ X w =
      smoothCoefficientAdditiveSum B X (-((u : ZMod q).val : ℝ)/q+ξ/X) w := by
  unfold coefficientExponentialSum smoothCoefficientAdditiveSum
  apply tsum_congr
  intro n
  rw [additivePhase_add,← unit_nat_phase (-u) n,Units.val_neg,neg_mul,
    ← stdAddChar_conj,unit_nat_phase,additivePhase_conj]
  have he : (n : ℝ)*(-((u : ZMod q).val : ℝ)/q+ξ/X) =
      -(((u : ZMod q).val : ℝ)*n/q)+ξ*n/X := by ring
  rw [he,additivePhase_add]

theorem smoothCoefficientAdditiveSum_add_int (B : ℕ) (X θ : ℝ) (w : ℝ → ℝ) (k : ℤ) :
    smoothCoefficientAdditiveSum B X (θ+k) w = smoothCoefficientAdditiveSum B X θ w := by
  unfold smoothCoefficientAdditiveSum
  apply tsum_congr
  intro n
  have he : (n : ℝ)*(θ+k) = n*θ+((n : ℤ)*k : ℤ) := by push_cast; ring
  rw [he,additivePhase_add_int]

theorem lifted_arc_smooth_coefficient {j q : ℕ} [NeZero j] [NeZero q] [NeZero (j*q)]
    (B : ℕ) (t : Fin j) (r : Fin q) (hr : r.val.Coprime q)
    {X : ℝ} (hX : X ≠ 0) (ξ : ℝ) (w : ℝ → ℝ) :
    smoothCoefficientAdditiveSum B X (-(j : ℝ)*
      (((arcLiftEquiv j q (t,r)).val : ℝ)/(j*q : ℕ)+ξ/((j : ℝ)*X))) w =
      coefficientExponentialSum B q (-(ZMod.unitOfCoprime r.val hr)) (-ξ) X w := by
  have hj : (j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne j
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [arcLiftEquiv_location,coefficientExponentialSum_neg_unit,ZMod.coe_unitOfCoprime,
    ZMod.val_natCast,Nat.mod_eq_of_lt r.isLt]
  have he : -(j : ℝ)*(((r.val : ℝ)/q+t.val)/j+ξ/((j : ℝ)*X)) =
      (-(r.val : ℝ)/q+(-ξ)/X)+(-(t.val : ℤ) : ℤ) := by
    push_cast
    field_simp
    ring
  rw [he,smoothCoefficientAdditiveSum_add_int]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/PeriodicWindowIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory Set

noncomputable def integerLatticeEquiv : ℤ ≃ AddSubgroup.zmultiples (1 : ℝ) :=
  Equiv.ofBijective (fun k => ⟨(k : ℝ),by
    rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨k,by simp⟩⟩) (by
      constructor
      · intro k l h
        have he := congrArg Subtype.val h
        change (k : ℝ) = (l : ℝ) at he
        exact_mod_cast he
      · intro x
        obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp x.property
        refine ⟨k,Subtype.ext ?_⟩
        simpa only [zsmul_eq_mul,mul_one] using hk)

theorem integral_eq_integer_windows (f : ℝ → ℂ) (hf : Integrable f) :
    (∫ x : ℝ, f x) = ∑' k : ℤ, ∫ x in Ioc (0 : ℝ) 1, f (k+x) := by
  have h := (isAddFundamentalDomain_Ioc (by norm_num : (0 : ℝ) < 1) 0).integral_eq_tsum'' f hf
  rw [← integerLatticeEquiv.tsum_eq] at h
  simp only [zero_add] at h
  refine h.trans ?_
  apply tsum_congr
  intro k
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  rfl


theorem periodic_window_integral {F : ℝ → ℂ} (hF : Continuous F)
    (hp : Function.Periodic F 1) {L U : ℝ} (hLU : L ≤ U) :
    (∫ x in L..U, F x) =
      ∑' k : ℤ, ∫ x in Ioc (0 : ℝ) 1,
        if L < (k : ℝ)+x ∧ (k : ℝ)+x ≤ U then F x else 0 := by
  classical
  have hi : Integrable ((Ioc L U).indicator F) :=
    ((hF.intervalIntegrable L U).1).integrable_indicator measurableSet_Ioc
  have h := integral_eq_integer_windows ((Ioc L U).indicator F) hi
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hLU] at h
  rw [h]
  apply tsum_congr
  intro k
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hk : F ((k : ℝ)+x) = F x := by
    have hh := hp.int_mul k x
    simpa only [mul_one,add_comm] using hh
  simp only [indicator_apply,mem_Ioc,hk]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ArcWindowUnfolding.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory Set

theorem closed_window_integral (L U : ℝ) (k : ℤ) (F : ℝ → ℂ) :
    (∫ x in {x : ℝ | x ∈ Ioc 0 1 ∧ L ≤ (k : ℝ)+x ∧ (k : ℝ)+x ≤ U}, F x) =
      ∫ x in Ioc (0 : ℝ) 1,
        if L < (k : ℝ)+x ∧ (k : ℝ)+x ≤ U then F x else 0 := by
  classical
  have hset : {x : ℝ | x ∈ Ioc 0 1 ∧ L ≤ (k : ℝ)+x ∧ (k : ℝ)+x ≤ U} =
      Ioc 0 1 ∩ Icc (L-k) (U-k) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Icc]
    constructor <;> rintro ⟨hx,hL,hU⟩ <;> exact ⟨hx,by linarith,by linarith⟩
  have hinterval : Icc (L-k) (U-k) =ᵐ[volume] Ioc (L-k) (U-k) :=
    Ioc_ae_eq_Icc.symm
  have hwindow : Ioc (0 : ℝ) 1 ∩ Icc (L-k) (U-k) =ᵐ[volume]
      Ioc 0 1 ∩ Ioc (L-k) (U-k) := by
    filter_upwards [hinterval] with x hx
    change (x ∈ Ioc (0 : ℝ) 1 ∧ x ∈ Icc (L-k) (U-k)) ↔
      (x ∈ Ioc (0 : ℝ) 1 ∧ x ∈ Ioc (L-k) (U-k))
    exact and_congr Iff.rfl hx
  rw [hset, setIntegral_congr_set hwindow]
  rw [← setIntegral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [indicator_apply, mem_Ioc]
  congr 1
  apply propext
  constructor <;> rintro ⟨hL,hU⟩ <;> constructor <;> linarith

theorem periodic_closed_windows {F : ℝ → ℂ} (hF : Continuous F)
    (hp : Function.Periodic F 1) {L U : ℝ} (hLU : L ≤ U) :
    (∑' k : ℤ, ∫ x in
      {x : ℝ | x ∈ Ioc 0 1 ∧ L ≤ (k : ℝ)+x ∧ (k : ℝ)+x ≤ U}, F x) =
      ∫ x in L..U, F x := by
  simp_rw [closed_window_integral]
  exact (periodic_window_integral hF hp hLU).symm

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/HistogramWindows.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def histogramWindowCells (n : ℕ) (l u : ℝ) : Finset (Fin n) :=
  univ.filter (fun i => channelLower n i ≤ u ∧ l ≤ channelUpper n i)

theorem mem_histogramWindowCells {n : ℕ} {l u x : ℝ} {i : Fin n}
    (hx : x ∈ Set.Icc l u) (hi : x ∈ Set.Ioc (channelLower n i) (channelUpper n i)) :
    i ∈ histogramWindowCells n l u := by
  simp only [histogramWindowCells,mem_filter,mem_univ,true_and]
  exact ⟨hi.1.le.trans hx.2,hx.1.trans hi.2⟩

theorem histogramWindowCells_length {n : ℕ} (hn : 0 < n) {l u : ℝ} (hlu : l ≤ u) :
    ((histogramWindowCells n l u).card : ℝ)*channelMesh n ≤ u-l+2*channelMesh n := by
  classical
  let J := histogramWindowCells n l u
  have hδ := channelMesh_pos hn
  by_cases hJ : J.Nonempty
  · let a := J.min' hJ
    let b := J.max' hJ
    have ha : a ∈ J := min'_mem J hJ
    have hb : b ∈ J := max'_mem J hJ
    have hab : a ≤ b := min'_le J b hb
    have hcard : J.card ≤ b.val+1-a.val := by
      have hsubset : J.image Fin.val ⊆ Icc a.val b.val := by
        intro k hk
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
        exact mem_Icc.mpr ⟨min'_le J i hi,le_max' J i hi⟩
      have hc := card_le_card hsubset
      rwa [card_image_of_injective J Fin.val_injective,Nat.card_Icc] at hc
    have hcR : (J.card : ℝ) ≤ (b.val : ℝ)+1-a.val := by
      calc
        (J.card : ℝ) ≤ ((b.val+1-a.val : ℕ) : ℝ) := by exact_mod_cast hcard
        _ = _ := by rw [Nat.cast_sub (show a.val ≤ b.val+1 by omega),Nat.cast_add,Nat.cast_one]
    have ha' : l ≤ channelUpper n a := (mem_filter.mp ha).2.2
    have hb' : channelLower n b ≤ u := (mem_filter.mp hb).2.1
    have hlen := mul_le_mul_of_nonneg_right hcR hδ.le
    dsimp [channelLower,channelUpper] at ha' hb'
    dsimp [J] at hlen
    nlinarith
  · have he : J = ∅ := not_nonempty_iff_eq_empty.mp hJ
    change (J.card : ℝ)*channelMesh n ≤ _
    rw [he,card_empty,Nat.cast_zero,zero_mul]
    linarith


theorem endpoint_support_log_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℝ, 0 < N →
      Real.log N ∈ Set.Icc ((9/10 : ℝ)*B) ((5/2 : ℝ)*B) →
      ∀ k : ℕ, a < (k : ℝ)/N → (k : ℝ)/N ≤ b →
        Real.log k/B ∈ Set.Ioc (1/2 : ℝ) 3 := by
  have hb : 0 < b := ha.trans_le hab
  have hlo : ∀ᶠ B : ℕ in atTop, -Real.log a < (3/10 : ℝ)*B :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3/10)).eventually_gt_atTop _
  have hhi : ∀ᶠ B : ℕ in atTop, Real.log b ≤ (1/2 : ℝ)*B :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1/2)).eventually_ge_atTop _
  filter_upwards [hlo,hhi,eventually_gt_atTop 0] with B hloB hhiB hB
  intro N hN hlog k hklo hkhi
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hk0 : (0 : ℝ) < k := (mul_pos ha hN).trans ((lt_div_iff₀ hN).mp hklo)
  have hloK := Real.log_lt_log (mul_pos ha hN) ((lt_div_iff₀ hN).mp hklo)
  have hhiK := Real.log_le_log hk0 ((div_le_iff₀ hN).mp hkhi)
  rw [Real.log_mul ha.ne' hN.ne'] at hloK
  rw [Real.log_mul hb.ne' hN.ne'] at hhiK
  exact ⟨(lt_div_iff₀ hB0).mpr (by nlinarith [hlog.1]),
    (div_le_iff₀ hB0).mpr (by nlinarith [hlog.2])⟩

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/HistogramWindowOverlap.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem integer_interval_card_le (S : Finset ℤ) {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ m ∈ S, a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b) :
    (S.card : ℝ) ≤ b-a+1 := by
  classical
  by_cases hne : S.Nonempty
  · let lo := S.min' hne
    let hi := S.max' hne
    have hlo : lo ∈ S := min'_mem S hne
    have hhi : hi ∈ S := max'_mem S hne
    have hord : lo ≤ hi := min'_le S hi hhi
    have hc : S.card ≤ (hi-lo+1).toNat := by
      have hs : S ⊆ Icc lo hi := fun m hm => mem_Icc.mpr ⟨min'_le S m hm,le_max' S m hm⟩
      have he : hi+1-lo = hi-lo+1 := by ring
      simpa only [Int.card_Icc,he] using card_le_card hs
    have hz : 0 ≤ hi-lo+1 := by omega
    have hcast : (S.card : ℝ) ≤ (hi : ℝ)-(lo : ℝ)+1 := by
      have hh : (S.card : ℤ) ≤ hi-lo+1 := by
        have hh := Int.ofNat_le.mpr hc
        simpa only [Int.toNat_of_nonneg hz] using hh
      exact_mod_cast hh
    exact hcast.trans (by linarith [(hS lo hlo).1,(hS hi hhi).2])
  · have he := not_nonempty_iff_eq_empty.mp hne
    simp only [he,card_empty,Nat.cast_zero]
    linarith


theorem histogramWindow_overlap {B t L U : ℝ} (hB : 0 < B) (ht : 0 < t)
    (hLU : L ≤ U) {n : ℕ} (hn : 0 < n) (S : Finset ℤ) (i : Fin n) :
    ((S.filter (fun (m : ℤ) => i ∈ histogramWindowCells n
      (((m : ℝ)*t+L)/B) (((m : ℝ)*t+U)/B))).card : ℝ) ≤
        (B*channelMesh n+U-L)/t+1 := by
  classical
  let a := (B*channelLower n i-U)/t
  let b := (B*channelUpper n i-L)/t
  have hab : a ≤ b := by
    apply (div_le_div_iff_of_pos_right ht).mpr
    have hwidth := channel_width n i
    nlinarith [channelMesh_pos hn]
  have hbnd := integer_interval_card_le
    (S.filter (fun (m : ℤ) => i ∈ histogramWindowCells n (((m : ℝ)*t+L)/B) (((m : ℝ)*t+U)/B))) hab
    (by
      intro m hm
      have hh := (mem_filter.mp (mem_filter.mp hm).2).2
      have hu := (le_div_iff₀ hB).mp hh.1
      have hl := (div_le_iff₀ hB).mp hh.2
      constructor
      · apply (div_le_iff₀ ht).mpr
        nlinarith
      · apply (le_div_iff₀ ht).mpr
        nlinarith)
  refine hbnd.trans_eq ?_
  dsimp [a,b]
  have hw := channel_width n i
  field_simp
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/HistogramWindowBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem endpoint_histogram_window_length {m B : ℕ} (hm : 0 < m) (hB : 1 ≤ B)
    {a b N : ℝ} (ha : 0 < a) (hab : a ≤ b) (hN : 0 < N) :
    ((histogramWindowCells (channelFineCount m B)
      (Real.log (a*N)/B) (Real.log (b*N)/B)).card : ℝ)*
        channelMesh (channelFineCount m B) ≤ (Real.log (b/a)+2)/B := by
  have hBpos : 0 < B := by omega
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hb : 0 < b := ha.trans_le hab
  have horder := div_le_div_of_nonneg_right
    (Real.log_le_log (mul_pos ha hN) (mul_le_mul_of_nonneg_right hab hN.le)) hB0.le
  have hwin := histogramWindowCells_length (channelFineCount_pos hm hBpos) horder
  have heq : Real.log (b*N)/B-Real.log (a*N)/B = Real.log (b/a)/B := by
    rw [Real.log_mul hb.ne' hN.ne',Real.log_mul ha.ne' hN.ne',Real.log_div hb.ne' ha.ne']
    ring
  rw [heq] at hwin
  have hp : (B : ℝ)^(-(1/10 : ℝ)) ≤ 1 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num : (-(1/10 : ℝ)) ≤ 0))
  have hmesh : (B : ℝ)*channelMesh (channelFineCount m B) ≤ 1 :=
    (channelMesh_scale_bound (B := B) hm hBpos).trans hp
  refine hwin.trans ?_
  apply (le_div_iff₀ hB0).mpr
  have hc : Real.log (b/a)/B*(B : ℝ) = Real.log (b/a) := div_mul_cancel₀ _ hB0.ne'
  nlinarith

theorem endpoint_histogram_window_scale {m B : ℕ} (hm : 0 < m) (hB : 1 ≤ B)
    {a b N : ℝ} (hb : 0 < b) (hN : 0 < N)
    {i : Fin (channelFineCount m B)}
    (hi : i ∈ histogramWindowCells (channelFineCount m B)
      (Real.log (a*N)/B) (Real.log (b*N)/B))
    {x : ℝ} (hx : x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i)) :
    Real.exp ((B : ℝ)*x)/N ≤ b*Real.exp 1 := by
  have hBpos : 0 < B := by omega
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hcell := (mem_filter.mp hi).2.1
  have hp : (B : ℝ)^(-(1/10 : ℝ)) ≤ 1 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num : (-(1/10 : ℝ)) ≤ 0))
  have hmesh : (B : ℝ)*channelMesh (channelFineCount m B) ≤ 1 :=
    (channelMesh_scale_bound (B := B) hm hBpos).trans hp
  have hwidth := channel_width (channelFineCount m B) i
  have hup : (B : ℝ)*x ≤ Real.log (b*N)+1 := by
    have hl := (le_div_iff₀ hB0).mp hcell
    have hm := mul_le_mul_of_nonneg_left hx.2 hB0.le
    nlinarith
  apply (div_le_iff₀ hN).mpr
  calc
    Real.exp ((B : ℝ)*x) ≤ Real.exp (Real.log (b*N)+1) := Real.exp_le_exp.mpr hup
    _ = b*Real.exp 1*N := by rw [Real.exp_add,Real.exp_log (mul_pos hb hN)]; ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SmallMajorCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter MeasureTheory
open scoped Topology ArithmeticFunction.Moebius

noncomputable def coefficientFourierTransform (c : ℕ → ℝ) (H B : ℕ)
    (X : ℝ) (w : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ s : ℝ, (w s : ℂ)*(coefficientDensity c H B (Real.log (s*X)/B) : ℂ)*
    additivePhase (-ξ*s)

theorem coefficient_lifted_majorArc_law
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ c : ℕ → ℝ, c 0 = squarefreeLeadingConstant (1/2) ∧ 0 < c 0 ∧
      ∃ H : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 0 < a → a ≤ b →
      ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X →
      Real.log X ∈ Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B) →
      ∀ (j q : ℕ) [NeZero j] [NeZero q] [NeZero (j*q)],
      (q : ℝ) ≤ (B : ℝ)^(15 : ℝ) → ∀ (t : Fin j) (r : Fin q), r.val.Coprime q →
      ∀ (w w' : ℝ → ℝ) (M N ξ : ℝ), 0 ≤ M → 0 ≤ N →
      (∀ x, HasDerivAt w (w' x) x) → Continuous w' →
      (∀ x, |w x| ≤ M) → (∀ x, |w' x| ≤ N) →
      (∀ x, x ≤ a ∨ b < x → w x = 0) → |ξ| ≤ (B : ℝ)^(14 : ℝ) →
      ‖smoothCoefficientAdditiveSum B X (-(j : ℝ)*
          (((arcLiftEquiv j q (t,r)).val : ℝ)/(j*q : ℕ)+ξ/((j : ℝ)*X))) w -
        (X : ℂ)*((μ q : ℂ)/(q.totient : ℂ))*coefficientFourierTransform c H B X w ξ‖ ≤
        (K*b*(2*M+(N+2*Real.pi*M)*(b-a)))*X*(B : ℝ)^(-50 : ℝ) := by
  obtain ⟨c,hc,hcpos,H,K,hK,hbound⟩ := coefficient_oscillatory_law hSD hSW hM
  refine ⟨c,hc,hcpos,H,K,hK,?_⟩
  intro a b ha hab
  filter_upwards [hbound a b ha hab] with B hB
  intro X hX hlog j q _ _ _ hq t r hr w w' M N ξ hM0 hN0 hw hw' hwb hw'b hsupp hξ
  rw [lifted_arc_smooth_coefficient B t r hr hX.ne']
  exact hB X hX hlog q hq (-(ZMod.unitOfCoprime r.val hr)) w w' M N (-ξ)
    hM0 hN0 hw hw' hwb hw'b hsupp (by simpa only [abs_neg] using hξ)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientFourierContinuity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open MeasureTheory Filter Set

theorem continuous_phase_transform {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (fun ξ : ℝ => ∫ s : ℝ, f s*additivePhase (-ξ*s)) := by
  apply continuous_of_dominated (bound := fun s => ‖f s‖)
  · intro ξ
    exact hf.aestronglyMeasurable.mul
      (continuous_additivePhase.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · intro ξ
    exact Eventually.of_forall (fun s => by rw [norm_mul,norm_additivePhase,mul_one])
  · exact hf.norm
  · exact Eventually.of_forall (fun s => continuous_const.mul
      (continuous_additivePhase.comp (continuous_id.neg.mul continuous_const)))

theorem coefficient_scaled_density_continuousOn (c : ℕ → ℝ) (H B : ℕ)
    (hB : 0 < B) {a b X : ℝ} (hX : 0 < X) (haX : 1 < a*X) :
    ContinuousOn (fun s => coefficientDensity c H B (Real.log (s*X)/B)) (Icc a b) := by
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have heq : (fun s => coefficientDensity c H B (Real.log (s*X)/B)) =
      fun s => coefficientScale B*roughDensityPolynomial c
        (Nat.primesLE (auxiliaryCutoff B)) (1/2) H (Real.log (s*X)) := by
    funext s
    simp only [coefficientDensity,mul_div_cancel₀ _ hB0]
  rw [heq]
  intro s hs
  have hsX : 1 < s*X := haX.trans_le (mul_le_mul_of_nonneg_right hs.1 hX.le)
  have hm : ContinuousAt (fun t : ℝ => t*X) s := continuousAt_id.mul_const X
  have hl : ContinuousAt (fun t : ℝ => Real.log (t*X)) s :=
    ContinuousAt.comp (f := fun t : ℝ => t*X) (x := s)
      (Real.continuousAt_log (by linarith : s*X ≠ 0)) hm
  have hp := ContinuousAt.comp (f := fun t : ℝ => Real.log (t*X)) (x := s)
    (roughDensityPolynomial_continuousAt c (Nat.primesLE (auxiliaryCutoff B)) (1/2) H
      (Real.log_pos hsX)) hl
  exact (continuousAt_const.mul hp).continuousWithinAt

theorem coefficientFourierTransform_continuous (c : ℕ → ℝ) (H B : ℕ)
    (hB : 0 < B) {a b X : ℝ} (hX : 0 < X) (haX : 1 < a*X)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hsupp : ∀ s, s ≤ a ∨ b < s → w s = 0) :
    Continuous (coefficientFourierTransform c H B X w) := by
  let f : ℝ → ℂ := fun s =>
    (w s : ℂ)*(coefficientDensity c H B (Real.log (s*X)/B) : ℂ)
  have hc : ContinuousOn f (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hw.continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn
        (coefficient_scaled_density_continuousOn c H B hB hX haX))
  have hi : Integrable f := (hc.integrableOn_compact isCompact_Icc).integrable_of_forall_notMem_eq_zero
    (fun s hs => by
      have h : s ≤ a ∨ b < s := by
        by_cases hsa : s ≤ a
        · exact Or.inl hsa
        · exact Or.inr (lt_of_not_ge (fun hsb => hs ⟨(lt_of_not_ge hsa).le,hsb⟩))
      simp [f,hsupp s h])
  exact continuous_phase_transform hi

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/EndpointWindowIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

set_option maxHeartbeats 1200000 in
theorem endpoint_histogram_window_identity {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (hcut : q ≤ auxiliaryCutoff B)
    {N l u : ℝ} (hN : 0 < N)
    (g : (auxiliaryPrimes B → Bool) → ℝ) (w : ℝ → ℝ) (h : ZMod q) (ν : ℝ)
    (hsupp : ∀ k ∈ primeSplitProductSupport (auxiliaryPrimes B), w (k/N) ≠ 0 →
      Real.log k/B ∈ Set.Ioc (1/2 : ℝ) 3 ∩ Set.Icc l u) :
    (∑ k ∈ primeSplitProductSupport (auxiliaryPrimes B),
      (signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) k*w (k/N) : ℝ)*
        additivePhase ((k : ℝ)*(h.val/(q : ℝ)+ν))) =
      unitResidueFourier (fun r => ∑ i ∈ histogramWindowCells (channelFineCount m B) l u,
        manuscriptCellSum m B q g (logOscillatoryTest w B N (ν*N)) i r) h := by
  classical
  let n := channelFineCount m B
  let P := auxiliaryPrimes B
  let γ := signedSplitProductMass P (subsetSiteTest P g)
  have hn := channelFineCount_pos hm hB
  have hsupport (k : ℕ) (hk : k ∈ primeSplitProductSupport P)
      (hc : (γ k*w (k/N) : ℝ) ≠ (0 : ℂ)) :
      ∃ i ∈ histogramWindowCells n l u, ∃ r : (ZMod q)ˣ,
        logResidueCell B q (channelLower n) (channelUpper n) k = some (i,r) := by
    have hw : w (k/N) ≠ 0 := by intro hw; simp [hw] at hc
    obtain ⟨i,hi⟩ := channelCells_cover hn (hsupp k hk hw).1
    have hcop := primeSplitProductSupport_coprime (auxiliaryPrimes_prime B) (NeZero.ne q)
      (fun p hp => hcut.trans_lt (by exact_mod_cast (mem_filter.mp hp).2)) hk
    refine ⟨i,mem_histogramWindowCells (hsupp k hk hw).2 hi,ZMod.unitOfCoprime k hcop,?_⟩
    exact (logResidueCell_eq_some B q (channelLower n) (channelUpper n)
      (channelCells_disjoint hn) k i _).mpr ⟨hi,rfl⟩
  have he := endpoint_residue_partition (B := B) (channelLower n) (channelUpper n)
    (channelCells_disjoint hn) (primeSplitProductSupport P) (histogramWindowCells n l u)
    (fun k => ((γ k*w (k/N) : ℝ) : ℂ)) h ν hsupport
  rw [he]
  congr 1
  funext r
  apply sum_congr rfl
  intro i _
  unfold manuscriptCellSum
  apply sum_congr rfl
  intro k hk
  dsimp only [n,P,γ]
  by_cases hc : logResidueCell B q (channelLower (channelFineCount m B))
    (channelUpper (channelFineCount m B)) k = some (i,r)
  · simp only [hc,ite_true]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast primeSplitProductSupport_pos (auxiliaryPrimes_prime B) hk
    have hlog := logOscillatoryTest_majorArc w (B := (B : ℝ)) (N := N)
      (j := 1) (X := 1) (k := (k : ℝ)) (ξ := ν) (by exact_mod_cast hB.ne') hN.ne' hk0
    simp only [mul_one,div_one] at hlog
    rw [hlog,Complex.ofReal_mul]
    ring_nf
  · simp only [hc,ite_false]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/LargeMajorCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem coefficient_large_majorArc_bound
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ D K : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ ∀ a b ε : ℝ, 0 < a → a ≤ b → 0 < ε →
      ∀ᶠ B : ℕ in atTop, ∀ X : ℝ, 0 < X →
      Real.log X ∈ Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B) →
      ∀ (q : ℕ) [NeZero q], q ≤ B^15 → (B : ℝ)^(2/5 : ℝ) ≤ q →
      ∀ u : (ZMod q)ˣ, ∀ (w w' : ℝ → ℝ) (M N ξ : ℝ), 0 ≤ M → 0 ≤ N →
      (∀ t, HasDerivAt w (w' t) t) → Continuous w' →
      (∀ t, |w t| ≤ M) → (∀ t, |w' t| ≤ N) →
      (∀ t, t ≤ a ∨ b < t → w t = 0) → |ξ| ≤ (B : ℝ)^(14 : ℝ) →
      ‖coefficientExponentialSum B q u ξ X w‖ ≤
        (D*M*(b-a)+K*b*(2*M+(N+2*Real.pi*M)*(b-a)))*X*(B : ℝ)^(-2/5+ε) := by
  obtain ⟨D,K,hD,hK,hbound⟩ := coefficient_majorArc_norm_bound hSD hSW hM hMP
  refine ⟨D,K,hD,hK,?_⟩
  intro a b ε ha hab hε
  filter_upwards [hbound a b ha hab,majorArc_totient_power hMP hε,eventually_ge_atTop 1]
    with B hboundB hφB hB
  intro X hX hlog q _ hq hqlo u w w' M N ξ hM0 hN hw hw' hbw hbw' hsupp hξ
  have hqreal : (q : ℝ) ≤ (B : ℝ)^(15 : ℝ) := by
    norm_cast
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hφ := hφB q (NeZero.pos q) hq hqlo
  have hpow : (B : ℝ)^(-50 : ℝ) ≤ (B : ℝ)^(-2/5+ε) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
  have hDM : 0 ≤ D*M*(b-a) := mul_nonneg (mul_nonneg hD hM0) (sub_nonneg.mpr hab)
  have hnorm : 0 ≤ K*b*(2*M+(N+2*Real.pi*M)*(b-a)) := by
    have hb : 0 < b := ha.trans_le hab
    positivity
  refine (hboundB X hX hlog q hqreal u w w' M N ξ hM0 hN hw hw' hbw hbw' hsupp hξ).trans ?_
  calc
    _ ≤ X*(D*M*(b-a)*(B : ℝ)^(-2/5+ε)+
        K*b*(2*M+(N+2*Real.pi*M)*(b-a))*(B : ℝ)^(-2/5+ε)) := by
      apply mul_le_mul_of_nonneg_left _ hX.le
      apply add_le_add
      · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hφ hDM
      · exact mul_le_mul_of_nonneg_left hpow hnorm
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientRationalArc.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter
open scoped Topology

theorem coefficient_on_large_rational_arc
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ D K : ℝ, 0 ≤ D ∧ 0 ≤ K ∧ ∀ a b ε : ℝ, 0 < a → a ≤ b → 0 < ε →
      ∀ᶠ B : ℕ in atTop, ∀ X θ : ℝ, 0 < X →
      Real.log X ∈ Set.Icc ((9/10 : ℝ)*B) ((11/5 : ℝ)*B) →
      ∀ r : ℚ, r.den ≤ B^15 → (B : ℝ)^(2/5 : ℝ) ≤ r.den →
      |θ-(r : ℝ)| ≤ (B : ℝ)^13/X →
      ∀ (w w' : ℝ → ℝ) (M N : ℝ), 0 ≤ M → 0 ≤ N →
      (∀ t, HasDerivAt w (w' t) t) → Continuous w' →
      (∀ t, |w t| ≤ M) → (∀ t, |w' t| ≤ N) →
      (∀ t, t ≤ a ∨ b < t → w t = 0) →
      ‖smoothCoefficientAdditiveSum B X θ w‖ ≤
        (D*M*(b-a)+K*b*(2*M+(N+2*Real.pi*M)*(b-a)))*X*(B : ℝ)^(-2/5+ε) := by
  obtain ⟨D,K,hD,hK,hbound⟩ := coefficient_large_majorArc_bound hSD hSW hM hMP
  refine ⟨D,K,hD,hK,?_⟩
  intro a b ε ha hab hε
  filter_upwards [hbound a b ε ha hab hε,eventually_ge_atTop 1] with B hboundB hB
  intro X θ hX hlog r hq hqlo hnear w w' M N hM0 hN hw hw' hwb hw'b hsupp
  let : NeZero r.den := ⟨r.pos.ne'⟩
  obtain ⟨u,k,hr⟩ := rational_eq_unit_fraction_add_int r
  let ξ : ℝ := X*(θ-r)
  have hθ : θ = (((u : ZMod r.den).val : ℝ)/r.den+ξ/X)+(k : ℝ) := by
    dsimp [ξ]
    rw [hr]
    field_simp
    ring
  have hξ : |ξ| ≤ (B : ℝ)^(14 : ℝ) := by
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    dsimp [ξ]
    rw [abs_mul,abs_of_pos hX,Real.rpow_ofNat]
    calc
      _ ≤ X*((B : ℝ)^13/X) := mul_le_mul_of_nonneg_left hnear hX.le
      _ = (B : ℝ)^13 := by field_simp
      _ ≤ (B : ℝ)^14 := pow_le_pow_right₀ hB1 (by norm_num)
  rw [hθ,smoothCoefficientAdditiveSum_add_int,← coefficientExponentialSum_eq_smooth]
  exact hboundB X hX hlog r.den hq hqlo u w w' M N ξ hM0 hN hw hw' hwb hw'b hsupp hξ

end JointDickman

end OAI

end
