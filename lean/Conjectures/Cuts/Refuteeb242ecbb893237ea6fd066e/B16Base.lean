import Mathlib
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17Base
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17Anal
open MeasureTheory Filter Finset
open scoped Classical Real ENNReal
open V17 V17.Narrow
noncomputable section
namespace Am16.Small

def clip (R u : ℝ) := max (-R) (min R u)

lemma clip_mono (R : ℝ) : Monotone (clip R) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

lemma clip_bound {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : |clip R u| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clip_id {R u : ℝ} (hu : |u| ≤ R) : clip R u = u := by
  rw [clip, min_eq_right (abs_le.mp hu).2, max_eq_right (abs_le.mp hu).1]

lemma ui {f : ℝ → ℝ} (hc : Continuous f) : Integrable f uni :=
  hc.continuousOn.integrableOn_compact isCompact_Icc

lemma affine {f : ℝ → ℝ} (hc : Continuous f) (hz : (∫ x, f x ∂uni) = 0) (b : ℝ) :
    (∫ x, f x * (b + f x) ∂uni) = ∫ x, (f x)^2 ∂uni := by
  simp_rw [mul_add, ← sq]
  rw [integral_add (ui (by fun_prop)) (ui (by fun_prop)), integral_mul_const, hz]
  simp

lemma clip_section {f : ℝ → ℝ} (hc : Continuous f) (hz : (∫ x, f x ∂uni) = 0)
    {δ : ℝ} (hf : ∀ x, |f x| ≤ δ) (b r : ℝ) :
    (∫ x, (f x)^2 ∂uni) * uni.real {x | |b + f x| ≤ r} ≤
    ∫ x, f x * clip (r + 2*δ) (b + f x) ∂uni := by
  have := uni_prob
  by_cases he : ∃ y, |b + f y| ≤ r
  · obtain ⟨y, hy⟩ := he
    have hid (x : ℝ) : clip (r + 2*δ) (b + f x) = b + f x := by
      apply clip_id
      rw [abs_le] at hy ⊢
      constructor <;> linarith [(abs_le.mp (hf y)).1, (abs_le.mp (hf y)).2,
        (abs_le.mp (hf x)).1, (abs_le.mp (hf x)).2]
    simp_rw [hid]
    rw [affine hc hz]
    exact mul_le_of_le_one_right (integral_nonneg fun _ => sq_nonneg _) measureReal_le_one
  · rw [show {x | |b + f x| ≤ r} = ∅ from Set.eq_empty_of_forall_notMem
          fun x hx => he ⟨x,hx⟩, measureReal_empty, mul_zero]
    have h0 : (∫ x, f x * clip (r + 2*δ) b ∂uni) = 0 := by
      rw [integral_mul_const, hz, zero_mul]
    rw [← h0]
    apply integral_mono (ui (by fun_prop)) (ui (by unfold clip; fun_prop))
    intro x
    rcases le_total 0 (f x) with hp|hp
    · exact mul_le_mul_of_nonneg_left (clip_mono _ (le_add_of_nonneg_right hp)) hp
    · exact mul_le_mul_of_nonpos_left (clip_mono _ (add_le_of_nonpos_right hp)) hp

variable {K : ℕ}

abbrev ins (i : Fin (K+1)) (z : Fin K → ℝ) (u : ℝ) : X K :=
  i.insertNth (α := fun _ => ℝ) u z

lemma slice_le (i : Fin (K+1)) {f g : X K → ℝ}
    (hf : Integrable f (μ K)) (hg : Integrable g (μ K))
    (h : ∀ z, (∫ u, f (ins i z u) ∂uni) ≤ ∫ u, g (ins i z u) ∂uni) :
    (∫ x, f x ∂μ K) ≤ ∫ x, g x ∂μ K := by
  have := uni_prob
  rw [cube] at hf hg ⊢
  have he := (measurePreserving_piFinSuccAbove (α := fun _ => ℝ) (fun _ => uni) i).symm
  have h1 := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
  have h2 := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hg
  simp only [Function.comp_def] at h1 h2
  rw [← he.integral_comp' f, ← he.integral_comp' g, integral_prod_symm _ h1,
    integral_prod_symm _ h2]
  exact integral_mono h1.integral_prod_right h2.integral_prod_right h

lemma slice_prob (i : Fin (K+1)) {Y : X K → ℝ} (hy : Continuous Y) (r : ℝ)
    (z : Fin K → ℝ) :
    (∫ u, {x | |Y x| ≤ r}.indicator (1 : X K → ℝ) (ins i z u) ∂uni) =
      uni.real {u | |Y (ins i z u)| ≤ r} := by
  have hc : Measurable (ins i z) := by
    apply Measurable.of_eval
    intro j
    by_cases he : j = i
    · subst j
      simp [ins]
      exact measurable_id
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq he
    rw [← hk]
    simp [ins]
  have hm := measurableSet_le hy.measurable.abs (measurable_const (a := r))
  exact integral_indicator_one (μ := uni) (hc hm)

lemma cos_mean (α : ℝ) :
    (∫ x, Real.cos (α + 2*π*x) ∂uni) = 0 := by
  rw [uni, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_mul Real.cos (by positivity : (2:ℝ)*π ≠ 0), integral_cos]
  simp

lemma cos_sq_mean (α : ℝ) :
    (∫ x, Real.cos (α + 2*π*x)^2 ∂uni) = 1/2 := by
  have := uni_prob
  have h2 : (∫ x, Real.cos (2*α + (2*(2*π))*x) ∂uni) = 0 := by
    rw [uni, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_mul Real.cos (by positivity : (2:ℝ)*(2*π) ≠ 0), integral_cos,
      mul_one, two_mul (2*π), ← add_assoc (2*α) (2*π) (2*π)] ; simp
  have he (x : ℝ) : Real.cos (α + 2*π*x)^2 =
      (Real.cos (2*α + (2*(2*π))*x) + 1)/2 := by
    rw [show 2*α + (2*(2*π))*x = 2*(α + 2*π*x) by ring, Real.cos_two_mul]
    ring
  simp_rw [he]
  rw [integral_div, integral_add (ui (by fun_prop)) (integrable_const _), h2]
  simp

def atom (p : ℕ) (α u : ℝ) := 2 * Real.cos (α + 2*π*u) / Real.sqrt p

lemma atom_mean (p : ℕ) (α : ℝ) : (∫ u, atom p α u ∂uni) = 0 := by
  unfold atom
  rw [integral_div, integral_const_mul, cos_mean]
  simp

lemma atom_second (p : ℕ) (α : ℝ) : (∫ u, (atom p α u)^2 ∂uni) = 2 / (p:ℝ) := by
  unfold atom
  simp_rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  rw [integral_div, integral_const_mul, cos_sq_mean]
  ring

abbrev idxP (K p : ℕ) := Fin.ofNat (K+1) p
def coord (K p : ℕ) (α : ℝ) (x : X K) := atom p α (x (idxP K p))
def Single (Y : X K → ℝ) (p : ℕ) (α : ℝ) :=
  ∀ z : Fin K → ℝ, ∃ b : ℝ, ∀ u, Y (ins (idxP K p) z u) = b + atom p α u

lemma coord_ins (p : ℕ) (α : ℝ) (z : Fin K → ℝ) (u : ℝ) :
    coord K p α (ins (idxP K p) z u) = atom p α u := by
  simp [coord, ins]

lemma atom_bound {p : ℕ} (hp : K < 2*p) (hk : 0 < K) (α u : ℝ) :
    |atom p α u| ≤ 4 / Real.sqrt K := by
  have hp0 : 0 < p := by omega
  have hl : (K:ℝ) ≤ 2*p := by exact_mod_cast hp.le
  have hs : Real.sqrt K ≤ 2*Real.sqrt p := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
  rw [atom, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (α + 2*π*u)) (Real.sqrt_nonneg K)]

lemma prob_int {Y : X K → ℝ} (hy : Continuous Y) (r : ℝ) :
    Integrable ({x | |Y x| ≤ r}.indicator (1 : X K → ℝ)) (μ K) := by
  have := cube_prob K
  exact (integrable_const (1:ℝ)).indicator (measurableSet_le hy.measurable.abs measurable_const)

lemma clip_one {Y : X K → ℝ} (hy : Continuous Y) {p : ℕ} {α : ℝ}
    (hi : Single Y p α) (hp : K < 2*p) (hk : 0 < K) (r : ℝ) :
    2 / (p:ℝ) * (μ K).real {x | |Y x| ≤ r} ≤
      ∫ x, coord K p α x * clip (r + 2 * (4 / Real.sqrt K)) (Y x) ∂μ K := by
  rw [← integral_indicator_one (measurableSet_le hy.measurable.abs measurable_const),
    ← integral_const_mul]
  apply slice_le (idxP K p) ((prob_int hy r).const_mul _) (ci (by unfold coord atom clip; fun_prop))
  intro z
  rw [integral_const_mul, slice_prob _ hy]
  obtain ⟨b,hb⟩ := hi z
  simp_rw [coord_ins, hb, ← atom_second p α]
  exact clip_section (by unfold atom; fun_prop) (atom_mean p α) (atom_bound hp hk α) b r

lemma var_one {Y : X K → ℝ} (hy : Continuous Y) {p : ℕ} {α : ℝ}
    (hi : Single Y p α) :
    (∫ x, coord K p α x * Y x ∂μ K) ≤ 2 / (p:ℝ) := by
  have := cube_prob K
  have hi' : (∫ _ : X K, 2 / (p:ℝ) ∂μ K) = 2 / (p:ℝ) := by simp
  refine le_trans ?_ hi'.le
  apply slice_le (idxP K p) (ci (by unfold coord atom; fun_prop)) (integrable_const _)
  intro z
  have := uni_prob
  obtain ⟨b,hb⟩ := hi z
  simp_rw [coord_ins, hb]
  rw [affine (by unfold atom; fun_prop) (atom_mean p α), atom_second]
  simp

lemma tiny {Y : X K → ℝ} (hy : Continuous Y) {p : ℕ} {α : ℝ}
    (hi : Single Y p α) (hp : 0 < p) (r : ℝ) (hr : 0 ≤ r) :
    (μ K).real {x | |Y x| ≤ r} ≤ 4 * Real.sqrt (r * Real.sqrt p) := by
  have := cube_prob K
  have hc : (∫ _ : X K, 4 * Real.sqrt (r * Real.sqrt p) ∂μ K) = 4 * Real.sqrt (r * Real.sqrt p) := by simp
  refine le_trans ?_ hc.le
  rw [← integral_indicator_one (measurableSet_le hy.measurable.abs measurable_const)]
  apply slice_le (idxP K p) (prob_int hy r) (integrable_const _)
  intro z
  have := uni_prob
  rw [slice_prob _ hy, integral_const, probReal_univ, one_smul]
  obtain ⟨b,hb⟩ := hi z
  have hsub : {u | |Y (ins (idxP K p) z u)| ≤ r} ⊆
      {u | ‖jsPhase α (↑(b*Real.sqrt p)) u‖ ≤ r * Real.sqrt p} := by
    intro u hu
    change |Y _| ≤ r at hu
    change ‖jsPhase _ _ _‖ ≤ _
    rw [hb] at hu
    rw [jsPhase, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      show b * Real.sqrt p + 2 * Real.cos (α + 2 * π * u) =
        (b + atom p α u) * Real.sqrt p by rw [atom, add_mul, div_mul_cancel₀ _ (by positivity)],
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans
    (jsPhase_small _ _ _ (by positivity)))).trans (by rw [ENNReal.toReal_ofReal (by positivity)])

def total (K : ℕ) (P : Finset ℕ) (α : ℕ → ℝ) (x : X K) :=
  ∑ p ∈ P, coord K p (α p) x

lemma single_total (P : Finset ℕ) (α : ℕ → ℝ) (hP : ∀ p ∈ P, p ≤ K)
    {p : ℕ} (hp : p ∈ P) : Single (total K P α) p (α p) := by
  intro z
  refine ⟨∑ q ∈ P.erase p, coord K q (α q) (ins (idxP K p) z 0), fun u => ?_⟩
  rw [total, ← sum_erase_add _ _ hp, coord_ins]
  refine congrArg (fun t : ℝ => t + atom p (α p) u) ?_
  apply sum_congr rfl
  intro q hq
  have hne : idxP K q ≠ idxP K p := by
    intro he
    have h := congrArg Fin.val he
    simp only [idxP, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hP p hp)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hP q (mem_erase.mp hq).2))] at h
    exact (mem_erase.mp hq).1 h
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hne
  unfold coord
  rw [← hj]
  simp [ins]

lemma total_integral (P : Finset ℕ) (α : ℕ → ℝ) {f : X K → ℝ} (hf : Continuous f) :
    (∫ x, total K P α x * f x ∂μ K) =
      ∑ p ∈ P, ∫ x, coord K p (α p) x * f x ∂μ K := by
  simp_rw [total, sum_mul]
  rw [integral_finsetSum _ (fun i _ => ci (by unfold coord atom; fun_prop))]

def V (P : Finset ℕ) : ℝ := ∑ p ∈ P, 2 / (p:ℝ)

theorem coarse {Y : X K → ℝ} (hy : Continuous Y) (P : Finset ℕ) (α : ℕ → ℝ)
    (hP : ∀ p ∈ P, p ≤ K ∧ K < 2*p) (hk : 0 < K)
    (hi : ∀ p ∈ P, Single Y p (α p)) (r : ℝ) (hr : 0 ≤ r) :
    V P * (μ K).real {x | |Y x| ≤ r} ≤ (r + 2 * (4 / Real.sqrt K)) * (V P + 1) := by
  have := cube_prob K
  let R := r + 2 * (4 / Real.sqrt K)
  let S := total K P α
  have hs : Continuous S := by unfold S total coord atom; fun_prop
  have ht : Continuous (fun x => clip R (Y x)) := by unfold clip; fun_prop
  have hv : (∫ x, S x * S x ∂μ K) ≤ V P := by
    rw [total_integral P α hs]
    exact sum_le_sum fun p hp => var_one hs (single_total P α (fun i h => (hP i h).1) hp)
  have hR : 0 ≤ R := by unfold R; positivity
  calc
    _ ≤ ∫ x, S x * clip R (Y x) ∂μ K := by
      rw [total_integral P α ht, V, sum_mul]
      exact sum_le_sum fun p hp => clip_one hy (hi p hp) (hP p hp).2 hk r
    _ ≤ ∫ x, R * (S x * S x + 1) ∂μ K := by
      apply integral_mono (ci (hs.mul ht)) (ci (by fun_prop))
      intro x
      have hm : |S x| ≤ S x * S x + 1 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (S x - 1), sq_nonneg (S x + 1)]
      calc
        _ ≤ |S x * clip R (Y x)| := le_abs_self _
        _ ≤ _ := by
          change _ ≤ R * (S x * S x + 1)
          rw [abs_mul, mul_comm R]
          exact mul_le_mul hm (clip_bound hR _) (abs_nonneg _) ((abs_nonneg _).trans hm)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (ci (f := fun x => S x * S x) (hs.mul hs)) (integrable_const _),
        integral_const, probReal_univ, one_smul]
      exact mul_le_mul_of_nonneg_left (add_le_add hv le_rfl) hR

theorem small {Y : X K → ℝ} (hy : Continuous Y) (P : Finset ℕ) (α : ℕ → ℝ)
    (hP : ∀ p ∈ P, p ≤ K ∧ K < 2*p) (hk : 0 < K)
    (hi : ∀ p ∈ P, Single Y p (α p)) {H : ℝ} (hH : 1 ≤ H) (hv : 1 ≤ V P * H)
    (s : ℝ) (hs : 0 ≤ s) :
    (μ K).real {x | |Y x| ≤ (s / (100*H))^2} ≤ 4 * Real.sqrt s := by
  have := cube_prob K
  have hp : 0 < H := by linarith
  have hva : 0 < V P := pos_of_mul_pos_left (by linarith : 0 < V P * H) hp.le
  have hn : P.Nonempty := by
    by_contra! he
    simp [he, V] at hva
  obtain ⟨p, hmem⟩ := hn
  obtain ⟨hpk, hkp⟩ := hP p hmem
  have hpp : 0 < p := by omega
  by_cases h1 : 1 ≤ s
  · have hroot : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt h1
    exact measureReal_le_one.trans (by linarith)
  let r := (s / (100*H))^2
  have hr : 0 ≤ r := sq_nonneg _
  by_cases hh : s * Real.sqrt K ≤ (100*H)^2
  · apply (tiny hy (hi p hmem) hpp r hr).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show (p:ℝ) ≤ K by exact_mod_cast hpk)) hr).trans ?_
    unfold r
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hh hs]
  have hk' : 0 < Real.sqrt K := by positivity
  have hδ : 4 / Real.sqrt K ≤ 4*s / (100*H)^2 := by
    rw [div_le_div_iff₀ hk' (by positivity)]
    linarith
  have hr' : r ≤ s / (100*H)^2 := by
    unfold r
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hroot : s ≤ Real.sqrt s := (Real.le_sqrt hs hs).mpr (by nlinarith)
  have hR : (r + 2 * (4 / Real.sqrt K)) * (2*H) ≤ 4 * Real.sqrt s := by
    calc
      _ ≤ (s / (100*H)^2 + 2 * (4*s / (100*H)^2)) * (2*H) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 18*s / (10000 * H) := by field_simp; ring
      _ ≤ s := by rw [div_le_iff₀ (by positivity)]; nlinarith
      _ ≤ _ := by linarith
  apply le_of_mul_le_mul_left _ hva
  refine (coarse hy P α hP hk hi r hr).trans ?_
  calc
    _ ≤ (r + 2 * (4 / Real.sqrt K)) * (V P * (2*H)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = V P * ((r + 2 * (4 / Real.sqrt K)) * (2*H)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hR hva.le

theorem log_of_small {Y : X K → ℂ} (hy : Continuous Y) {H : ℝ} (hH : 1 ≤ H)
    (hb : ∀ s : ℝ, 0 ≤ s →
      (μ K).real {x | |(Y x).re| ≤ (s / (100*H))^2} ≤ 4 * Real.sqrt s) :
    (∀ᵐ x ∂μ K, Y x ≠ 0) ∧
    Integrable (fun x => (max 0 (-Real.log ‖Y x‖))^2) (μ K) ∧
    (∫ x, (max 0 (-Real.log ‖Y x‖))^2 ∂μ K) ≤ 256 + 8 * Real.log (100*H)^2 := by
  have := cube_prob K
  have hp : 0 < 100 * H := by linarith
  let f (x : X K) : ℂ := ↑(100*H*Real.sqrt ‖Y x‖)
  have hn (x : X K) : ‖f x‖ = 100*H*Real.sqrt ‖Y x‖ := by
    unfold f
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hs (s : ℝ) (hs : 0 ≤ s) : μ K {x | ‖f x‖ ≤ s} ≤ ENNReal.ofReal (4 * Real.sqrt s) := by
    have hsub : {x | ‖f x‖ ≤ s} ⊆ {x | |(Y x).re| ≤ (s / (100*H))^2} := by
      intro x hx
      change ‖f x‖ ≤ s at hx
      rw [hn, mul_comm, ← le_div_iff₀ hp, Real.sqrt_le_iff] at hx
      exact (Complex.abs_re_le_norm _).trans hx.2
    apply (measure_mono hsub).trans
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal (hb s hs)
  have hz : ∀ᵐ x ∂μ K, Y x ≠ 0 := by
    filter_upwards [js_ae_ne_zero_of_small _ f hs] with x hx h
    exact hx (by simp [f,h])
  obtain ⟨hfi, hfe⟩ := js_logNeg_sq_of_small _ f (by unfold f; fun_prop) hs
  let g (x : X K) := (max 0 (-Real.log ‖f x‖))^2
  let c := Real.log (100*H)
  have hc : 0 ≤ c := Real.log_nonneg (by linarith)
  have hi : Integrable (fun x => 8*g x + 8*c^2) (μ K) :=
    (hfi.const_mul _).add (integrable_const _)
  have hu : ∀ᵐ x ∂μ K, (max 0 (-Real.log ‖Y x‖))^2 ≤ 8*g x + 8*c^2 := by
    filter_upwards [hz] with x hx
    have hn' : 0 < ‖Y x‖ := norm_pos_iff.mpr hx
    have ht : Real.log ‖f x‖ = c + Real.log ‖Y x‖ / 2 := by
      rw [hn, Real.log_mul hp.ne' (by positivity), Real.log_sqrt hn'.le]
    have ha : max 0 (-Real.log ‖Y x‖) ≤ 2 * (max 0 (-Real.log ‖f x‖) + c) := by
      apply max_le <;> linarith [le_max_left (0:ℝ) (-Real.log ‖f x‖),
        le_max_right (0:ℝ) (-Real.log ‖f x‖)]
    unfold g
    nlinarith [sq_le_sq' (by linarith [le_max_left (0:ℝ) (-Real.log ‖Y x‖)] :
      -(2 * (max 0 (-Real.log ‖f x‖) + c)) ≤ max 0 (-Real.log ‖Y x‖)) ha,
      sq_nonneg (max 0 (-Real.log ‖f x‖) - c)]
  have hj : Integrable (fun x => (max 0 (-Real.log ‖Y x‖))^2) (μ K) := by
    apply hi.mono' (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards [hu] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hz, hj, (integral_mono_ae hj hi hu).trans ?_⟩
  rw [integral_add (hfi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  unfold c
  linarith

def base (G : ℂ → ℂ) (K : ℕ) (a : ℝ) (x : X K) :=
  F G K (fun i => arg K x i.val) (a:ℂ)

def phase (G : ℂ → ℂ) (a : ℝ) (p : ℕ) :=
  (theta G (a:ℂ)).re - a * Real.log p

lemma arg_other {p n : ℕ} (hp : p ≤ K) (hd : ¬ p ∣ n)
    (z : Fin K → ℝ) (u : ℝ) :
    arg K (ins (idxP K p) z u) n = arg K (ins (idxP K p) z 0) n := by
  apply sum_congr rfl
  intro i _
  by_cases he : i = idxP K p
  · subst i
    simp [idxP, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hp),
      Nat.factorization_eq_zero_of_not_dvd hd]
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq he
  simp [← hj, ins]

lemma arg_self {p : ℕ} (hp : p ≤ K) (hpr : p.Prime)
    (z : Fin K → ℝ) (u : ℝ) : arg K (ins (idxP K p) z u) p = u := by
  have hi : (idxP K p).val = p := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hp)
  rw [arg, sum_eq_single (idxP K p)]
  · rw [hi, hpr.factorization, Finsupp.single_eq_same]
    simp [ins]
  · intro i _ hne
    have hne' : p ≠ i.val := fun h => hne (Fin.ext (h.symm.trans hi.symm))
    simp [hpr.factorization, hne'.symm]
  · simp

lemma base_single (G : ℂ → ℂ) (hG : LG G) (a : ℝ) {p : ℕ}
    (hp : p ≤ K) (hpk : K < 2*p) (hpr : p.Prime) :
    Single (fun x => (base G K a x).re) p (phase G a p) := by
  intro z
  let y := ins (idxP K p) z
  let T (u : ℝ) (n : ℕ) := 2 * Complex.cos (theta G (a:ℂ) +
    ((2*π*arg K (y u) (idxP K n).val:ℝ):ℂ) - (a:ℂ) * (Real.log n:ℂ)) / (Real.sqrt n:ℂ)
  refine ⟨(rr K (a:ℂ) + ∑ n ∈ (Icc 1 K).erase p, T 0 n).re, fun u => ?_⟩
  change (rr K (a:ℂ) + ∑ n ∈ Icc 1 K, T u n).re = _
  have he : (∑ n ∈ (Icc 1 K).erase p, T u n) = ∑ n ∈ (Icc 1 K).erase p, T 0 n := by
    apply sum_congr rfl
    intro n hn
    obtain ⟨hnp,hnk⟩ := mem_erase.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hnk
    have hi : (idxP K n).val = n := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hn2)
    have hd : ¬ p ∣ n := fun h => hnp (Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega))
    simp only [T, y, hi, arg_other hp hd z u]
  rw [← sum_erase_add _ _ (mem_Icc.mpr ⟨hpr.one_le,hp⟩ : p ∈ Icc 1 K),
      he, ← add_assoc, Complex.add_re]
  have ht : theta G (a:ℂ) = ((theta G (a:ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [theta_ofReal_im G hG a]
  have hi : (idxP K p).val = p := Nat.mod_eq_of_lt (Nat.lt_succ_of_le hp)
  have ht' : T u p = (atom p (phase G a p) u : ℂ) := by
    unfold T y atom phase
    rw [hi, arg_self hp hpr, ht, Complex.ofReal_re]
    push_cast
    ring_nf
  rw [ht', Complex.ofReal_re]

theorem base_log (G : ℂ → ℂ) (hG : LG G) (a : ℝ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p ≤ K ∧ K < 2*p ∧ p.Prime) (hk : 0 < K)
    {H : ℝ} (hH : 1 ≤ H) (hv : 1 ≤ V P * H) :
    (∀ᵐ x ∂μ K, base G K a x ≠ 0) ∧
    Integrable (fun x => (max 0 (-Real.log ‖base G K a x‖))^2) (μ K) ∧
    (∫ x, (max 0 (-Real.log ‖base G K a x‖))^2 ∂μ K) ≤ 256 + 8 * Real.log (100*H)^2 := by
  have hc : Continuous (base G K a) := by unfold base F arg; fun_prop
  apply log_of_small hc hH
  apply small (Y := fun x => (base G K a x).re) (by fun_prop) P (phase G a)
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hk _ hH hv
  intro p hp
  exact base_single G hG a (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2

def upperPrimes (K : ℕ) := Nat.primesLE K \ Nat.primesLE (K / 2)

lemma upper_spec (K : ℕ) (p : ℕ) (hp : p ∈ upperPrimes K) :
    p ≤ K ∧ K < 2*p ∧ p.Prime := by
  obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨h3,h4⟩ := Nat.mem_primesLE.mp h1
  have h5 : ¬ p ≤ K / 2 := fun h => h2 (Nat.mem_primesLE.mpr ⟨h,h4⟩)
  exact ⟨h3, by omega, h4⟩

lemma var_lower (hk : 0 < K) (ht : (K:ℝ)/16 ≤
    Chebyshev.theta K - Chebyshev.theta (↑(K / 2 : ℕ))) :
    1 ≤ V (upperPrimes K) * (16 * h K) := by
  have hk' : 0 < (K:ℝ) := by positivity
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    ← sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.div_le_self K 2))] at ht
  have hs : (K:ℝ)/16 ≤ ∑ p ∈ upperPrimes K, 2 / (p:ℝ) * (h K * K) := by
    refine ht.trans (sum_le_sum fun p hp => ?_)
    obtain ⟨hle, -, hpr⟩ := upper_spec K p hp
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have hl : (p:ℝ) ≤ K := by exact_mod_cast hle
    have hh : 0 ≤ h K := Real.log_nonneg (by exact_mod_cast hk)
    apply (Real.log_le_log hp' hl).trans
    change h K ≤ _
    rw [div_mul_eq_mul_div, le_div_iff₀ hp']
    nlinarith
  rw [← sum_mul] at hs
  unfold V
  apply le_of_mul_le_mul_right _ hk'
  linarith

lemma theta_lower : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)*Real.log 2 - (n:ℝ)/8 ≤ Chebyshev.theta n := by
  have hl := (Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/32 by norm_num))
  have hp := (Chebyshev.isLittleO_psi_sub_theta_id.bound (show (0:ℝ) < 1/16 by norm_num))
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually hl,
    tendsto_natCast_atTop_atTop.eventually hp] with n hn h1 h2
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h1 h2
  have hlog : Real.log ((n:ℝ)+1) ≤ 2 * Real.log n := by
    rw [show 2 * Real.log n = Real.log ((n:ℝ)^2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by nlinarith)
  linarith [Chebyshev.psi_ge n, (le_abs_self _).trans h1, (le_abs_self _).trans h2]

lemma prime_choice : ∀ᶠ n : ℕ in atTop, ∃ K : ℕ, (K = 2*n ∨ K = 4*n) ∧
    0 < K ∧ 1 ≤ 16*h K ∧ 1 ≤ V (upperPrimes K) * (16*h K) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 theta_lower
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with n hn hn'
  have ha := hN (4*n) (by omega)
  have hb := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog] at hb
  have hbig : ∀ k : ℕ, 2 ≤ k → 1 ≤ 16 * h k := by
    intro k hk
    have hle : (2:ℝ) ≤ k := by exact_mod_cast hk
    unfold h
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hle, Real.log_two_gt_d9]
  by_cases hc : (↑(2*n : ℕ):ℝ)/16 ≤ Chebyshev.theta (↑(2*n : ℕ)) - Chebyshev.theta n
  · refine ⟨2*n, Or.inl rfl, by omega, hbig _ (by omega), var_lower (by omega) ?_⟩
    rwa [show 2*n / 2 = n by omega]
  · refine ⟨4*n, Or.inr rfl, by omega, hbig _ (by omega), var_lower (by omega) ?_⟩
    rw [show 4*n / 2 = 2*n by omega]
    push_cast at ha hc ⊢
    linarith [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n)]

theorem frequently_base_log : ∃ᶠ K : ℕ in atTop, ∀ (G : ℂ → ℂ), LG G → ∀ a : ℝ,
    (∀ᵐ x ∂μ K, base G K a x ≠ 0) ∧
    Integrable (fun x => (max 0 (-Real.log ‖base G K a x‖))^2) (μ K) ∧
    (∫ x, (max 0 (-Real.log ‖base G K a x‖))^2 ∂μ K) ≤
      256 + 8 * Real.log (100*(16*h K))^2 := by
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hn, hc⟩ := ((eventually_ge_atTop N).and prime_choice).exists
  obtain ⟨k, hk, h0, h1, hv⟩ := hc
  exact ⟨k, by omega, fun G hG a => base_log G hG a _ (upper_spec k) h0 h1 hv⟩

end Am16.Small
end

noncomputable section
namespace Am16.Small
open Chebyshev

lemma log_binom (n : ℕ) :
    Real.log (n.centralBinom : ℝ) =
      ∑ p ∈ Nat.primesLE (2*n), (n.centralBinom.factorization p:ℝ) * Real.log p := by
  have he : (∏ p ∈ Nat.primesLE (2*n), p ^ n.centralBinom.factorization p) = n.centralBinom := by
    refine Eq.trans ?_ n.prod_pow_factorization_centralBinom
    rw [Nat.primesLE_eq_filter_range]
    apply prod_filter_of_ne
    intro p _ h
    exact of_not_not fun hp => h (by rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero])
  conv_lhs => rw [← he, Nat.cast_prod]
  rw [Real.log_prod]
  · simp_rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have := (Nat.prime_of_mem_primesLE hp).pos
    positivity

lemma binom_gap (n : ℕ) (hn : 2 < n) :
    Chebyshev.theta n - Chebyshev.theta (↑(2*n / 3 : ℕ)) ≤ psi (↑(2*n : ℕ)) - Real.log (n.centralBinom : ℝ) := by
  let A := Nat.primesLE n \ Nat.primesLE (2*n / 3)
  let D (p : ℕ) : ℝ := (p.log (2*n):ℝ) * Real.log p -
    (n.centralBinom.factorization p:ℝ) * Real.log p
  rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log,
    ← sum_sdiff_eq_sub (Nat.primesLE_mono (show 2*n / 3 ≤ n by omega)),
    psi_eq_sum_mul_log_prime, log_binom, ← sum_sub_distrib]
  have hsub : A ⊆ Nat.primesLE (2*n) :=
    sdiff_subset.trans (Nat.primesLE_mono (by omega))
  have hl (p : ℕ) (hp : p ∈ Nat.primesLE (2*n)) : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
  calc
    _ ≤ ∑ p ∈ A, D p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
      obtain ⟨h3,h4⟩ := Nat.mem_primesLE.mp h1
      have h5 : ¬p ≤ 2*n / 3 := fun h => h2 (Nat.mem_primesLE.mpr ⟨h,h4⟩)
      unfold D
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn h3 (by omega),
        Nat.cast_zero, zero_mul, sub_zero]
      apply le_mul_of_one_le_left (hl _ (hsub hp))
      exact_mod_cast Nat.log_pos h4.one_lt (show p ≤ 2*n by omega)
    _ ≤ ∑ p ∈ Nat.primesLE (2*n), D p := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      unfold D
      apply sub_nonneg.mpr
      apply mul_le_mul_of_nonneg_right _ (hl p hp)
      exact_mod_cast (Nat.factorization_choose_le_log (n := 2*n) (k := n) (p := p))

lemma even_gap : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)/4 ≤ Chebyshev.theta (↑(2*n : ℕ)) - Chebyshev.theta n := by
  have hl := Real.isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/32 by norm_num)
  have hp := isLittleO_psi_sub_theta_id.bound (show (0:ℝ) < 1/16 by norm_num)
  obtain ⟨m, hm⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hp)
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 4,
    tendsto_natCast_atTop_atTop.eventually hl] with n hm' hn h1
  have h2 := hm (2*n) (by omega)
  simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2*n))] at h1 h2
  have h3 := binom_gap n (by omega)
  have h4 := theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (2*n / 3))
  have h5 : (4:ℝ)^n ≤ n * (n.centralBinom:ℝ) := by
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom n hn).le
  have h6 := Real.log_le_log (by positivity) h5
  have hn0 : 0 < n := by omega
  rw [Real.log_pow, Real.log_mul (by positivity) (by exact_mod_cast n.centralBinom_pos.ne')] at h6
  have h7 : 3 * (↑(2*n / 3 : ℕ):ℝ) ≤ 2 * (n:ℝ) := by exact_mod_cast (show 3*(2*n / 3) ≤ 2*n by omega)
  have h8 : (1.38:ℝ) ≤ Real.log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have h9 := (le_abs_self _).trans h2
  rw [Nat.cast_mul, Nat.cast_ofNat] at h9 h3 ⊢
  linarith [(le_abs_self _).trans h1, mul_le_mul_of_nonneg_right h7 (by linarith : 0 ≤ Real.log 4),
    mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg (α := ℝ) n)]

lemma eventually_var : ∀ᶠ K : ℕ in atTop, 0 < K ∧ 1 ≤ 16*h K ∧
    1 ≤ V (upperPrimes K) * (16*h K) := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 even_gap
  filter_upwards [eventually_ge_atTop (2*m), eventually_ge_atTop 2] with K h1 h2
  have hk : (2:ℝ) ≤ K := by exact_mod_cast h2
  refine ⟨by omega, ?_, var_lower (by omega) ?_⟩
  · unfold h
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hk, Real.log_two_gt_d9]
  · have h3 := hm (K / 2) (by omega)
    have h4 : (K:ℝ) ≤ 4 * (↑(K / 2 : ℕ):ℝ) := by exact_mod_cast (show K ≤ 4*(K/2) by omega)
    have h5 := theta_mono (show (↑(2*(K / 2) : ℕ):ℝ) ≤ K by exact_mod_cast Nat.mul_div_le K 2)
    linarith

theorem eventually_base_log : ∀ᶠ K : ℕ in atTop, ∀ (G : ℂ → ℂ), LG G → ∀ a : ℝ,
    (∀ᵐ x ∂μ K, base G K a x ≠ 0) ∧
    Integrable (fun x => (max 0 (-Real.log ‖base G K a x‖))^2) (μ K) ∧
    (∫ x, (max 0 (-Real.log ‖base G K a x‖))^2 ∂μ K) ≤
      256 + 8 * Real.log (100*(16*h K))^2 := by
  filter_upwards [eventually_var] with K hk G hG a
  exact base_log G hG a _ (upper_spec K) hk.1 hk.2.1 hk.2.2

end Am16.Small
end

noncomputable section
namespace Am16.Small

def angle0 (K : ℕ) (x : X K) (n : ℕ) : ℝ :=
  let P := (Finset.range (K+1)).filter Nat.Prime
  let r := n / (∏ p ∈ P, p ^ n.factorization p)
  let b := fun j : ℕ => x (Fin.ofNat (K+1) j)
  2 * Real.pi * ((∑ p ∈ P, (n.factorization p : ℝ) * b p) +
    if r = 1 then 0 else b r)

theorem angle0_eq {K n : ℕ} (x : X K) (hn : n ∈ Icc 1 K) :
    angle0 K x n = 2*π*arg K x n := by
  obtain ⟨hn1,hnK⟩ := mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  have hprod : (∏ p ∈ (range (K+1)).filter Nat.Prime, p ^ n.factorization p) = n := by
    refine Eq.symm ((Nat.prod_primeFactors_pow_factorization hn0).trans ?_)
    apply prod_subset
    · intro p hp
      obtain ⟨hpr,hd,-⟩ := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_dvd hn1 hd; omega), hpr⟩
    · intro p hp hne
      have hd : ¬ p ∣ n := fun h => hne (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,h,hn0⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]
  unfold angle0
  dsimp only
  rw [hprod, Nat.div_self hn1, ite_eq_left rfl, add_zero, arg, Finset.sum_fin_eq_sum_range]
  congr 1
  rw [sum_filter_of_ne]
  · apply sum_congr rfl
    intro i hi
    have hlt := mem_range.mp hi
    rw [dite_eq_left hlt]
    have he : Fin.ofNat (K+1) i = ⟨i,hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
    rw [he]
  · intro p _ hp
    exact of_not_not fun h => hp (by simp [Nat.factorization_eq_zero_of_not_prime _ h])

theorem base_eq (G : ℂ → ℂ) (K : ℕ) (a : ℝ) (x : X K) :
    base G K a x = rr K (a:ℂ) + ∑ n ∈ Icc 1 K,
      2 * Complex.cos (theta G (a:ℂ) + (angle0 K x n : ℂ) -
        (a:ℂ) * (Real.log n : ℂ)) / (Real.sqrt n : ℂ) := by
  unfold base F
  apply congrArg (rr K (a:ℂ) + ·)
  apply sum_congr rfl
  intro n hn
  have hi : (Fin.ofNat (K+1) n).val = n :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  simp only [hi, angle0_eq x hn]

end Am16.Small
end
