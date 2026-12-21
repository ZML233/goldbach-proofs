import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Model
noncomputable section
open MeasureTheory Filter Finset V17
open scoped Classical
namespace V16

def node (K j i : ℕ) := center K j - 6 + 12 * (i:ℝ) * d K

lemma center_range {K j : ℕ} (hk : 0 < K) (hj : j < K) :
    t K ≤ center K j ∧ center K j ≤ t K + 6*K := by
  have h1 : (j:ℝ)+1 ≤ K := by exact_mod_cast hj
  obtain ⟨h2,h3⟩ := geo_lam_bounds hk
  unfold center
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith))
  · nlinarith

lemma node_range {K j i : ℕ} (hk : 0 < K) (hj : j < K) (hq : 0 < Q K) (hi : i < Q K) :
    interval K (node K j i) := by
  have hq' : 0 < (Q K : ℝ) := by positivity
  have hi' : (i:ℝ) ≤ Q K := Nat.cast_le.mpr hi.le
  obtain ⟨h1,h2⟩ := center_range hk hj
  have ht : (i:ℝ) * d K ≤ 1 := by
    rw [d, ← div_eq_mul_inv, div_le_iff₀ hq', one_mul]; exact hi'
  have hd : 0 ≤ d K := by unfold d; positivity
  unfold interval node
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd]

lemma node_near {K j : ℕ} {z : ℂ} (hk : 0 < K) (hq : 0 < Q K) (hb : bump K j z ≠ 0) :
    ∃ i ∈ range (Q K), |z.re - node K j i| ≤ 100*d K := by
  have hl := geo_lam_bounds hk
  have hm : |z.re-center K j| < 6 := by
    have ha : |(z.re-center K j)/lam K| < 1 := by
      by_contra ha
      exact hb (ite_eq_right ha)
    rw [abs_div, abs_of_pos (by linarith [hl.1] : 0 < lam K),
      div_lt_iff₀ (by linarith [hl.1] : 0 < lam K)] at ha
    linarith [hl.2]
  let r := (z.re-center K j+6)*Q K/12
  have hq' : 0 < (Q K:ℝ) := by positivity
  have hr : 0 ≤ r := by
    unfold r
    exact div_nonneg (mul_nonneg (by linarith [(abs_lt.mp hm).1]) hq'.le) (by norm_num)
  have hr' : r < Q K := by
    unfold r
    nlinarith [(abs_lt.mp hm).2]
  refine ⟨⌊r⌋₊,mem_range.mpr (Nat.floor_lt hr |>.mpr hr'),?_⟩
  unfold node d
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, abs_le]
  have h1 := Nat.floor_le hr
  have h2 := Nat.lt_floor_add_one r
  unfold r at h1 h2
  constructor <;> field_simp <;> linarith

lemma weight_le (K j : ℕ) (l : ℝ) (z : ℂ) : ‖weight K j l z‖ ≤ 10 := by
  rw [weight,exp_decompose,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_mul, show ‖e (l*z.re)‖ = 1 by simp [e,Complex.norm_exp]]
  rw [mul_one, mul_assoc, ← abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (by rw [abs_of_nonneg (bump_mem K j z).1]; exact (bump_mem K j z).2)).trans
    (damp_abs_le _)

lemma diag_nodes {G : ℂ → ℂ} {K j : ℕ} {x : X K} {s : Finset ℂ} {l : ℝ}
    (hk : 0 < K) (hh : 1 ≤ h K) (hq : 0 < Q K) (hl : baseL K ≤ l) (hs : covers G K x s) :
    diag K j l (F G K x) ≤ 100 * ∑ i ∈ range (Q K),
      ∑ z ∈ s with |z.re - node K j i| ≤ 100*d K, (ordZ G K x z:ℝ) := by
  let b := fun (z : ℂ) => (ordZ G K x z : ℝ)*‖weight K j l z‖^2
  have he : diag K j l (F G K x) = ∑ z ∈ s, b z := by
    change ∑ᶠ z ∈ roots G K x l, b z = _
    apply finsum_cond_eq_sum_of_cond_iff
    intro z hz
    rw [hs z]
    have h₁ : 0 < baseL K := by unfold baseL; linarith
    have h₂ := h₁.trans_le hl
    have hc : |l*z.im| ≤ 2 := by
      by_contra! h
      have h0 : cut (l*z.im) = 0 := by
        rw [cut,ite_eq_right (by linarith : ¬ |l*z.im| ≤ 1),ite_eq_right (by linarith : ¬ |l*z.im| < 2)]
      exact hz (by simp [b,weight,h0])
    have hc' : |baseL K*z.im| ≤ 2 := by
      refine le_trans ?_ hc
      rw [abs_mul,abs_mul,abs_of_pos h₁,abs_of_pos h₂]
      exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
    simp only [roots,Set.mem_ofPred_eq,hc,hc',true_and]
  simp_rw [he,sum_filter]
  rw [sum_comm (s := range (Q K)), mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases hb : bump K j z = 0
  · have hz : b z = 0 := by simp [b,weight,hb]
    rw [hz]
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => by split <;> positivity)
  obtain ⟨i,hi,hz⟩ := node_near hk hq hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun k => if |z.re-node K j k| ≤ 100*d K then
      (ordZ G K x z:ℝ) else 0) (fun k _ => by split <;> positivity) hi) (by norm_num))
  rw [ite_eq_left hz,mul_comm (100:ℝ)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (weight_le K j l z) 2).trans
    (by norm_num)) (Nat.cast_nonneg _)

def Major {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (A : Y → ℝ) (B : ℝ) :=
  ∃ U : Y → ℝ, Integrable U ν ∧ (∫ x, U x ∂ν) ≤ B ∧ ∀ᵐ x ∂ν, A x ≤ U x

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

lemma major_sum {ι : Type*} (s : Finset ι) (A : ι → Y → ℝ) {B : ℝ}
    (ha : ∀ i ∈ s, Major ν (A i) B) :
    Major ν (fun x => ∑ i ∈ s, A i x) (s.card * B) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,integrable_zero _ _ _,by simp,?_⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨u,hu,he,hb⟩ := ha i (mem_insert_self _ _)
    obtain ⟨v,hv,hf,hc⟩ := ih fun k hk => ha k (mem_insert_of_mem hk)
    refine ⟨fun x => u x + v x,hu.add hv,?_,?_⟩
    · rw [integral_add hu hv,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith
    · filter_upwards [hb,hc] with x hx hy
      rw [sum_insert hi]
      exact add_le_add hx hy

lemma major_mul {A : Y → ℝ} {B c : ℝ} (ha : Major ν A B) (hc : 0 ≤ c) :
    Major ν (fun x => c * A x) (c * B) := by
  obtain ⟨U,hu,he,hb⟩ := ha
  refine ⟨_,hu.const_mul c,?_,?_⟩
  · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left he hc
  · filter_upwards [hb] with x hx
    exact mul_le_mul_of_nonneg_left hx hc

lemma major_le {A D : Y → ℝ} {B E : ℝ} (ha : Major ν A B)
    (had : ∀ x, D x ≤ A x) (hbe : B ≤ E) : Major ν D E := by
  obtain ⟨u,hu,he,hb⟩ := ha
  refine ⟨u, hu, he.trans hbe, ?_⟩
  filter_upwards [hb] with x hx
  exact (had x).trans hx

lemma major_mean [IsProbabilityMeasure ν] {U : Y → ℝ} {r : ℝ} (hr : 0 < r)
    (hu : Integrable U ν) (hu2 : Integrable (fun x => U x ^ 2) ν)
    (he : (∫ x, U x ^ 2 ∂ν) ≤ 10^12 * r^2) :
    (∫ x, U x ∂ν) ≤ 10^12 * r := by
  have ht : (∫ x, 2*r*U x ∂ν) ≤ ∫ x, U x ^ 2 + r^2 ∂ν :=
    integral_mono (hu.const_mul _) (hu2.add (integrable_const _)) fun x => by
      change 2*r*U x ≤ U x^2 + r^2
      nlinarith [sq_nonneg (U x-r)]
  rw [integral_const_mul,integral_add hu2 (integrable_const _),integral_const,
      probReal_univ,one_smul] at ht
  apply le_of_mul_le_mul_left _ hr
  nlinarith only [ht,he,sq_nonneg r]

lemma diag_major {G : ℂ → ℂ} {K : ℕ} {l : ℝ}
    (hk : 0 < K) (hh : 1 ≤ h K) (hq : 0 < Q K) (hl : baseL K ≤ l)
    (hc : Count G K) (hf : ∀ x, (roots G K x (baseL K)).Finite) (g : ℕ → ℝ) :
    Major (μ K) (fun x => ∑ j ∈ range K, diag K j l (f G K g x)) (10^14*K*h K) := by
  let s := fun x => (hf (xg K x g)).toFinset
  have hs (x) : covers G K (xg K x g) (s x) := fun z => by simp [s]
  let u := fun j i x => ∑ z ∈ s x with |z.re - node K j i| ≤ 100*d K,
    (ordZ G K (xg K x g) z:ℝ)
  have hr : 0 < rad K := by
    have hh' : 0 < h K := by linarith
    unfold rad d
    positivity
  have hm (j) (hj : j ∈ range K) (i) (hi : i ∈ range (Q K)) :
      Major (μ K) (u j i) (10^12*rad K) := by
    obtain ⟨J,hJ,hJ2,he,hb⟩ := hc g _ (node_range hk (mem_range.mp hj) hq (mem_range.mp hi))
    refine ⟨J,hJ,major_mean hr hJ hJ2 he,?_⟩
    filter_upwards [hb] with x hx
    exact hx (s x) (hs x)
  have ht (j) (hj : j ∈ range K) := major_mul (major_sum _ (u j) (hm j hj))
    (by norm_num : (0:ℝ) ≤ 100)
  refine major_le (major_sum (range K) _ ht) ?_ ?_
  · intro x
    exact sum_le_sum fun j _ => diag_nodes hk hh hq hl (hs x)
  · rw [card_range,card_range,rad,d]
    have hq' : (Q K:ℝ) ≠ 0 := by positivity
    exact le_of_eq (by field_simp; norm_num)
end V16
end
