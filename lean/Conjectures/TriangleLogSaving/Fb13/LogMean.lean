import Conjectures.TriangleLogSaving.Fb13.FBBase

noncomputable section
namespace FB
open Finset Filter
open Real (log)

private def lmF (N x : ℝ) := log (x / N) + 1
private def lmG (N x : ℝ) := x * log (x / N)

/- The two tangent inequalities for x log (x/N) will give a telescoping estimate. -/
private theorem lm_tangent {N x y : ℝ} (hN : 0 < N) (hx : 0 < x) (hy : 0 < y) :
    (y-x) * lmF N x ≤ lmG N y - lmG N x := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hy)) hy.le
  rw [Real.log_div hx.ne' hy.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hy.ne'] at h
  unfold lmF lmG
  rw [Real.log_div hx.ne' hN.ne', Real.log_div hy.ne' hN.ne']
  linarith only [h]

private theorem lm_range {N x : ℝ} (hN : 0 < N) (hx : N ≤ 8*x) (hx' : x ≤ N) :
    |lmF N x| ≤ 8 := by
  have hx0 : 0 < x := by linarith
  have h' := Real.log_le_sub_one_of_pos (div_pos hN hx0)
  rw [Real.log_div hN.ne' hx0.ne'] at h'
  have h'' := (div_le_iff₀ hx0).mpr hx
  have hu := Real.log_le_log hx0 hx'
  unfold lmF
  rw [Real.log_div hx0.ne' hN.ne']
  exact abs_le.mpr ⟨by linarith only [h',h''], by linarith only [hu]⟩

private theorem lm_nearby {N x y : ℝ} (hN : 0 < N) (hl : N ≤ 8*x)
    (hu : y ≤ N) (hxy : x ≤ y) (hgap : y ≤ x+1) :
    |lmG N y - lmG N x| ≤ 8 := by
  have hx : 0 < x := by linarith
  have hy := hx.trans_le hxy
  have hfx := (abs_le.mp (lm_range hN hl (hxy.trans hu))).1
  have hfy := (abs_le.mp (lm_range hN (by linarith) hu)).2
  have hd := sub_nonneg.mpr hxy
  apply abs_le.mpr
  constructor
  · linarith only [lm_tangent hN hx hy, mul_le_mul_of_nonneg_left hfx hd, hgap]
  · linarith only [lm_tangent hN hy hx, mul_le_mul_of_nonneg_left hfy hd, hgap]

private theorem lm_sum {N : ℝ} (hN : 0 < N) {a b : ℕ} (ha : 0 < (a:ℝ)) (hab : a ≤ b) :
    let d := (∑ x ∈ Ioc a b, lmF N x) - (lmG N b - lmG N a)
    0 ≤ d ∧ d ≤ lmF N b - lmF N a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hb0 := ha.trans_le (Nat.cast_le.mpr hb)
    have hb1 : 0 < (b:ℝ)+1 := by positivity
    dsimp only at ih ⊢
    rw [sum_Ioc_succ_top hb, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith only [ih.1, lm_tangent hN hb1 hb0]
    · linarith only [ih.2, lm_tangent hN hb0 hb1]

private theorem lm_cancel {N : ℝ} (hN : 0 < N) : lmG N (N/2) = lmG N (N/4) := by
  have h₂ : N/2/N = 1/2 := by field_simp
  have h₄ : N/4/N = (1/2:ℝ)^2 := by field_simp; ring
  unfold lmG
  rw [h₂, h₄, Real.log_pow, Nat.cast_ofNat]
  ring

private theorem lm_bounds {n : ℕ} (hn : 16 ≤ n) :
    (n:ℝ) ≤ 8 * lo n ∧ 4 * (lo n:ℝ) ≤ n ∧ (n:ℝ) ≤ 4 * lo n + 4 ∧
    2 * (hi n:ℝ) ≤ n ∧ (n:ℝ) ≤ 2 * hi n + 2 := by
  unfold lo hi
  repeat' constructor <;> exact_mod_cast (by omega)

/- Before rounding, the endpoint values of lmG agree. Each rounding costs at most
eight and switching to the discrete sum costs at most sixteen. -/
private theorem lm_window {n : ℕ} (hn : 16 ≤ n) :
    |∑ x ∈ window n, lmF n x| ≤ 32 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := lm_bounds hn
  have hn16 : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < (lo n:ℝ) := by linarith
  have hab : lo n ≤ hi n := by unfold lo hi; omega
  have hb := lm_nearby (x := hi n) (y := (n:ℝ)/2) hn'
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hl := lm_nearby (x := lo n) (y := (n:ℝ)/4) hn'
    h₁ (by linarith) (by linarith) (by linarith)
  rw [lm_cancel hn'] at hb
  have hfx := (abs_le.mp (lm_range (x := lo n) hn' h₁ (by linarith))).1
  have hfy := (abs_le.mp (lm_range (x := hi n) hn' (by linarith) (by linarith))).2
  have hs := lm_sum hn' ha hab
  unfold window
  apply abs_le.mpr
  constructor <;> linarith only [hs.1,hs.2,(abs_le.mp hb).1,(abs_le.mp hb).2,
    (abs_le.mp hl).1,(abs_le.mp hl).2,hfx,hfy]

/- Summation by parts on a single integer interval, with an increasing weight. -/
private theorem lm_abel {a b : ℕ} {M : ℝ} {f w : ℕ → ℝ} (hab : a ≤ b)
    (hf : ∀ k, a ≤ k → f k ≤ f (k+1))
    (hw : ∀ k, a ≤ k → k ≤ b → |∑ x ∈ Ioc a k, w x| ≤ M) :
    |(∑ x ∈ Ioc a b, w x * f x) - f b * (∑ x ∈ Ioc a b, w x)| ≤ (f b - f a) * M := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hi := ih (fun k h₁ h₂ => hw k h₁ (Nat.le_succ_of_le h₂))
    have hj := mul_le_mul_of_nonneg_left (hw b hb (Nat.le_succ _)) (sub_nonneg.mpr (hf b hb))
    rw [sum_Ioc_succ_top hb, sum_Ioc_succ_top hb]
    obtain ⟨hx,hy⟩ := abs_le.mp hi
    rw [← abs_of_nonneg (sub_nonneg.mpr (hf b hb)), ← abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (hf b hb))] at hj
    obtain ⟨hu,hv⟩ := abs_le.mp hj
    apply abs_le.mpr
    constructor <;> linarith only [hx,hy,hu,hv]

private def lmW (n : ℕ) (S : ℝ) (x : ℕ) :=
  (if x.Prime ∧ (n-x).Prime then (log n)^2 else 0) - S

private theorem lm_measure (n a b : ℕ) (S : ℝ) (hab : a ≤ b) :
    (∑ x ∈ Ioc a b, lmW n S x) = pcount n a b * (log n)^2 - S * (b - (a:ℝ)) := by
  unfold lmW pcount
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hab, mul_comm ((b:ℝ) - a)]

private theorem lm_identity (n : ℕ) (S : ℝ) :
    (∑ x ∈ window n, lmW n S x * lmF n x) =
    (log n)^2 * ((∑ x ∈ pairs n, log ((x:ℝ) / n)) + pc n) -
      S * (∑ x ∈ window n, lmF n x) := by
  simp only [lmW, sub_mul, ite_mul, zero_mul, sum_sub_distrib, ← sum_filter, ← mul_sum]
  unfold lmF pairs pc
  simp only [pairs, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]

/- Transform the interval counting error using the variation of lmF. -/
private theorem lm_discrepancy {n : ℕ} (hn : 16 ≤ n) {S M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ k, lo n ≤ k → k ≤ hi n →
      |pcount n (lo n) k * (log n)^2 - S * ((k:ℝ) - lo n)| ≤ M) :
    |∑ x ∈ window n, lmW n S x * lmF n x| ≤ 24 * M := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hab : lo n ≤ hi n := by unfold lo hi; omega
  have hab' : (lo n:ℝ) ≤ hi n := Nat.cast_le.mpr hab
  obtain ⟨h₁,_,_,h₄,_⟩ := lm_bounds hn
  have hfa := lm_range (x := lo n) hn0 h₁ (by linarith)
  have hfb := lm_range (x := hi n) hn0 (by linarith) (by linarith)
  have hm : ∀ k : ℕ, lo n ≤ k → lmF n k ≤ lmF n (k+1:ℕ) := by
    intro k hk
    have hk' : (lo n:ℝ) ≤ k := Nat.cast_le.mpr hk
    have hk0 : 0 < (k:ℝ) := by linarith
    exact add_le_add_left (Real.log_le_log (div_pos hk0 hn0)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hn0.le)) _
  have hw : ∀ k, lo n ≤ k → k ≤ hi n → |∑ x ∈ Ioc (lo n) k, lmW n S x| ≤ M := by
    intro k hk hk'
    rw [lm_measure n _ _ S hk]
    exact hd k hk hk'
  have ha := lm_abel (f := fun k => lmF n k) hab hm hw
  have hb := mul_le_mul hfb (hw _ hab le_rfl) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hb
  have hc : lmF n (hi n) - lmF n (lo n) ≤ 16 := by
    linarith only [(abs_le.mp hfa).1,(abs_le.mp hfb).2]
  have hd' := ha.trans (mul_le_mul_of_nonneg_right hc hM)
  unfold window
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hd').1,(abs_le.mp hd').2,
    (abs_le.mp hb).1,(abs_le.mp hb).2]

private theorem lm_mass {n : ℕ} (hn : 16 ≤ n) {S δ : ℝ} (hS : 0 < S) (hδ : δ ≤ 1/16)
    (hd : |pcount n (lo n) (hi n) * (log n)^2 - S * ((hi n:ℝ) - lo n)| ≤ δ*S*n) :
    S * n / 8 ≤ pc n * (log n)^2 := by
  have hn16 : (16:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨_,h₂,_,_,h₅⟩ := lm_bounds hn
  have hl : 3*(n:ℝ)/16 ≤ (hi n:ℝ) - lo n := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hl hS.le
  have h₂' := mul_le_mul_of_nonneg_right hδ (show 0 ≤ S*n by positivity)
  change |pc n * (log n)^2 - S * ((hi n:ℝ) - lo n)| ≤ δ*S*n at hd
  linarith only [h₁,h₂',(abs_le.mp hd).1]

private theorem lm_normalized {n : ℕ} (hn : 16 ≤ n) {S δ : ℝ} (hS : 0 < S)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (hnδ : 1 ≤ δ*n)
    (hd : ∀ k, lo n ≤ k → k ≤ hi n →
      |pcount n (lo n) k * (log n)^2 - S * ((k:ℝ) - lo n)| ≤ δ*S*n) :
    |lgMean n + 1| ≤ 448*δ := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hab : lo n ≤ hi n := by unfold lo hi; omega
  have hl := lm_mass hn hS hδ' (hd _ hab le_rfl)
  have hpos : 0 < pc n * (log n)^2 := lt_of_lt_of_le (by positivity) hl
  have hp := pos_of_mul_pos_left hpos (sq_nonneg _)
  have hu := lm_discrepancy hn (by positivity : 0 ≤ δ*S*n) hd
  rw [lm_identity] at hu
  have hw := mul_le_mul_of_nonneg_left (lm_window hn) hS.le
  rw [← abs_of_pos hS, ← abs_mul, abs_of_pos hS] at hw
  have hgap : |(log n)^2 * ((∑ x ∈ pairs n, log ((x:ℝ) / n)) + pc n)| ≤ 56*δ*S*n := by
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
      (abs_le.mp hw).1,(abs_le.mp hw).2,mul_le_mul_of_nonneg_left hnδ hS.le]
  have hid : pc n * (log n)^2 * (lgMean n + 1) =
      (log n)^2 * ((∑ x ∈ pairs n, log ((x:ℝ) / n)) + pc n) := by
    unfold lgMean
    field_simp
  rw [← hid, abs_mul, abs_of_pos hpos] at hgap
  apply (mul_le_mul_iff_right₀ hpos).mp
  exact hgap.trans (by linarith only [mul_le_mul_of_nonneg_left hl hδ.le])

theorem log_mean (h : PrimePlain) : LogMean := by
  intro ε hε
  let δ := min (ε/448) (1/16)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : ∀ᶠ n : ℕ in atTop, 1/δ ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h δ hδ, ht.filter_mono typical_le,
    (eventually_ge_atTop 16).filter_mono typical_le] with n hn ht' hn16
  obtain ⟨S,hS,hs⟩ := hn
  have hnδ := (div_le_iff₀' hδ).mp ht'
  have hmain := lm_normalized hn16 (S := S) (by linarith) hδ (min_le_right _ _) hnδ
    (fun k hk hk' => hs _ k le_rfl hk hk')
  exact hmain.trans (by linarith only [show δ ≤ ε/448 from min_le_left _ _])

end FB
end
