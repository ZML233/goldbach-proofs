import Conjectures.TriangleLogSaving.Fb13.FBBase

namespace FB
open Filter Finset
open Real (log)

private theorem log_scale {n t : ℕ} {δ : ℝ} (hd : 0 < δ)
    (hl : log 4 + log 4 / δ ≤ log n)
    (ht : 0 < t) (hn : 0 < n) (htn : n ≤ 4*t) :
    log n ≤ (1+δ) * log t := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu := Real.log_le_log hn' (show (n:ℝ) ≤ 4*t by exact_mod_cast htn)
  rw [Real.log_mul (by norm_num) ht'.ne'] at hu
  have hv : log 4 / δ ≤ log t := by linarith
  linarith [(div_le_iff₀ hd).mp hv]

private theorem plain_compare {n a b : ℕ} {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hl : log 4 + log 4 / δ ≤ log n) (ha : lo n ≤ a) (hb : b ≤ hi n) :
    psum n a b ≤ pcount n a b * (log n)^2 ∧
      pcount n a b * (log n)^2 ≤ (1+3*δ) * psum n a b := by
  let T := (Ioc a b).filter fun x => Nat.Prime x ∧ Nat.Prime (n-x)
  have hw : psum n a b = ∑ x ∈ T, log x * log (n-x : ℕ) := by
    unfold psum T
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h₁ : x.Prime <;> by_cases h₂ : (n-x).Prime <;> simp [theta,h₁,h₂]
  have hp : pcount n a b * (log n)^2 = ∑ _x ∈ T, (log n)^2 := by
    rw [sum_const, nsmul_eq_mul]
    rfl
  rw [hw, hp, mul_sum]
  have point (x : ℕ) (hx : x ∈ T) :
      log x * log (n-x : ℕ) ≤ (log n)^2 ∧
      (log n)^2 ≤ (1+3*δ) * (log x * log (n-x : ℕ)) := by
    obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp hx
    obtain ⟨hax,hxb⟩ := mem_Ioc.mp hm
    unfold lo at ha
    unfold hi at hb
    have hx' := h₁.one_lt
    have hy' := h₂.one_lt
    have hxn : x ≤ n := by omega
    have px : 0 < (x:ℝ) := by exact_mod_cast h₁.pos
    have py : 0 < ((n-x:ℕ):ℝ) := by exact_mod_cast h₂.pos
    have lx : 0 ≤ log x := Real.log_nonneg (by exact_mod_cast hx'.le)
    have ly : 0 ≤ log (n-x:ℕ) := Real.log_nonneg (by exact_mod_cast hy'.le)
    have ln : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hx'.le.trans hxn)
    rw [sq]
    constructor
    · exact mul_le_mul (Real.log_le_log px (Nat.cast_le.mpr hxn))
        (Real.log_le_log py (Nat.cast_le.mpr (Nat.sub_le n x))) ly ln
    · calc
        _ ≤ (1+δ)*log x * ((1+δ)*log (n-x:ℕ)) :=
          mul_le_mul (log_scale hd hl h₁.pos (h₁.pos.trans_le hxn) (by omega))
            (log_scale hd hl h₂.pos (h₁.pos.trans_le hxn) (by omega)) ln (by positivity)
        _ = (1+δ)^2 * (log x * log (n-x:ℕ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg lx ly)
  exact ⟨sum_le_sum fun x hx => (point x hx).1, sum_le_sum fun x hx => (point x hx).2⟩

theorem unweight (h : PrimeWeighted) : PrimePlain := by
  intro ε he
  let δ : ℝ := min (ε/7) 1
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := min_le_right _ _
  have hde : 7*δ ≤ ε := by linarith [show δ ≤ ε/7 from min_le_left _ _]
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h δ hd, (ht.eventually_ge_atTop (log 4 + log 4 / δ)).filter_mono
    typical_le] with n hw hl
  obtain ⟨S,hS,hW⟩ := hw
  refine ⟨S,hS,?_⟩
  intro a b ha hab hb
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hW a b ha hab hb)
  obtain ⟨hp,hq⟩ := plain_compare hd hd' hl ha hb
  have hs : 0 ≤ S := by linarith
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hbn : b ≤ n := by unfold hi at hb; omega
  have hm : S*((b:ℝ) - a) ≤ S*n :=
    mul_le_mul_of_nonneg_left ((sub_le_self _ (Nat.cast_nonneg a)).trans
      (Nat.cast_le.mpr hbn)) hs
  have hu : δ*S*n ≤ S*n :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs hd') hn
  have hw' : psum n a b ≤ 2*S*n := by linarith
  have hf : 7*δ*S*n ≤ ε*S*n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hde hs) hn
  have hz := mul_le_mul_of_nonneg_left hw' hd.le
  have hz' : 0 ≤ δ*S*n := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem prime_many (h : PrimePlain) : Many := by
  filter_upwards [h (1/20) (by norm_num),
    (eventually_ge_atTop (20:ℕ)).filter_mono typical_le] with n hw hn
  obtain ⟨S,hS,hW⟩ := hw
  have hab : lo n ≤ hi n := by unfold lo hi; omega
  have hm := (abs_le.mp (hW (lo n) (hi n) le_rfl hab le_rfl)).1
  change -(1/20*S*n) ≤ pc n * (log n)^2 - S*((hi n:ℝ) - lo n) at hm
  have hl : (n:ℝ) + 5*lo n ≤ 5*hi n := by
    exact_mod_cast (show n + 5*lo n ≤ 5*hi n by unfold lo hi; omega)
  have hs : 0 ≤ S := by linarith
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  linarith [mul_le_mul_of_nonneg_left hl hs, mul_le_mul_of_nonneg_right hS hn']

end FB
