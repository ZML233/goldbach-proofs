import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Windows

/- Keep log p until after adding the signed expression. Every term in
   the pointwise upper bound is nonnegative, so a single log N suffices. -/
noncomputable section
namespace L2c07.Ordered
open Finset Filter LC07 L2c07.Pack
open scoped Classical

def scale (N : ℕ) : ℝ := sing N * (N:ℝ) / Real.log N
def avg (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ p ∈ inputs N, Real.log p * f (N-p)) / scale N
def count (N : ℕ) (l : Box) : ℝ := avg N (T l N)
def root (N : ℕ) : ℝ := avg N (fun _ => 1)

theorem base_eq (N : ℕ) : Real.log N * H N = scale N := by
  have f (x y : ℝ) : x * (y / x^2) = y / x := by
    by_cases h : x = 0
    · simp [h]
    field_simp
  exact f _ _

theorem count_nn (N : ℕ) (h : 0 < scale N) (l : Box) : 0 ≤ count N l := by
  unfold count avg T
  exact div_nonneg (sum_nonneg fun p _ =>
    mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)) h.le

theorem count_split (N : ℕ) (hn : 2 ≤ N) (pre post : Box) (a b c : ℝ)
    (_ha : 0.07 ≤ a) (hab : a < b) (hbc : b < c) (_hc : c ≤ 0.3328) :
    count N (pre ++ [(a,c)] ++ post) =
      count N (pre ++ [(a,b)] ++ post) + count N (pre ++ [(b,c)] ++ post) := by
  simp only [count,avg,← add_div,← sum_add_distrib,← mul_add]
  refine congrArg (· / scale N) (sum_congr rfl fun p _ => ?_)
  obtain ⟨he,hd⟩ := section_split N (N-p) hn a b c hab hbc
  obtain ⟨ht,hdis⟩ := tuples_split (pre.map (sectionAt N (N-p))) (post.map (sectionAt N (N-p))) _ _ hd
  simp only [T,List.map_append,List.map_cons,List.map_nil,he,ht,card_union_of_disjoint hdis,
    Nat.cast_add]

private theorem scalar (f : Box → ℝ) (x : ℝ) :
    signedRows (fun l => x * f l) = x * signedRows f := by
  unfold signedRows
  ring

set_option maxHeartbeats 1300000 in
private theorem linear (N : ℕ) (f : ℕ → Box → ℝ) :
    signedRows (fun l => (∑ p ∈ inputs N, f p l) / scale N) =
      (∑ p ∈ inputs N, signedRows (f p)) / scale N := by
  simp only [signedRows,div_eq_mul_inv,← sum_mul,sum_add_distrib,sum_sub_distrib,← mul_sum]
  ring

theorem log_rows {N : ℕ} (hn : 2 ≤ N) :
    signedRows (count N) + root N = avg N (score N) / 48 := by
  have h := linear N (fun p l => Real.log p * T l N (N-p))
  have hx (p : ℕ) : signedRows (fun l => Real.log p * T l N (N-p)) =
      Real.log p * (score N (N-p) / 48 - 1) := by
    rw [scalar (fun l => T l N (N-p)),row_eq hn]
  simp_rw [hx] at h
  change signedRows (count N) = _ at h
  rw [h]
  simp only [root,avg,mul_sub,mul_one,← mul_div_assoc,sum_sub_distrib,← sum_div]
  ring

theorem log_upper {N : ℕ} (hn : 1 < N) (he : Even N) :
    (∑ p ∈ inputs N, Real.log p * score N (N-p)) ≤
      Real.log N * (48 * (good N).card + 16000 * (squareCost N).card + penalty N) := by
  let bound (p : ℕ) :=
    (if p ∈ good N then (48:ℝ) else 0) +
    (if p ∈ squareCost N then (16000:ℝ) else 0) +
    ∑ c ∈ patterns, surcharge N p c
  have hpos (p : ℕ) : 0 ≤ bound p := by
    exact add_nonneg (add_nonneg (by split <;> norm_num) (by split <;> norm_num))
      (sum_nonneg fun _ _ => surcharge_nn _ _ _)
  have hpt (p : ℕ) (hp : p ∈ inputs N) : Real.log p * score N (N-p) ≤ Real.log N * bound p := by
    obtain ⟨h₁,h₂,_⟩ := info he hp
    exact (mul_le_mul_of_nonneg_left (point hn he hp) (Real.log_natCast_nonneg p)).trans
      (mul_le_mul_of_nonneg_right (Real.log_le_log (by exact_mod_cast h₂.pos)
        (Nat.cast_le.mpr h₁.le)) (hpos p))
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg N)
  unfold bound
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s:=inputs N) (t:=patterns)]
  refine add_le_add (add_le_add (sum_cap _ _ (by norm_num)) (sum_cap _ _ (by norm_num))) ?_
  exact sum_le_sum fun c _ => sum_cap _ _ (Nat.cast_nonneg (coeff c.2))

theorem count_of_logged
    (hr : ∀ᶠ N : ℕ in atTop, Even N → 16.04164 ≤ root N)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      -11.4999 - ε ≤ signedRows (count N))
    (hc : ∀ᶠ N : ℕ in atTop, Even N → penalty N / H N ≤ 97.18898)
    (hs : ∀ᶠ N : ℕ in atTop, ((squareCost N).card : ℝ) ≤ 1/100000000 * H N)
    (hp : ∀ N : ℕ, 1 < N → 0 < H N) : CubicStudy.CountBound := by
  intro η hη
  apply eventually_atTop.mp
  filter_upwards [hr,hm 0.00002 (by norm_num),hc,hs,eventually_gt_atTop 1]
    with N h₀ h₁ h₃ h₄ hn he
  have hpos := hp N hn
  have hl := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < N)
  have hb : 0 < scale N := by rw [← base_eq]; exact mul_pos hl hpos
  have lo : 48 * 4.5417 ≤ avg N (score N) := by
    linarith only [h₀ he,h₁ he,log_rows hn]
  have hlo : 48 * 4.5417 * H N ≤
      48 * (good N).card + 16000 * (squareCost N).card + penalty N := by
    apply (mul_le_mul_iff_right₀ hl).mp
    rw [mul_left_comm,base_eq]
    exact ((le_div_iff₀ hb).mp lo).trans (log_upper hn he)
  have hhi := (div_le_iff₀ hpos).mp (h₃ he)
  change (2516771/1000000-η) * theta N ≤ _
  rw [← scale_eq,good_eq]
  linarith only [hlo,hhi,h₄,hpos,mul_pos hη hpos]

end L2c07.Ordered
end
