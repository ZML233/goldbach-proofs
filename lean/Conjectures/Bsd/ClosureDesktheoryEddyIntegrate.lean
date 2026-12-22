import Mathlib
namespace Eddy
open Real Finset
noncomputable section
def cut (a b : ℝ) := (a-b)/(a+b)
def ent (a b t : ℝ) :=
  (1+t)*log ((1+t)*(a+b)/(2*a)) + (1-t)*log ((1-t)*(a+b)/(2*b))
def F (a b t : ℝ) := ent a b (max t (cut a b))
lemma kl (x y k : ℝ) (hx : 0 < x) (hy : 0 < y) (hk : 0 < k) :
    x * log (y*k) - x * log (x*k) ≤ y - x := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne',mul_sub x, mul_sub x, mul_div_cancel₀ _ hx.ne',mul_one] at h
  rw [Real.log_mul hy.ne' hk.ne',Real.log_mul hx.ne' hk.ne']
  linarith
lemma bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) : -1 < cut a b ∧ cut a b < 0 := by
  have hp : 0 < a+b := by linarith
  unfold cut
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith
lemma start {a b : ℝ} (ha : 0 < a) (hab : a < b) : F a b (-1) = 0 := by
  have hb : 0 < b := by linarith
  have h : 0 < a+b := by linarith
  unfold F
  rw [max_eq_right (bounds ha hab).1.le]
  have e : (1+cut a b)*(a+b)/(2*a) = 1 := by unfold cut;field_simp;ring
  have f : (1-cut a b)*(a+b)/(2*b) = 1 := by unfold cut;field_simp;ring
  simp [ent,e,f]
lemma stop {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    F a b 0 = log ((a+b)^2/(4*a*b)) := by
  have hb : 0 < b := by linarith
  unfold F
  rw [max_eq_left (bounds ha hab).2.le]
  simp only [ent,add_zero,sub_zero,one_mul]
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp
  <;> ring
set_option maxHeartbeats 1200000 in
lemma upper {a b : ℝ} (ha : 0 < a) (hab : a < b) (s t : ℝ) (st : s < t) (ht : t ≤ 0) :
    F a b t - F a b s ≤ (t-s)*max 0 (log ((b/(1-t))/(a/(1+t)))) := by
  have hb : 0 < b := by linarith
  unfold F
  by_cases h : t ≤ cut a b
  · rw [max_eq_right h,max_eq_right (st.le.trans h),sub_self]
    exact mul_nonneg (sub_nonneg.mpr st.le) (le_max_left _ _)
  have ct := lt_of_not_ge h
  rw [max_eq_left ct.le]
  let r := max s (cut a b)
  have rs : s ≤ r := le_max_left _ _
  have rt : r ≤ t := max_le st.le ct.le
  have cr : cut a b ≤ r := le_max_right _ _
  have rc := (bounds ha hab).1
  have a1 : 0 < 1+r := by linarith
  have a2 : 0 < 1-r := by linarith
  have b1 : 0 < 1+t := by linarith
  have b2 : 0 < 1-t := by linarith
  have p := kl _ _ ((a+b)/(2*a)) a1 b1 (by positivity)
  have q := kl _ _ ((a+b)/(2*b)) a2 b2 (by positivity)
  rw [← mul_div_assoc, ← mul_div_assoc] at p q
  calc
    _ ≤ (t-r)*log ((b/(1-t))/(a/(1+t))) := by
      have e : (b/(1-t))/(a/(1+t)) = ((1+t)*(a+b)/(2*a))/((1-t)*(a+b)/(2*b)) := by
        field_simp
      rw [e,Real.log_div (by positivity) (by positivity)]
      change ent a b t - ent a b r ≤ _
      unfold ent
      linarith only [p,q]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr rt) |>.trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left rs t) (le_max_left _ _))
end
end Eddy
theorem eddyGrid (F g p : ℝ → ℝ) (hf : F (-1) = 0) (hp : ∀ t, 0 ≤ p t)
    (upper : ∀ s t, -1 ≤ s → s < t → t ≤ 0 → F t - F s ≤ (t-s)*g t)
    (lower : ∀ s t, -1 < s → s ≤ t → t ≤ 0 → p s + (t-s)*g s ≤ p t) :
    F 0 ≤ p 0 := by
  by_contra! h
  have hd := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (max (0:ℝ) (g 0 / (F 0 - p 0)))
  have np : 0 < (n:ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have nb : g 0 < (n:ℝ) * (F 0 - p 0) :=
    (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  let x := fun i : ℕ => -1 + (i:ℝ) / n
  have xm (i : ℕ) : -1 ≤ x i := le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) np.le)
  have xz (i : ℕ) (hi : i ≤ n) : x i ≤ 0 := by
    have a : (i:ℝ) / n ≤ 1 := (div_le_one np).mpr (by exact_mod_cast hi)
    unfold x
    linarith
  have step (i : ℕ) : x (i+1) - x i = 1/(n:ℝ) := by
    unfold x
    rw [Nat.cast_add,Nat.cast_one]
    ring
  have grid (i : ℕ) (hi : i ≤ n) (pi : 0 < i) : F (x i) ≤ p (x i) + 1/(n:ℝ)*g (x i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have up := upper (x i) (x (i+1)) (xm i)
        (sub_pos.mp (by rw [step]; exact one_div_pos.mpr np)) (xz _ hi)
      rw [step] at up
      by_cases a : i = 0
      · subst i
        rw [show x 0 = -1 by simp [x],hf] at up
        linarith only [up,hp (x 1)]
      have ip : 0 < i := Nat.pos_of_ne_zero a
      have pos : -1 < x i := lt_add_of_pos_right _ (div_pos (Nat.cast_pos.mpr ip) np)
      have lo := lower (x i) (x (i+1)) pos
        (sub_nonneg.mp (by rw [step]; exact (one_div_pos.mpr np).le)) (xz _ hi)
      rw [step] at lo
      linarith only [up,lo,ih (by omega) ip]
  have endpt := grid n le_rfl (Nat.cast_pos.mp np)
  rw [show x n = 0 by simp [x,div_self np.ne'],one_div,inv_mul_eq_div] at endpt
  have fin := (div_lt_iff₀ np).mpr (show g 0 < (F 0-p 0)*n by rwa [mul_comm])
  linarith only [fin,endpt]
theorem Conjectures.Bsd.ClosureDesktheoryEddyIntegrate : (by classical exact ∀ {I : Type} [Fintype I] (a b : I → ℝ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) (p : ℝ → ℝ), (∀ t, 0 ≤ p t) → (∀ s t, -1 < s → s ≤ t → t ≤ 0 → p s + (t - s) * (∑ i, max 0 (Real.log ((b i / (1 - s)) / (a i / (1 + s))))) ≤ p t) → (∑ i, Real.log ((a i + b i) ^ 2 / (4 * a i * b i))) ≤ p 0) := by
  classical
  intro I inst a b ha hab p hp low
  have h := eddyGrid (fun t => ∑ i, Eddy.F (a i) (b i) t)
    (fun t => ∑ i, max 0 (Real.log ((b i / (1 - t)) / (a i / (1 + t))))) p
    (Finset.sum_eq_zero fun i _ => Eddy.start (ha i) (hab i)) hp
    (by
      intro s t _ st ht
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Eddy.upper (ha i) (hab i) s t st ht) low
  exact le_trans (Finset.sum_le_sum fun i _ => (Eddy.stop (ha i) (hab i)).symm.le) h
