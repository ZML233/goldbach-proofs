import Conjectures.TriangleLogSaving.By12.Geometry
import Conjectures.TriangleLogSaving.By12.Count
import Conjectures.TriangleLogSaving.By12.Patterns

noncomputable section
open scoped Classical
open Finset Filter
namespace BY
namespace Estimate
variable {n r k s : ℕ} {R q : ℝ}

private theorem one_bound (P : Finset ℕ) (v : Fin k → Lab r) :
    |corr P v| ≤ 1 := by
  rw [corr, abs_div, abs_of_nonneg (show 0 ≤ mass P k by unfold mass; positivity)]
  apply div_le_of_le_mul₀ (by unfold mass; positivity) (by norm_num)
  rw [one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [word, ch, apply_ite abs, abs_one, abs_neg, ite_self, sum_const, card_univ,
    nsmul_eq_mul, mul_one, mass, le_refl]

private theorem binom (h : s ≤ k) (hs : 1 ≤ s) (hR : 0 ≤ R)
    {D : ℝ} (hd : 0 ≤ D) (hq : Real.exp 1 * D * (k*R) ≤ q) :
    ((k.choose s : ℝ) * (D^2)^s * D^(k-s)) * ((s:ℝ)*R)^s ≤ D^k * q^s := by
  have hc : (k.choose s : ℝ) ≤ (Real.exp 1 / s * k)^s :=
    (single_le_sum (f := fun i => (k.choose i : ℝ)) (fun _ _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_self s))).trans (Real.sum_choose_le_exp_pow h)
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  calc
    _ ≤ ((Real.exp 1 / s * k)^s * (D^2)^s * D^(k-s)) * ((s:ℝ)*R)^s := by gcongr
    _ = D^(k-s) * (D * (Real.exp 1 * D * (k * R)))^s := by
      rw [mul_right_comm _ (D^(k-s)), mul_comm _ (D^(k-s)), ← mul_pow, ← mul_pow]
      congr 2
      field_simp
    _ = D^k * (Real.exp 1 * D * (k * R))^s := by
      rw [mul_pow D, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
    _ ≤ _ := by gcongr

def outside (H : Finset (Lab r)) (v : Fin k → Lab r) :=
  (univ.filter fun i => v i ∉ H).card

def rare (H : Finset (Lab r)) (R : ℝ) (v : Fin k → Lab r) (j : ℕ) : ℝ :=
  if outside H v = j+1 then (((j+1:ℕ):ℝ)*R)^(j+1) else 0

def cover (H : Finset (Lab r)) (L : ℕ) (R : ℝ) (v : Fin k → Lab r) : ℝ :=
  (if H.card < sizeD r ∧ L * outside H v ≤ k then 1 else 0) +
  if H.card = sizeD r then ∑ j ∈ range k, rare H R v j else 0

private theorem rare_nn (H : Finset (Lab r)) (hR : 0 ≤ R) (v : Fin k → Lab r) (j : ℕ) :
    0 ≤ rare H R v j := by
  unfold rare
  split <;> positivity

private theorem cover_nn (H : Finset (Lab r)) (L : ℕ) (hR : 0 ≤ R) (v : Fin k → Lab r) :
    0 ≤ cover H L R v := by
  unfold cover
  apply add_nonneg
  · split <;> norm_num
  split
  · exact sum_nonneg fun _ _ => rare_nn H hR v _
  exact le_rfl

private theorem rare_cost (H : Finset (Lab r)) (hc : H.card = sizeD r)
    (hR : 0 ≤ R) (hq : Real.exp 1 * sizeD r * (k*R) ≤ q) (j : ℕ) (hj : j ∈ range k) :
    (∑ v : Fin k → Lab r, rare H R v j) ≤ (sizeD r:ℝ)^k * q^(j+1) := by
  let s := j+1
  have hs : s ≤ k := Nat.succ_le_of_lt (mem_range.mp hj)
  have h := count_out H k s
  rw [hc] at h
  unfold rare outside
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((s:ℝ)*R)^s)).trans
    (binom hs (Nat.succ_pos j) hR (Nat.cast_nonneg _) hq)

private theorem geom_cost (hq : 0 ≤ q) (hsmall : q ≤ 1/2) (k : ℕ) :
    (∑ j ∈ range k, q^(j+1)) ≤ 2*q := by
  have h : (∑ j ∈ range k, q^j) ≤ 2 := by
    have hp := geom_sum_mul_neg q k
    have hn : 0 ≤ ∑ j ∈ range k, q^j := sum_nonneg (fun _ _ => by positivity)
    nlinarith only [hp, pow_nonneg hq k, mul_nonneg hn (sub_nonneg.mpr hsmall)]
  simp_rw [pow_succ]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right h hq

private theorem cover_cost (L : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcnt : ∀ H : Finset (Lab r), H.card < sizeD r →
      ((univ.filter fun v : Fin k → Lab r => L * outside H v ≤ k).card:ℝ) ≤ (sizeD r * ρ)^k)
    (hR : 0 ≤ R) (hq : 0 ≤ q) (hsmall : q ≤ 1/2)
    (hfit : Real.exp 1 * sizeD r * (k*R) ≤ q) (H : Finset (Lab r)) :
    (∑ v : Fin k → Lab r, cover H L R v) ≤ (sizeD r:ℝ)^k * (ρ^k + 2*q) := by
  unfold cover
  rw [sum_add_distrib, mul_add, ← mul_pow]
  apply add_le_add
  · by_cases h : H.card < sizeD r
    · simp only [h, true_and, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact hcnt H h
    · simp only [h, false_and, ite_false, sum_const_zero]
      positivity
  by_cases h : H.card = sizeD r
  · simp only [h, ite_true]
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ range k, (sizeD r:ℝ)^k * q^(j+1) :=
          sum_le_sum fun j hj => rare_cost H h hR hfit j hj
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (geom_cost hq hsmall k) (by positivity)
  simp only [h, ite_false, sum_const_zero]
  positivity


private theorem estimate_word (L T : ℕ) (hR : 0 < R)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hK : (k:ℝ) * R ≤ b^T)
    (hc : Cancel n k r R) (v : Fin k → Lab r)
    (hv : active v →
      (∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ T*m ∧ witness v m) ∨
      (∃ H : Finset (Lab r), H.card < sizeD r ∧ L * outside H v ≤ k) ∨
      (∃ H : Finset (Lab r), H.card = sizeD r ∧
        ∃ s : ℕ, 1 ≤ s ∧ outside H v = s ∧
          ∃ m : ℕ, m ≤ s ∧ s ≤ 2*m ∧ witness v m)) :
    expense (Q n) v ≤ b^k + ∑ H : Finset (Lab r), cover H L R v := by
  have hn : 0 ≤ ∑ H : Finset (Lab r), cover H L R v :=
    sum_nonneg fun H _ => cover_nn H L hR.le v
  have hsum (H : Finset (Lab r)) :
      cover H L R v ≤ ∑ G : Finset (Lab r), cover G L R v :=
    single_le_sum (f := fun G => cover G L R v) (fun G _ => cover_nn G L hR.le v) (mem_univ H)
  unfold expense
  split
  case isFalse => exact add_nonneg (by positivity) hn
  case isTrue h =>
    rcases hv h with ⟨m,hm,hmk,hk,hw⟩ | ⟨H,hH,hm⟩ | ⟨H,hH,s,hs,he,m,hms,hsm,hw⟩
    · apply le_add_of_le_of_nonneg _ hn
      calc
        _ ≤ ((m:ℝ)*R)^(2*m) := hc v m hm hw
        _ ≤ (b^T)^(2*m) := by
          apply pow_le_pow_left₀ (by positivity)
          exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk) hR.le).trans hK
        _ ≤ b^k := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one hb hb' (hk.trans (Nat.mul_le_mul_left T (by omega)))
    · apply le_add_of_nonneg_of_le (by positivity)
      refine (one_bound (Q n) v).trans (le_trans ?_ (hsum H))
      simp [cover, hH, hm, hH.ne]
    · apply le_add_of_nonneg_of_le (by positivity)
      apply le_trans _ (hsum H)
      have hsk : s ≤ k := by
        rw [← he]
        exact (card_filter_le _ _).trans_eq (by simp)
      have hsR : (s:ℝ)*R ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsk) hR.le).trans
          (hK.trans (pow_le_one₀ hb hb'))
      have hstep : |corr (Q n) v| ≤ ((s:ℝ)*R)^s := by
        calc
          _ ≤ ((m:ℝ)*R)^(2*m) := hc v m (by omega) hw
          _ ≤ ((s:ℝ)*R)^(2*m) := by gcongr
          _ ≤ ((s:ℝ)*R)^s := pow_le_pow_of_le_one (by positivity) hsR hsm
      unfold cover
      rw [ite_eq_left hH]
      apply le_add_of_nonneg_of_le (by split <;> norm_num)
      obtain _ | j := s
      · omega
      have hmem : j ∈ range k := mem_range.mpr hsk
      exact hstep.trans (le_trans (by rw [rare, ite_eq_left he])
        (single_le_sum (f := rare H R v) (fun i _ => rare_nn H hR.le v i) hmem))

private theorem card_words (r k : ℕ) :
    (Fintype.card (Fin k → Lab r) : ℝ) = ((sizeD r:ℝ)^2)^k := by
  have hc : Fintype.card (Lab r) = (sizeD r)^2 := by
    simp only [Lab, Bit, sizeD, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [← mul_pow, show 2 * 2 = 4 from rfl, sq]
  rw [Fintype.card_fun, hc, Fintype.card_fin]
  push_cast
  rfl

private theorem small_limit {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (ρ : ℝ)
    (hρ : 0 < ρ) (hr : ρ < 1) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1/2 ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (1/2:ℝ)^k + W*(ρ^k+2*q) < ε := by
  let q := min (1/2:ℝ) (ε/(4*W))
  have hq : 0 < q := by unfold q; positivity
  have hh : W * (2*q) < ε := by
    have h := (le_div_iff₀ (show 0 < 4*W by positivity)).mp
      (show q ≤ ε/(4*W) from min_le_right _ _)
    linarith
  refine ⟨q, hq, min_le_left _ _, ?_⟩
  have ha := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hr
  have ht := ha.add ((hb.add_const (2*q)).const_mul W)
  exact eventually_atTop.1 (ht.eventually (gt_mem_nhds (by simpa only [zero_add] using hh)))

theorem threshold (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∃ K : ℕ, ∀ n k : ℕ, K ≤ k → ∀ R : ℝ, 0 < R →
      (k:ℝ)*R ≤ t → Cancel n k r R →
      (∑ v : Fin k → Lab r, expense (Q n) v) < ε * (sizeD r : ℝ)^k := by
  obtain ⟨L,hL,ρ,hρ,hr,hcount⟩ := count_few r
  obtain ⟨T,K,_,hpat⟩ := classify_word (r := r) (fun _ hf => geom_bound hf) L hL
  let D := (sizeD r:ℝ)
  let W := (Fintype.card (Finset (Lab r)) : ℝ)
  have hD : (1:ℝ) ≤ D := by unfold D sizeD; norm_cast; exact Nat.one_le_pow _ _ (by decide)
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hw : 0 < W := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨q,hq,hq',K',hsmall⟩ := small_limit hw hε ρ hρ hr
  let b := 1/(2*D)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let t := min (b^T) (q/(Real.exp 1 * D))
  refine ⟨t, by unfold t; positivity, max K K', ?_⟩
  intro n k hk R hR ht hc
  obtain ⟨hk,hk'⟩ := max_le_iff.mp hk
  obtain ⟨h1,h2⟩ := le_min_iff.mp ht
  have hfit := (le_div_iff₀' (show 0 < Real.exp 1 * D by positivity)).mp h2
  have hcard : D^2*b = D*(1/2) := by unfold b; field_simp
  calc
    _ ≤ ∑ v : Fin k → Lab r, (b^k + ∑ H : Finset (Lab r), cover H L R v) :=
      sum_le_sum fun v _ => estimate_word L T hR hb.le hb' h1 hc v (hpat k hk v)
    _ ≤ (D^2)^k * b^k + W * (D^k * (ρ^k + 2*q)) := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card_words, sum_comm]
      apply add_le_add le_rfl
      calc
        _ ≤ ∑ _H : Finset (Lab r), D^k * (ρ^k + 2*q) := by
          refine sum_le_sum fun H _ => ?_
          exact cover_cost L ρ hρ.le (fun G hG => hcount G hG k) hR.le hq.le hq' hfit H
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ((1/2:ℝ)^k + W*(ρ^k+2*q)) * D^k := by
      rw [← mul_pow, hcard, mul_pow D]; ring
    _ < _ := mul_lt_mul_of_pos_right (hsmall k hk') (pow_pos hd k)

end Estimate
end BY
end
