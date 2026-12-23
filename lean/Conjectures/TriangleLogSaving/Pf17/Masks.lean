import Conjectures.TriangleLogSaving.Pf17.Setup

-- Same
noncomputable section
namespace PF
open scoped Classical

/-- Taking the sign of each coefficient turns the absolute sum into a single
inner product. Its energy is bounded by the entrywise absolute Gram sum. -/
theorem base_energy (N Q : Finset ℕ) (v : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    (∑ n ∈ N, |ip Q g (v n)|)^2 ≤
    ip Q g g * (∑ n ∈ N, ∑ m ∈ N, |ip Q (v n) (v m)|) := by
  let e (n : ℕ) : ℝ := if 0 ≤ ip Q g (v n) then 1 else -1
  let w (q : ℕ) : ℝ := ∑ n ∈ N, e n * v n q
  have he (n : ℕ) : |e n| = 1 := by
    unfold e
    split <;> simp
  have hw (f : ℕ → ℝ) : ip Q f w = ∑ n ∈ N, e n * ip Q f (v n) := by
    simp only [ip, w, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun q _ => mul_left_comm _ _ _
  have hgw : ip Q g w = ∑ n ∈ N, |ip Q g (v n)| := by
    rw [hw]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : 0 ≤ ip Q g (v n)
    · simp only [e, ite_eq_left h, one_mul, abs_of_nonneg h]
    · simp only [e, ite_eq_right h, neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hww : ip Q w w ≤ ∑ n ∈ N, ∑ m ∈ N, |ip Q (v n) (v m)| := by
    rw [hw]
    refine Finset.sum_le_sum fun n _ => ?_
    have hc : ip Q w (v n) = ip Q (v n) w :=
      Finset.sum_congr rfl fun q _ => mul_comm _ _
    rw [hc, hw, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    exact (le_abs_self _).trans (by rw [abs_mul, abs_mul, he, he, one_mul, one_mul])
  have hg : 0 ≤ ip Q g g := Finset.sum_nonneg fun q _ => mul_self_nonneg _
  rw [← hgw]
  apply le_trans _ (mul_le_mul_of_nonneg_left hww hg)
  simpa only [ip, sq] using Finset.sum_mul_sq_le_sq_mul_sq Q g w

private theorem same_split (N : Finset ℕ) (u : ℕ → Finset ℕ) (p : ℕ)
    (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ N.filter (fun i => p ∈ u i), ∑ m ∈ N.filter (fun i => p ∈ u i), F n m) +
    (∑ n ∈ N.filter (fun i => p ∉ u i), ∑ m ∈ N.filter (fun i => p ∉ u i), F n m) =
    ∑ n ∈ N, ∑ m ∈ N, if p ∈ u n ↔ p ∈ u m then F n m else 0 := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : p ∈ u n <;> simp [hn]

private theorem same_average (N T : Finset ℕ) (hT : T.Nonempty) (u : ℕ → Finset ℕ)
    (F : ℕ → ℕ → ℝ) :
    (∑ p ∈ T, ∑ n ∈ N, ∑ m ∈ N, if p ∈ u n ↔ p ∈ u m then F n m else 0) =
    (T.card:ℝ) * ∑ n ∈ N, ∑ m ∈ N, share T (same T (u n) (u m)) * F n m := by
  have ht : (T.card:ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, share, mul_div_cancel₀ _ ht]
  rfl

/-- Average the two-class energy bound over one coordinate at a time.
Repeating the split allows the coordinates to be sampled with replacement. -/
theorem same_energy (N Q T : Finset ℕ) (hT : T.Nonempty) (v : ℕ → ℕ → ℝ)
    (g : ℕ → ℝ) (u : ℕ → Finset ℕ) (t : ℕ) :
    (∑ n ∈ N, |ip Q g (v n)|)^2 ≤ (2:ℝ)^t * ip Q g g *
      (∑ n ∈ N, ∑ m ∈ N, (share T (same T (u n) (u m)))^t * |ip Q (v n) (v m)|) := by
  induction t generalizing N with
  | zero => simpa only [pow_zero, one_mul] using base_energy N Q v g
  | succ t ih =>
    let F (n m : ℕ) := (share T (same T (u n) (u m)))^t * |ip Q (v n) (v m)|
    have step (p : ℕ) (_ : p ∈ T) :
        (∑ n ∈ N, |ip Q g (v n)|)^2 ≤ (2:ℝ)^(t+1) * ip Q g g *
          ∑ n ∈ N, ∑ m ∈ N, if p ∈ u n ↔ p ∈ u m then F n m else 0 := by
      rw [← same_split, ← Finset.sum_filter_add_sum_filter_not N (fun i => p ∈ u i)]
      apply le_trans add_sq_le
      apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (ih _) (ih _)) (by norm_num))
      rw [← mul_add, pow_succ', mul_assoc, mul_assoc, mul_assoc]
    have h := Finset.sum_le_sum step
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, same_average N T hT u F,
      mul_left_comm _ (T.card:ℝ)] at h
    have ht : 0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
    apply (le_of_mul_le_mul_left h ht).trans
    apply le_of_eq
    congr 1
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [pow_succ', mul_assoc]

end PF
end

-- Avoid
noncomputable section
namespace PF

private theorem swap_avoid (T N : Finset ℕ) (u : ℕ → Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ T, ∑ n ∈ N.filter (fun n => p ∉ u n), f p n) =
      ∑ n ∈ N, ∑ p ∈ T.filter (fun p => p ∉ u n), f p n := by
  simp only [Finset.sum_filter]
  exact Finset.sum_comm

private theorem avoid_one (N T : Finset ℕ) (hT : T.Nonempty)
    (u : ℕ → Finset ℕ) (hu : ∀ n ∈ N, 3 * (u n).card ≤ 2 * T.card)
    (f : ℕ → ℝ) (hf : ∀ n ∈ N, 0 ≤ f n) :
    ((1:ℝ)/3)^2 * (∑ n ∈ N, f n)^2 ≤
      (∑ p ∈ T, (∑ n ∈ N.filter (fun n => p ∉ u n), f n)^2) / T.card := by
  have hpos : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hmean : (T.card : ℝ) * (1/3 * ∑ n ∈ N, f n) ≤
      ∑ p ∈ T, ∑ n ∈ N.filter (fun n => p ∉ u n), f n := by
    rw [swap_avoid, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [← Finset.sdiff_eq_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hf n hn)
    have hb : T.card ≤ 3 * (T \ u n).card := by
      have := Finset.card_sdiff_add_card_inter T (u n)
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := u n))
      have := hu n hn
      omega
    have hc : (T.card : ℝ) ≤ 3 * ((T \ u n).card : ℝ) := by exact_mod_cast hb
    linarith
  have hn : 0 ≤ ∑ n ∈ N, f n := Finset.sum_nonneg hf
  apply (le_div_iff₀ hpos).mpr
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ((T.card : ℝ) * (1/3 * ∑ n ∈ N, f n))^2 := by ring
    _ ≤ (∑ p ∈ T, ∑ n ∈ N.filter (fun n => p ∉ u n), f n)^2 :=
      pow_le_pow_left₀ (by positivity) hmean _
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

private theorem avoid_pairs (N T : Finset ℕ) (u : ℕ → Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ T, ∑ n ∈ N.filter (fun n => p ∉ u n),
      ∑ m ∈ N.filter (fun m => p ∉ u m), f n m) / T.card =
    ∑ n ∈ N, ∑ m ∈ N, share T (avoid T (u n) (u m)) * f n m := by
  rw [swap_avoid, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [swap_avoid, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, share, avoid, div_mul_eq_mul_div]

/-- Each random coordinate retains a row with probability at least one third.
The weight on a pair is the probability that all coordinates retain both rows. -/
theorem avoid_energy (N Q T : Finset ℕ) (hT : T.Nonempty)
    (v : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (u : ℕ → Finset ℕ) (t : ℕ)
    (hu : ∀ n ∈ N, 3 * (u n).card ≤ 2 * T.card) :
    ((1:ℝ)/3)^(2*t) * (∑ n ∈ N, |ip Q g (v n)|)^2 ≤
      ip Q g g * (∑ n ∈ N, ∑ m ∈ N,
        (share T (avoid T (u n) (u m)))^t * |ip Q (v n) (v m)|) := by
  induction t generalizing N with
  | zero => simpa only [Nat.mul_zero, pow_zero, one_mul] using base_energy N Q v g
  | succ t ih =>
    let rows (p : ℕ) := N.filter (fun n => p ∉ u n)
    let pair (n m : ℕ) :=
      (share T (avoid T (u n) (u m)))^t * |ip Q (v n) (v m)|
    calc
      _ = ((1:ℝ)/3)^(2*t) * (((1:ℝ)/3)^2 * (∑ n ∈ N, |ip Q g (v n)|)^2) := by
        rw [Nat.mul_succ, pow_add, mul_assoc]
      _ ≤ ((1:ℝ)/3)^(2*t) * ((∑ p ∈ T, (∑ n ∈ rows p, |ip Q g (v n)|)^2) /
          T.card) := mul_le_mul_of_nonneg_left
            (avoid_one N T hT u hu _ (fun _ _ => abs_nonneg _)) (by positivity)
      _ = (∑ p ∈ T, ((1:ℝ)/3)^(2*t) * (∑ n ∈ rows p, |ip Q g (v n)|)^2) /
          T.card := by rw [← mul_div_assoc, Finset.mul_sum]
      _ ≤ (∑ p ∈ T, ip Q g g * (∑ n ∈ rows p, ∑ m ∈ rows p, pair n m)) / T.card := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) (by positivity)
        exact ih (rows p) fun n hn => hu n (Finset.mem_filter.mp hn).1
      _ = ip Q g g * (∑ n ∈ N, ∑ m ∈ N, share T (avoid T (u n) (u m)) * pair n m) := by
        rw [← Finset.mul_sum, mul_div_assoc, avoid_pairs N T u pair]
      _ = _ := by simp only [pair, pow_succ', mul_assoc]

end PF
end

-- Low
noncomputable section
namespace PF

theorem ip_window_le (X : ℕ) {f g : ℕ → ℝ}
    (hf : ∀ q, |f q| ≤ 1) (hg : ∀ q, |g q| ≤ 1) :
    |ip (window X) f g| ≤ 2*(X:ℝ) := by
  unfold ip
  calc
    _ ≤ ∑ q ∈ window X, |f q * g q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ window X, (1:ℝ) := by
      refine Finset.sum_le_sum fun q _ => ?_
      rw [abs_mul]
      exact (mul_le_mul (hf q) (hg q) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
    _ = _ := by simp [window]

theorem abs_v2_le (n d : ℕ) (U : Finset ℕ) (x : ℕ) : |v2 n d U x| ≤ 1 := by
  unfold v2
  split <;> simp [chi, abs_pow]

private theorem low_power (t : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (9*r)^(8*t) ≤ ((2:ℝ)^t)^32 := by
  calc
    _ ≤ ((2:ℝ)^4)^(8*t) := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by rw [← pow_mul, ← pow_mul, show 4*(8*t) = t*32 by omega]

private theorem low_avoid_power {T V W : Finset ℕ} (hT : T.Nonempty)
    (hV : V ⊆ T) (hW : W ⊆ T) (h : ¬20 * (V ∪ W).card ≤ 19 * T.card) (t : ℕ) :
    (9 * share T (avoid T V W))^(8*t) ≤ 1 / ((2:ℝ)^t)^8 := by
  have ht : 0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have he : avoid T V W = T \ (V ∪ W) := by
    ext p
    simp [avoid, not_or]
  have hc : 20 * (avoid T V W).card ≤ T.card := by
    rw [he, Finset.card_sdiff_of_subset (Finset.union_subset hV hW)]
    omega
  have hc' : 20 * ((avoid T V W).card:ℝ) ≤ T.card := by exact_mod_cast hc
  have hs : 9 * share T (avoid T V W) ≤ 1 / 2 := by
    rw [share, ← mul_div_assoc, div_le_iff₀ ht]
    linarith
  calc
    _ ≤ ((1:ℝ)/2)^(8*t) := pow_le_pow_left₀ (by unfold share; positivity) hs _
    _ = _ := by rw [one_div, inv_pow, Nat.mul_comm, pow_mul, one_div]

private theorem low_bound_pair {T V W : Finset ℕ} (hT : T.Nonempty)
    (hV : V ⊆ T) (hW : W ⊆ T) (X t : ℕ) {z : ℝ} (hz : |z| ≤ 2*X) :
    (9 * share T (avoid T V W))^(8*t) * |z| ≤
      ((2:ℝ)^t)^32 * (if 20 * (V ∪ W).card ≤ 19 * T.card then |z| else 0) +
        2*X / ((2:ℝ)^t)^8 := by
  split
  · have hs : share T (avoid T V W) ≤ 1 := by
      exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
    exact (mul_le_mul_of_nonneg_right
      (low_power t (by unfold share; positivity) hs) (abs_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  · rename_i h
    rw [mul_zero, zero_add]
    apply le_trans (mul_le_mul (low_avoid_power hT hV hW h t) hz (abs_nonneg _) (by positivity))
    rw [one_div, inv_mul_eq_div]

private theorem rescale_avoid (N Q T : Finset ℕ) (hT : T.Nonempty)
    (v : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (u : ℕ → Finset ℕ) (t : ℕ)
    (hu : ∀ n ∈ N, 3 * (u n).card ≤ 2 * T.card) :
    (∑ n ∈ N, |ip Q g (v n)|)^2 ≤
      ip Q g g * (∑ n ∈ N, ∑ m ∈ N,
        (9 * share T (avoid T (u n) (u m)))^t * |ip Q (v n) (v m)|) := by
  have h := mul_le_mul_of_nonneg_left (avoid_energy N Q T hT v g u t hu)
    (show 0 ≤ (9:ℝ)^t by positivity)
  have hpow : (9:ℝ)^t * (1/3)^(2*t) = 1 := by rw [pow_mul, ← mul_pow]; norm_num
  rw [← mul_assoc, hpow, one_mul, mul_left_comm _ (ip Q g g)] at h
  simpa only [Finset.mul_sum, mul_pow, mul_assoc] using h

private theorem low_double {N : Finset ℕ} {X H : ℝ} (hN : (N.card:ℝ) ≤ X)
    (hH : 0 < H) {F G : ℕ → ℕ → ℝ}
    (hG : (∑ n ∈ N, ∑ m ∈ N, G n m) ≤ X^3/H^40)
    (hF : ∀ n ∈ N, ∀ m ∈ N, F n m ≤ H^32 * G n m + 2*X/H^8) :
    (∑ n ∈ N, ∑ m ∈ N, F n m) ≤ 3*X^3/H^8 := by
  have hX : 0 ≤ X := le_trans (by positivity) hN
  calc
    _ ≤ ∑ n ∈ N, ∑ m ∈ N, (H^32 * G n m + 2*X/H^8) :=
      Finset.sum_le_sum fun n hn => Finset.sum_le_sum (hF n hn)
    _ = H^32 * (∑ n ∈ N, ∑ m ∈ N, G n m) +
        (N.card:ℝ) * ((N.card:ℝ) * (2*X/H^8)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ H^32 * (X^3/H^40) + X * (X * (2*X/H^8)) := by gcongr
    _ = _ := by field_simp; ring

private theorem low_sq {X H : ℝ} (hH : 0 < H) :
    (2*X) * (3*X^3/H^8) ≤ (4*X^2/H^4)^2 := by
  calc
    _ = 6*(X^4/H^8) := by ring
    _ ≤ 16*(X^4/H^8) := by gcongr; norm_num
    _ = _ := by ring

/-- Eight sampled coordinates per binary digit of the scale suffice. Pairs with
large union pay at most one half per coordinate after rescaling. -/
theorem low_corr {X B t : ℕ} {T N : Finset ℕ} (hT : T.Nonempty) (hN : N ⊆ E X)
    (d : ℕ) (U : ℕ → Finset ℕ)
    (hu : ∀ n ∈ N, U n ⊆ T ∧ B ≤ (U n).card ∧ 3*(U n).card ≤ 2*T.card)
    (g : ℕ → ℝ) (hg : ∀ q, |g q| ≤ 1)
    (hb : MinorPairs X T B ((2:ℝ)^t)) :
    (∑ n ∈ N, |ip (window X) g (v2 n d (U n))|) ≤ 4*(X:ℝ)^2 / ((2:ℝ)^t)^4 := by
  have hcard : (N.card:ℝ) ≤ X := by
    have hh : N ⊆ Finset.Ico X (2*X) := Finset.Subset.trans hN (Finset.filter_subset _ _)
    have hc := Finset.card_le_card hh
    rw [Nat.card_Ico] at hc
    exact_mod_cast (show N.card ≤ X by omega)
  have hp := hb d N hN U fun n hn => ⟨(hu n hn).1, (hu n hn).2.1⟩
  have hg' : ip (window X) g g ≤ 2*(X:ℝ) :=
    (le_abs_self _).trans (ip_window_le X hg hg)
  have hg₀ : 0 ≤ ip (window X) g g := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans (rescale_avoid N (window X) T hT (fun n => v2 n d (U n)) g U (8*t)
    fun n hn => (hu n hn).2.2)
  apply le_trans _ (low_sq (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right hg' (by positivity))
  refine mul_le_mul_of_nonneg_left (low_double hcard (by positivity) hp ?_) hg₀
  intro n hn m hm
  exact low_bound_pair hT (hu n hn).1 (hu m hm).1 X t
    (ip_window_le X (abs_v2_le n d (U n)) (abs_v2_le m d (U m)))

end PF
end

-- BandSum
noncomputable section
namespace PF
open scoped Classical symmDiff

private theorem band_upper_eq {X B : ℕ} {T N : Finset ℕ} {u : ℕ → Finset ℕ}
    (hn : N ⊆ E X) (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ N, ∑ b ∈ N, if n ≤ b ∧ band T B u n b then F n b else 0) =
    ∑ d ∈ window X, ∑ n ∈ slab N T B u d, F n (n+d) := by
  simp_rw [slab, Finset.sum_filter]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun b _ => b-n) (fun d _ => n+d) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb,hle,hband⟩ := Finset.mem_filter.mp hb
    have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hn hb)).1).2
    rw [Finset.mem_filter, Nat.add_sub_of_le hle]
    exact ⟨Finset.mem_range.mpr (by omega),hb,hband⟩
  · intro d hd
    obtain ⟨_,hmem,hband⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hmem, Nat.le_add_right n d, hband⟩
  · exact fun b hb => Nat.add_sub_of_le (Finset.mem_filter.mp hb).2.1
  · exact fun d _ => Nat.add_sub_cancel_left n d
  · intro b hb
    rw [Nat.add_sub_of_le (Finset.mem_filter.mp hb).2.1]

theorem band_sum {X B : ℕ} {T N : Finset ℕ} {u : ℕ → Finset ℕ}
    (hn : N ⊆ E X) (v : ℕ → ℕ → ℝ) :
    (∑ n ∈ N, ∑ b ∈ N, if band T B u n b then |ip (window X) (v n) (v b)| else 0) ≤
      2 * ∑ d ∈ window X, ∑ n ∈ slab N T B u d, |ip (window X) (v n) (v (n+d))| := by
  let F := fun n b => |ip (window X) (v n) (v b)|
  let G := fun n b => if n ≤ b ∧ band T B u n b then F n b else 0
  have hG : ∀ n b, 0 ≤ G n b := by
    intro n b
    unfold G F
    split <;> positivity
  have hbound : ∀ n b, (if band T B u n b then F n b else 0) ≤ G n b + G b n := by
    intro n b
    split
    next h =>
      rcases le_total n b with hle | hle
      · refine le_add_of_le_of_nonneg ?_ (hG _ _)
        exact le_of_eq (ite_eq_left ⟨hle,h⟩).symm
      · have h' : band T B u b n := by
          unfold band distance at h ⊢
          rwa [symmDiff_comm (u b) (u n)]
        refine le_add_of_nonneg_of_le (hG _ _) ?_
        have heq : F n b = F b n := by
          unfold F ip
          exact congrArg abs (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
        exact le_of_eq (heq.trans (ite_eq_left ⟨hle,h'⟩).symm)
    next => exact add_nonneg (hG _ _) (hG _ _)
  calc
    _ ≤ ∑ n ∈ N, ∑ b ∈ N, (G n b + G b n) :=
      Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun b _ => hbound n b
    _ = (∑ n ∈ N, ∑ b ∈ N, G n b) + (∑ n ∈ N, ∑ b ∈ N, G b n) := by
      simp_rw [Finset.sum_add_distrib]
    _ = _ := by
      rw [Finset.sum_comm, ← two_mul, Finset.sum_comm]
      exact congrArg (fun z : ℝ => 2 * z) (band_upper_eq (B := B) (T := T) (u := u) hn F)

end PF
end

-- Parameters
noncomputable section
namespace PF
open Filter

private theorem params_decay {L : ℝ} (hL : 3 ≤ L) {t : ℕ} (ht : L^24 ≤ (2:ℝ)^t) :
    40 * (2/3:ℝ)^t ≤ 1 / (4 * L^6) := by
  have hp : 0 < L := by linarith
  have hs : L^12 * (2/3:ℝ)^t ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, ← pow_mul, one_pow]
    calc
      _ ≤ (2:ℝ)^t * ((2/3:ℝ)^t)^2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
      _ = (2 * (2/3:ℝ)^2)^t := by rw [mul_pow, pow_right_comm (2/3:ℝ) t 2]
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h₆ : (160:ℝ) ≤ L^6 :=
    le_trans (by norm_num : (160:ℝ) ≤ 3^6) (pow_le_pow_left₀ (by norm_num) hL 6)
  apply (le_div_iff₀ (by positivity : 0 < 4 * L^6)).mpr
  calc
    _ = 160 * (L^6 * (2/3:ℝ)^t) := by ring
    _ ≤ L^6 * (L^6 * (2/3:ℝ)^t) := mul_le_mul_of_nonneg_right h₆ (by positivity)
    _ = L^12 * (2/3:ℝ)^t := by ring
    _ ≤ 1 := hs

theorem params : ∀ᶠ X : ℕ in atTop, ∃ t : ℕ,
    (Real.log X)^24 ≤ (2:ℝ)^t ∧ (2:ℝ)^t ≤ (Real.log X)^25 ∧
    40 * (2/3:ℝ)^t ≤ 1 / (4 * (Real.log X)^6) ∧ (2:ℝ)^t ≥ 2 * (Real.log X)^3 := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 3)] with X hX
  let L := Real.log X
  have hL : 3 ≤ L := hX
  have h₂ : 2 ≤ L := by linarith
  have h₁ : 1 ≤ L := by linarith
  have h₀ : 0 < L := by linarith
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near (one_le_pow₀ h₁ (n := 24))
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨t,ht,hu⟩ : ∃ t : ℕ, L^24 ≤ (2:ℝ)^t ∧ (2:ℝ)^t ≤ L^25 := by
    rcases hlo.eq_or_lt with he | _
    · exact ⟨n, he.ge, hlo.trans (pow_le_pow_right₀ h₁ (by decide))⟩
    refine ⟨n+1, hhi.le, ?_⟩
    rw [pow_succ, pow_succ L 24]
    exact mul_le_mul hlo h₂ (by norm_num) (by positivity)
  refine ⟨t, ht, hu, params_decay hL ht, le_trans ?_ ht⟩
  change 2 * L^3 ≤ L^24
  calc
    _ ≤ L * L^3 := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = L^4 := (pow_succ' L 3).symm
    _ ≤ L^24 := pow_le_pow_right₀ h₁ (by decide)

end PF
end

-- LightRows
noncomputable section
namespace PF
open scoped Classical symmDiff

private def changes (T : Finset ℕ) (B : ℕ) :=
  T.powerset.filter fun D => D.card ≤ B

private lemma change_count (T : Finset ℕ) (B : ℕ) :
    (changes T B).card ≤ (T.card + 1)^B := by
  induction B with
  | zero =>
    rw [pow_zero]
    refine Finset.card_le_one.mpr ?_
    intro A hA B hB
    have h₁ := Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hA).2
    have h₂ := Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hB).2
    exact (Finset.card_eq_zero.mp h₁).trans (Finset.card_eq_zero.mp h₂).symm
  | succ B ih =>
    let f : ℕ → Finset ℕ → Finset ℕ := fun a U => insert a U
    have hsub : changes T (B+1) ⊆ changes T B ∪ Finset.image₂ f T (changes T B) := by
      intro D hD
      obtain ⟨hDT,hsize⟩ := Finset.mem_filter.mp hD
      apply Finset.mem_union.mpr
      by_cases h : D.Nonempty
      · obtain ⟨a,ha⟩ := h
        have hsub := Finset.mem_powerset.mp hDT
        have hc : (D.erase a).card ≤ B := by
          rw [Finset.card_erase_of_mem ha]
          omega
        exact Or.inr (Finset.mem_image₂.mpr ⟨a,hsub ha,D.erase a,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            ((Finset.erase_subset _ _).trans hsub),hc⟩, Finset.insert_erase ha⟩)
      exact Or.inl (Finset.mem_filter.mpr ⟨hDT,by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩)
    calc
      _ ≤ (changes T B).card + (Finset.image₂ f T (changes T B)).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ (T.card+1)^B + T.card * (T.card+1)^B :=
        Nat.add_le_add ih ((Finset.card_image₂_le ..).trans (Nat.mul_le_mul_left _ ih))
      _ = (T.card+1)^(B+1) := by ring

private lemma nearby_sum (X : ℕ) (T : Finset ℕ) (B : ℕ) (H : ℝ) (hp : 0 < H)
    (ht : (T.card:ℝ) + 1 ≤ H)
    (fixed : ∀ U ⊆ T, (∑ n ∈ E X, |tw X n U|) ≤ (X:ℝ)^2 / H^(B+5))
    (u : ℕ → Finset ℕ) (hu : ∀ n ∈ E X, u n ⊆ T)
    {n : ℕ} (hn : n ∈ E X) (S : Finset ℕ) (hs : S ⊆ E X)
    (hd : ∀ m ∈ S, distance u n m < B) :
    (∑ m ∈ S, |tw X m (u m)|) ≤ (X:ℝ)^2 / H^5 := by
  have hc : ((changes T B).card:ℝ) ≤ H^B := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht B)
    exact_mod_cast change_count T B
  calc
    _ ≤ ∑ m ∈ S, ∑ D ∈ changes T B, |tw X m (u n ∆ D)| := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hsub : u n ∆ u m ⊆ T :=
        Finset.symmDiff_subset_union.trans (Finset.union_subset (hu n hn) (hu m (hs hm)))
      have hmem : u n ∆ u m ∈ changes T B :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, (hd m hm).le⟩
      have h := Finset.single_le_sum
        (f := fun D => |tw X m (u n ∆ D)|) (fun _ _ => abs_nonneg _) hmem
      rwa [symmDiff_symmDiff_cancel_left] at h
    _ = ∑ D ∈ changes T B, ∑ m ∈ S, |tw X m (u n ∆ D)| := Finset.sum_comm
    _ ≤ (changes T B).card • ((X:ℝ)^2 / H^(B+5)) := by
      apply Finset.sum_le_card_nsmul
      intro D hD
      have hh : D ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
      exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans
        (fixed _ (Finset.symmDiff_subset_union.trans (Finset.union_subset (hu n hn) hh)))
    _ ≤ H^B * ((X:ℝ)^2 / H^(B+5)) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (X:ℝ)^2 / H^5 := by rw [pow_add]; field_simp

theorem light_estimate (X : ℕ) (T : Finset ℕ) (B : ℕ) (H : ℝ)
    (hp : 1 ≤ H) (hx : 1 ≤ X) (ht : (T.card:ℝ) + 1 ≤ H)
    (fixed : ∀ U ⊆ T, (∑ n ∈ E X, |tw X n U|) ≤ (X:ℝ)^2 / H^(B+5)) :
    LightEstimate X T B H := by
  intro u hu
  let N := (E X).filter fun n => (X:ℝ)/H < |tw X n (u n)|
  have hN : N ⊆ E X := Finset.filter_subset _ _
  have hH : 0 < H := by linarith
  have hX : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  refine ⟨N, hN, ?_, ?_⟩
  · have hc : ((E X \ N).card:ℝ) ≤ X := by
      have hsub : E X \ N ⊆ Finset.Ico X (2*X) :=
        Finset.sdiff_subset.trans (Finset.filter_subset _ _)
      have h := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h
      exact_mod_cast (show (E X \ N).card ≤ X by omega)
    calc
      _ ≤ (E X \ N).card • ((X:ℝ)/H) := by
        apply Finset.sum_le_card_nsmul
        intro n hn
        obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hn
        exact le_of_not_gt (fun h₁ => h' (Finset.mem_filter.mpr ⟨h,h₁⟩))
      _ ≤ X * ((X:ℝ)/H) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (X:ℝ)^2 / H := by ring
  intro n hn
  let S := N.filter fun m => distance u n m < B
  have hs : S ⊆ E X := (Finset.filter_subset _ _).trans hN
  have hb := nearby_sum X T B H hH ht fixed u hu (hN hn) S hs
    (fun _ hm => (Finset.mem_filter.mp hm).2)
  apply le_of_mul_le_mul_right _ (show 0 < (X:ℝ) / H by positivity)
  calc
    _ = ∑ _m ∈ S, (X:ℝ)/H := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ m ∈ S, |tw X m (u m)| := by
      exact Finset.sum_le_sum fun m hm =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.le
    _ ≤ (X:ℝ)^2/H^5 := hb
    _ = (X:ℝ)/H^4 * ((X:ℝ)/H) := by ring

end PF
end

-- Bridge
noncomputable section
namespace PF
open scoped Classical symmDiff
open Filter

theorem band_shift {X B t : ℕ} {T N : Finset ℕ} (hT : T.Nonempty) (hN : N ⊆ E X)
    (u : ℕ → Finset ℕ) (hu : ∀ n ∈ N, u n ⊆ T)
    (hg : ∀ d x, |prodShift X d x| ≤ 1) (hp : MinorPairs X T B ((2:ℝ)^t)) :
    (∑ n ∈ N, ∑ b ∈ N, if band T B u n b then
        |ip (window X) (box X u n) (box X u b)| else 0) ≤ 16*(X:ℝ)^3 / ((2:ℝ)^t)^4 := by
  have hsl (d : ℕ) : slab N T B u d ⊆ N := Finset.filter_subset _ _
  have hmask (d : ℕ) : ∀ n ∈ slab N T B u d, mask u d n ⊆ T ∧
      B ≤ (mask u d n).card ∧ 3 * (mask u d n).card ≤ 2 * T.card := by
    intro n hn
    obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_filter.mp hn
    refine ⟨?_,h₃⟩
    intro p h
    rcases Finset.mem_symmDiff.mp h with h|h
    · exact hu _ h₁ h.1
    · exact hu _ h₂ h.1
  refine (band_sum hN (box X u)).trans ?_
  have step (d : ℕ) : (∑ n ∈ slab N T B u d,
      |ip (window X) (box X u n) (box X u (n+d))|) ≤ 4*(X:ℝ)^2 / ((2:ℝ)^t)^4 := by
    refine le_trans (le_of_eq ?_) (low_corr hT ((hsl d).trans hN)
      d (mask u d) (hmask d) (prodShift X d) (hg d) hp)
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨h₁,h₂,_⟩ := Finset.mem_filter.mp hn
    rw [change_var (hN h₁) (hN h₂) u]
    rfl
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d (_ : d ∈ window X) =>
    step d) (by norm_num : (0:ℝ) ≤ 2)) (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, window, Finset.card_range]
  push_cast
  ring

theorem finish_sum {X t : ℕ} {s : ℝ} (hx : 0 < Real.log X)
    (hs : s^2 ≤ 40*(X:ℝ)^4 * (2/3:ℝ)^t)
    (hdec : 40 * (2/3:ℝ)^t ≤ 1 / (4 * (Real.log X)^6))
    (hbig : (2:ℝ)^t ≥ 2 * (Real.log X)^3) :
    (X:ℝ)^2/(2:ℝ)^t + s ≤ (X:ℝ)^2 / (Real.log X)^3 := by
  have h1 : s ≤ (X:ℝ)^2/(2*(Real.log X)^3) := by
    apply le_of_sq_le_sq _ (by positivity)
    exact hs.trans (by
      convert mul_le_mul_of_nonneg_left hdec (show (0:ℝ) ≤ (X:ℝ)^4 by positivity) using 1 <;> ring)
  have h2 := div_le_div_of_nonneg_left (show (0:ℝ) ≤ (X:ℝ)^2 by positivity) (by positivity) hbig
  refine (add_le_add h2 h1).trans (le_of_eq ?_)
  field_simp
  ring

def FixedMasks : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ U : Finset ℕ,
    (∑ n ∈ E X, |tw X n U|) ≤ (X:ℝ)^2 / (Real.log X)^(25*(2200+5) : ℕ)

def Translated : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ T : Finset ℕ,
    (T.card : ℝ) ≤ (1+(1/100:ℝ)) * Real.log X / (2 * Real.log 2) →
    (∀ p ∈ T, p.Prime ∧ (Real.log X)^2 < (p:ℝ) ∧ (p:ℝ) ≤ 2*(Real.log X)^2) →
    ∀ (d n b : ℕ) (V W : Finset ℕ), n ∈ E X → b ∈ E X → V ⊆ T → W ⊆ T →
    20*(V ∪ W).card ≤ 19*T.card → 1100 ≤ (effective T V W n b).card →
    |ip (window X) (v2 n d V) (v2 b d W)| ≤ (X:ℝ)/(Real.log X)^1050

end PF
end

-- Exceptions
noncomputable section
open scoped Classical
open Filter Real
namespace PF

private theorem exc_modEq_prod {n b : ℕ} {S : Finset ℕ}
    (h : ∀ p ∈ S, p.Prime ∧ n % p = b % p) :
    n ≡ b [MOD ∏ p ∈ S, p] := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Nat.modEq_one
  | @insert p S hp ih =>
    have hp' := h p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime ∧ n % q = b % q :=
      fun q hq => h q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hp'.1 (hS q hq).1).mpr (fun e => hp (e ▸ hq))
    rw [Finset.prod_insert hp, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    exact ⟨hp'.2, ih hS⟩

private def exc_class (N : Finset ℕ) (n : ℕ) (S : Finset ℕ) :=
  N.filter fun b => n ≡ b [MOD ∏ p ∈ S, p]

private theorem exc_class_card {X : ℕ} {N : Finset ℕ} (hN : N ⊆ E X) (n : ℕ)
    (S : Finset ℕ) :
    (exc_class N n S).card ≤ 2 * X / (∏ p ∈ S, p) + 1 := by
  let d := ∏ p ∈ S, p
  rw [← Finset.card_range (2 * X / d + 1)]
  apply Finset.card_le_card_of_injOn (fun b => b / d)
  · intro b hb
    have hb' := hN (Finset.mem_filter.mp hb).1
    have hb'' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb').1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hb''.le))
  · intro b hb c hc hbc
    have hb' : n % d = b % d := (Finset.mem_filter.mp hb).2
    have hc' : n % d = c % d := (Finset.mem_filter.mp hc).2
    change b / d = c / d at hbc
    calc
      b = b % d + d * (b / d) := (Nat.mod_add_div b d).symm
      _ = c % d + d * (c / d) := by rw [← hb', hc', hbc]
      _ = c := Nat.mod_add_div c d

private theorem exc_class_le {X A : ℕ} {N : Finset ℕ} (hN : N ⊆ E X) (n : ℕ)
    {S : Finset ℕ} (hS : S.card = A) (hP : ∀ p ∈ S, (log X)^2 < (p:ℝ))
    (hX : (log X)^(2*A) ≤ (X:ℝ)) :
    ((exc_class N n S).card:ℝ) * (log X)^(2*A) ≤ 3 * X := by
  let d := ∏ p ∈ S, p
  have hd : (log X)^(2*A) ≤ (d:ℝ) := calc
    _ = ∏ _p ∈ S, (log X)^2 := by rw [Finset.prod_const, hS, pow_mul]
    _ ≤ ∏ p ∈ S, (p:ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun p hp => (hP p hp).le
    _ = (d:ℝ) := (Nat.cast_prod _ _).symm
  have hc : ((exc_class N n S).card:ℝ) ≤ ((2*X/d:ℕ):ℝ) + 1 := by
    exact_mod_cast exc_class_card hN n S
  have hm : ((2*X/d:ℕ):ℝ) * (d:ℝ) ≤ 2 * X := by
    exact_mod_cast Nat.div_mul_le_self (2*X) d
  have hL := log_natCast_nonneg X
  calc
    _ ≤ (((2*X/d:ℕ):ℝ) + 1) * (log X)^(2*A) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((2*X/d:ℕ):ℝ) * (log X)^(2*A) + (log X)^(2*A) := by ring
    _ ≤ 2 * (X:ℝ) + X := add_le_add
      ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans hm) hX
    _ = 3 * X := by ring

private theorem exc_subset {A n : ℕ} {D T N : Finset ℕ} {U : ℕ → Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hU : U n ⊆ T) (hD : D ⊆ U n) (hcard : D.card = 2*A) :
    (N.filter fun b => (effective T (U n) (U b) n b).card < A) ⊆
    (D.powersetCard A).biUnion (exc_class N n) := by
  intro b hb
  obtain ⟨hbN,hb'⟩ := Finset.mem_filter.mp hb
  have hsize : A ≤ (D \ effective T (U n) (U b) n b).card := by
    refine le_trans ?_ (Finset.le_card_sdiff _ _)
    omega
  obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq hsize
  refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr
    ⟨hS.trans Finset.sdiff_subset, hs⟩, Finset.mem_filter.mpr ⟨hbN, exc_modEq_prod ?_⟩⟩
  intro p hp
  obtain ⟨hpD,hp'⟩ := Finset.mem_sdiff.mp (hS hp)
  have hpn := hD hpD
  refine ⟨hT p (hU hpn), ?_⟩
  by_contra hneq
  apply hp'
  exact Finset.mem_filter.mpr ⟨hU hpn, Finset.mem_union_left _ hpn, fun h => hneq h.2⟩

private theorem exc_union_le {X A n : ℕ} {N D : Finset ℕ} (hN : N ⊆ E X)
    (hD : D.card = 2*A) (hP : ∀ p ∈ D, (log X)^2 < (p:ℝ))
    (hX : (log X)^(2*A) ≤ (X:ℝ)) :
    (((D.powersetCard A).biUnion (exc_class N n)).card:ℝ) * (log X)^(2*A)
      ≤ (2:ℝ)^(2*A) * (3 * X) := by
  have hc : ((D.powersetCard A).card:ℝ) ≤ (2:ℝ)^(2*A) := by
    rw [Finset.powersetCard_eq_filter]
    have h := Finset.card_filter_le D.powerset (fun S => S.card = A)
    rw [Finset.card_powerset, hD] at h
    exact_mod_cast h
  have hu : (((D.powersetCard A).biUnion (exc_class N n)).card:ℝ)
      ≤ ∑ S ∈ D.powersetCard A, ((exc_class N n S).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hL := log_natCast_nonneg X
  refine (mul_le_mul_of_nonneg_right hu (show 0 ≤ (log X)^(2*A) by positivity)).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _S ∈ D.powersetCard A, 3 * (X:ℝ) := by
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨hSD, hs⟩ := Finset.mem_powersetCard.mp hS
      exact exc_class_le hN n hs (fun p hp => hP p (hSD hp)) hX
    _ = ((D.powersetCard A).card:ℝ) * (3 * X) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2:ℝ)^(2*A) * (3 * X) := mul_le_mul_of_nonneg_right hc (by positivity)

private theorem exc_log_pow (a : ℕ) : ∀ᶠ X : ℕ in atTop, (log X)^a ≤ (X:ℝ) := by
  have h := isLittleO_log_rpow_rpow_atTop (a:ℝ) (show (0:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (h.def (show (0:ℝ) < 1 by norm_num))] with X hX
  rw [Real.rpow_one, rpow_natCast, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X)] at hX
  exact (le_abs_self _).trans hX

theorem sparse_exc (A : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ (T N : Finset ℕ) (U : ℕ → Finset ℕ), N ⊆ E X →
    (∀ p ∈ T, p.Prime ∧ (Real.log X)^2 < (p:ℝ)) →
    (∀ n ∈ N, U n ⊆ T ∧ 2*A ≤ (U n).card) →
    ∀ n ∈ N, ((N.filter fun b => (effective T (U n) (U b) n b).card < A).card:ℝ)
      ≤ (X:ℝ)/(Real.log X)^A := by
  by_cases hA : A = 0
  · subst A
    filter_upwards with X
    intro T N U _ _ _ n _
    simp
  have ht : Tendsto (fun X : ℕ => (log X)^A) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_pow₀ hA
  filter_upwards [exc_log_pow (2*A), ht.eventually (eventually_ge_atTop
    ((2:ℝ)^(2*A) * 3))] with X hX hL
  change (2:ℝ)^(2*A) * 3 ≤ (log X)^A at hL
  have hpos : 0 < (log X)^A := lt_of_lt_of_le (by positivity) hL
  intro T N U hN hP hU n hn
  obtain ⟨hUn,hc⟩ := hU n hn
  obtain ⟨D,hD,hd⟩ := Finset.exists_subset_card_eq hc
  have hu := exc_union_le (n := n) hN hd (fun p hp => (hP p (hUn (hD hp))).2) hX
  have hs := Finset.card_le_card (exc_subset (N := N) (fun p hp => (hP p hp).1) hUn hD hd)
  apply (le_div_iff₀ hpos).mpr
  apply le_of_mul_le_mul_right _ hpos
  rw [mul_assoc, ← pow_add, ← two_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
    (show 0 ≤ (log X)^(2*A) by rw [pow_mul]; positivity)).trans (hu.trans ?_)
  rw [← mul_assoc, mul_comm (X:ℝ)]
  exact mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg X)

end PF
end

-- High
noncomputable section
namespace PF
open scoped Classical symmDiff

private theorem same_third {T U V : Finset ℕ} (hT : T.Nonempty)
    (hu : U ⊆ T) (hv : V ⊆ T) (hd : 2 * T.card < 3 * (U ∆ V).card) :
    share T (same T U V) ≤ (1/3:ℝ) := by
  have hsub : same T U V ∪ (U ∆ V) ⊆ T := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (Finset.mem_filter.mp h).1
    · rcases Finset.mem_symmDiff.mp h with h | h
      · exact hu h.1
      · exact hv h.1
  have hdisj : Disjoint (same T U V) (U ∆ V) := by
    refine Finset.disjoint_left.mpr fun p hp => ?_
    have h : p ∈ U ↔ p ∈ V := (Finset.mem_filter.mp hp).2
    simp [Finset.mem_symmDiff, h]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hc
  have ht : 0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  rw [share, div_le_div_iff₀ ht (by norm_num), one_mul]
  exact_mod_cast (show (same T U V).card * 3 ≤ T.card by omega)

private theorem high_term {X A : ℝ} {T : Finset ℕ} (hT : T.Nonempty)
    {B n b : ℕ} {u : ℕ → Finset ℕ} (hn : u n ⊆ T) (hb : u b ⊆ T)
    (hA : 0 ≤ A) (ha : A ≤ 2 * X) (t : ℕ) :
    share T (same T (u n) (u b)) ^ t * A ≤
      (if distance u n b < B then 2 * X else 0) +
      (if band T B u n b then A else 0) + (1/3:ℝ)^t * (2 * X) := by
  have hx := hA.trans ha
  have h0 : 0 ≤ share T (same T (u n) (u b)) := by unfold share; positivity
  have h1 : share T (same T (u n) (u b)) ≤ 1 := by
    have ht : 0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
    rw [share, div_le_one ht]
    exact_mod_cast (Finset.card_le_card (show same T (u n) (u b) ⊆ T from
      Finset.filter_subset _ _))
  have hle := mul_le_of_le_one_left hA (pow_le_one₀ h0 h1 (n := t))
  have hl : 0 ≤ (1/3:ℝ)^t * (2 * X) := mul_nonneg (by positivity) hx
  by_cases hs : distance u n b < B
  · rw [ite_eq_left hs]
    refine (hle.trans ha).trans ((le_add_of_nonneg_right ?_).trans (le_add_of_nonneg_right hl))
    split
    · exact hA
    · exact le_rfl
  rw [ite_eq_right hs, zero_add]
  by_cases hm : band T B u n b
  · rw [ite_eq_left hm]
    exact hle.trans (le_add_of_nonneg_right hl)
  rw [ite_eq_right hm, zero_add]
  have hd : 2 * T.card < 3 * distance u n b :=
    lt_of_not_ge fun h => hm ⟨le_of_not_gt hs, h⟩
  exact mul_le_mul (pow_le_pow_left₀ h0 (same_third hT hn hb hd) t) ha hA (by positivity)

private theorem high_scalar (X : ℝ) (t : ℕ) :
    (2:ℝ)^t * (2 * X) *
      (2*X^3 / ((2:ℝ)^t)^4 + 16*X^3 / ((2:ℝ)^t)^4 + (1/3:ℝ)^t * (2*X^3))
      ≤ 40*X^4 * (2/3:ℝ)^t := by
  have hh : 1 / ((2:ℝ)^t)^4 ≤ (1/3:ℝ)^t := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← one_div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have ht : (2/3:ℝ)^t = (2:ℝ)^t * (1/3:ℝ)^t := by
    rw [← mul_pow, mul_one_div]
  calc
    _ = (36 * X^4 * (2:ℝ)^t) * (1 / ((2:ℝ)^t)^4) +
        4 * X^4 * (2:ℝ)^t * (1/3:ℝ)^t := by ring
    _ ≤ (36 * X^4 * (2:ℝ)^t) * (1/3:ℝ)^t +
        4 * X^4 * (2:ℝ)^t * (1/3:ℝ)^t := add_le_add
        (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl
    _ = _ := by rw [ht]; ring

private theorem high_sum {X B t : ℕ} {T N : Finset ℕ} (hT : T.Nonempty)
    (hN : N ⊆ E X) (u : ℕ → Finset ℕ) (hu : ∀ n ∈ N, u n ⊆ T)
    (A : ℕ → ℕ → ℝ) (hA : ∀ n ∈ N, ∀ b ∈ N, 0 ≤ A n b ∧ A n b ≤ 2*(X:ℝ))
    (hs : ∀ n ∈ N,
      ((N.filter fun b => distance u n b < B).card : ℝ) ≤ (X:ℝ)/((2:ℝ)^t)^4)
    (hb : (∑ n ∈ N, ∑ b ∈ N, if band T B u n b then A n b else 0)
      ≤ 16*(X:ℝ)^3 / ((2:ℝ)^t)^4) :
    (∑ n ∈ N, ∑ b ∈ N, share T (same T (u n) (u b)) ^ t * A n b) ≤
      2*(X:ℝ)^3 / ((2:ℝ)^t)^4 + 16*(X:ℝ)^3 / ((2:ℝ)^t)^4 +
        (1/3:ℝ)^t * (2*(X:ℝ)^3) := by
  have hc : (N.card:ℝ) ≤ X := by
    have h := Finset.card_filter_le (Finset.Ico X (2*X)) Even
    rw [Nat.card_Ico] at h
    exact_mod_cast (show N.card ≤ X from (Finset.card_le_card hN).trans (h.trans (by omega)))
  have near : (∑ n ∈ N, ∑ b ∈ N, if distance u n b < B then 2*(X:ℝ) else 0)
      ≤ 2*(X:ℝ)^3 / ((2:ℝ)^t)^4 := by
    calc
      _ ≤ ∑ _n ∈ N, ((X:ℝ) / ((2:ℝ)^t)^4) * (2*X) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hs n hn) (by positivity)
      _ ≤ (X:ℝ) * (((X:ℝ) / ((2:ℝ)^t)^4) * (2*X)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have far : (∑ _n ∈ N, ∑ _b ∈ N, (1/3:ℝ)^t * (2*X))
      ≤ (1/3:ℝ)^t * (2*(X:ℝ)^3) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ (X:ℝ) * (X * ((1/3:ℝ)^t * (2*X))) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ n ∈ N, ∑ b ∈ N,
        ((if distance u n b < B then 2*(X:ℝ) else 0) +
          (if band T B u n b then A n b else 0) + (1/3:ℝ)^t * (2*X)) :=
      Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun b hb' =>
        high_term hT (hu n hn) (hu b hb') (hA n hn b hb').1 (hA n hn b hb').2 t
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      exact add_le_add (add_le_add near hb) far

/-- The near pairs are sparse, the intermediate band uses the correlation
estimate, and the remaining pairs agree in at most a third of the coordinates. -/
theorem high_corr {X B t : ℕ} {T N : Finset ℕ} (hT : T.Nonempty) (hN : N ⊆ E X)
    (u : ℕ → Finset ℕ) (hu : ∀ n ∈ N, u n ⊆ T)
    (v : ℕ → ℕ → ℝ) (hv : ∀ n ∈ N, ∀ q, |v n q| ≤ 1)
    (g : ℕ → ℝ) (hg : ∀ q, |g q| ≤ 1)
    (hs : ∀ n ∈ N,
      ((N.filter fun b => distance u n b < B).card : ℝ) ≤ (X:ℝ)/((2:ℝ)^t)^4)
    (hb : (∑ n ∈ N, ∑ b ∈ N, if band T B u n b then |ip (window X) (v n) (v b)| else 0)
      ≤ 16*(X:ℝ)^3 / ((2:ℝ)^t)^4) :
    (∑ n ∈ N, |ip (window X) g (v n)|)^2 ≤ 40*(X:ℝ)^4 * (2/3:ℝ)^t := by
  have hs' := high_sum hT hN u hu (fun n b => |ip (window X) (v n) (v b)|)
    (fun n hn b hb' => ⟨abs_nonneg _, ip_window_le X (hv n hn) (hv b hb')⟩) hs hb
  have hg' := (le_abs_self _).trans (ip_window_le X hg hg)
  refine (same_energy N (window X) T hT v g u t).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left hg' (by positivity)) hs' ?_ (by positivity)).trans
      (high_scalar (X:ℝ) t))
  exact Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (pow_nonneg (by unfold share; positivity) _) (abs_nonneg _)

end PF
end

-- Minor
noncomputable section
namespace PF
open Filter
open scoped Classical

private lemma minor_row {X L : ℝ} (hX : 0 ≤ X) (hL : 1 ≤ L)
    {N : Finset ℕ} (hN : (N.card : ℝ) ≤ X)
    (B : ℕ → Prop) [DecidablePred B] (hB : ((N.filter B).card : ℝ) ≤ X / L^1100)
    (F : ℕ → ℝ) (hF : ∀ b ∈ N, F b ≤ 2*X)
    (hG : ∀ b ∈ N, ¬ B b → F b ≤ X/L^1050) :
    (∑ b ∈ N, F b) ≤ 3 * X^2 / L^1050 := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have he : ((N.filter B).card : ℝ) ≤ X / L^1050 :=
    hB.trans (div_le_div_of_nonneg_left hX (by positivity)
      (pow_le_pow_right₀ hL (by decide)))
  calc
    _ ≤ ∑ b ∈ N, ((if B b then 2*X else 0) + X/L^1050) := by
      refine Finset.sum_le_sum fun b hb => ?_
      by_cases h : B b
      · rw [ite_eq_left h]
        exact (hF b hb).trans (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right h, zero_add]
        exact hG b hb h
    _ = ((N.filter B).card : ℝ) * (2*X) + (N.card : ℝ) * (X/L^1050) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ X/L^1050 * (2*X) + X * (X/L^1050) := add_le_add
        (mul_le_mul_of_nonneg_right he (by positivity))
        (mul_le_mul_of_nonneg_right hN (by positivity))
    _ = _ := by ring

private lemma minor_rescale {X L H : ℝ} (hX : 0 ≤ X) (hL : 3 ≤ L)
    (hH : 1 ≤ H) (hu : H ≤ L^25) :
    X * (3 * X^2/L^1050) ≤ X^3/H^40 := by
  have hL' : 1 ≤ L := le_trans (by norm_num) hL
  have hLp : 0 < L := zero_lt_one.trans_le hL'
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hpow : 3 * H^40 ≤ L^1050 := by
    calc
      _ ≤ L^50 * (L^25)^40 := mul_le_mul
        (hL.trans (le_self_pow₀ hL' (by decide)))
        (pow_le_pow_left₀ hHp.le hu _) (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = X^3 * (3 * H^40) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem minor_bound :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ (T : Finset ℕ) (H : ℝ),
      1 ≤ H → H ≤ (Real.log X)^25 →
      (∀ p ∈ T, p.Prime ∧ (Real.log X)^2 < (p:ℝ)) →
      (∀ (d n b : ℕ) (V W : Finset ℕ), n ∈ E X → b ∈ E X → V ⊆ T → W ⊆ T →
        20*(V ∪ W).card ≤ 19*T.card → 1100 ≤ (effective T V W n b).card →
        |ip (window X) (v2 n d V) (v2 b d W)| ≤ (X:ℝ)/(Real.log X)^1050) →
      MinorPairs X T 2200 H := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [sparse_exc 1100, ht.eventually (eventually_ge_atTop 3)] with X he hL
  intro T H hH hu hT hpair d N hN U hU
  have hc : (N.card:ℝ) ≤ X := by
    have hh : N ⊆ Finset.Ico X (2*X) := Finset.Subset.trans hN (Finset.filter_subset _ _)
    have hh' := Finset.card_le_card hh
    rw [Nat.card_Ico] at hh'
    exact_mod_cast (show N.card ≤ X by omega)
  have hL' : 1 ≤ Real.log X := le_trans (by norm_num) hL
  have hLp := zero_lt_one.trans_le hL'
  have he' := he T N U hN hT hU
  refine le_trans (Finset.sum_le_card_nsmul _ _ (3*(X:ℝ)^2/(Real.log X)^1050) ?_) ?_
  · intro n hn
    refine minor_row (Nat.cast_nonneg X) hL' hc _ (he' n hn) _ ?_ ?_
    · intro b _
      split
      · exact ip_window_le X (abs_v2_le n d (U n)) (abs_v2_le b d (U b))
      · positivity
    · intro b hb hh
      split
      · rename_i hcard
        exact hpair d n b (U n) (U b) (hN hn) (hN hb) (hU n hn).1 (hU b hb).1 hcard
          (le_of_not_gt hh)
      · positivity
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans
      (minor_rescale (Nat.cast_nonneg X) hL hH hu)

end PF
end
