import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Prime
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Triple
import Conjectures.TwinPrimes.OddtwinUpperBandElimination.SwitchBind
import Conjectures.TwinPrimes.OddtwinHalfOddPeeling.Model
import Conjectures.TwinPrimes.OddtwinHalfTerminalStrip

section
/- Changlong Du, Zihao Shen and HY Wang, main.tex, lem:compress-one-third.
   The accompanying paper code is MIT licensed, copyright 2026 Changlong Du.
   Adapted from goldbach-proofs, Apache-2.0, OddtwinSubcriticalRowCancellation
   (Full, Half and Combine) and OddtwinLowerBandCompression.
   We replace the constant cell weight by the centered mass on an arbitrary
   real interval, use the normalized affine rectangles for peeling and the
   switch, and apply HalfTerminalStrip directly on the reflected subinterval. -/

namespace FruitG1Affine.Rows

open Hat SubRow SubRectSelected Finset
open scoped Classical

noncomputable section

variable {F : Type} [Field F] [Fintype F]

private def band (J I : Set ℝ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
  D κ n s h (marks J n) (marks I n)

private lemma exchange (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g : Multiset ℕ → ℝ) : D κ n s h f g = D κ n s h g f := by
  unfold D
  rw [add_comm]

-- On the compression range the half-mass correction is identically one.
set_option maxHeartbeats 800000 in
private lemma scale_band (J : Set ℝ) (hj : Compress.Inside J)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (g : Multiset ℕ → ℝ) :
    D κ n s h (marks J n) g = (4/3) * D κ n s h (Compress.B (1/3) J n) g := by
  let f := Compress.B (1/3) J n
  have he : marks J n = fun m => (4/3) * f m := by
    funext m
    unfold marks raw f Compress.B LowerRectSelected.raw
    rw [mul_sum]
    refine sum_congr rfl fun S _ => ?_
    by_cases ht : mass n m S ∈ J
    · have hn : mass n m S ≠ 1/2 := by linarith only [(hj _ ht).2]
      simp only [ite_eq_left ht, center, ite_eq_right hn, Compress.w]
      ring
    · simp only [ite_eq_right ht, mul_zero]
  have hm : model κ n (fun m => (4/3) * f m) = (4/3) * model κ n f := by
    unfold model
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hl : emp κ n s h (fun m => (4/3) * f m) g = (4/3) * emp κ n s h f g := by
    unfold emp
    rw [mul_left_comm ((4:ℝ)/3)]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    split <;> ring
  have hr : emp κ n s h g (fun m => (4/3) * f m) = (4/3) * emp κ n s h g f := by
    unfold emp
    rw [mul_left_comm ((4:ℝ)/3)]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    split <;> ring
  change D κ n s h (marks J n) g = (4/3) * D κ n s h f g
  rw [he]
  unfold D dir
  rw [hl, hr, hm]
  ring

private lemma lower_band (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (J : Set ℝ) (hj : Compress.Inside J) : Vanish (F := F) (band J low) := by
  have hlo : Compress.Inside low := fun _ ht => ⟨ht.1, ht.2.le.trans (by norm_num)⟩
  have hv := Compress.grid F h2 (1/3) (by norm_num) J hj
  have he : band (F := F) J low = fun κ n s h =>
      (4/3) * ((4/3) * Compress.pair (1/3) Compress.low J κ n s h) := by
    funext κ n s h
    unfold band
    rw [scale_band J hj, exchange, scale_band low hlo]
    rfl
  rw [he]
  exact van_mul _ (van_mul _ hv)

private lemma center_bound (t : ℝ) (ht : t ∈ total) : |center t| ≤ 1 := by
  unfold center
  split <;> rw [abs_le] <;> constructor <;> linarith only [ht.1, ht.2]

private def tail (I : Set ℝ) (t : ℝ) : ℝ :=
  if t ≤ 19/40 then 0 else selWt I t

private lemma selected_split (I : Set ℝ) (n : ℕ) :
    sel (selWt I) (19/40) n =
      fun m => sel (selWt I) (1/2) n m - sel (tail I) (1/2) n m := by
  funext m
  unfold sel
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases h : mass n m U ≤ 19/40
  · have h' : mass n m U ≤ 1/2 := h.trans (by norm_num)
    simp only [tail, ite_eq_left h, ite_eq_left h', mul_zero, sub_zero]
  · simp only [tail, ite_eq_right h, sub_self]

private lemma emp_diff (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g b : Multiset ℕ → ℝ) :
    emp κ n s h (fun m => f m - g m) b = emp κ n s h f b - emp κ n s h g b ∧
    emp κ n s h b (fun m => f m - g m) = emp κ n s h b f - emp κ n s h b g := by
  unfold emp
  constructor
  · rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    rw [ite_sub_ite, sub_self, sub_mul]
  · rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    rw [ite_sub_ite, sub_self, mul_sub]

-- The selected tail and the signed column need different model bounds.
private lemma model_error (F : Type) [Field F] [Fintype F] (J I : Set ℝ)
    (hJ : ∀ t ∈ J, 6/25 ≤ t ∧ t ≤ 9/20) (hI : I ⊆ total)
    (hw : ∀ t ∈ J, |Compress.w (1/3) t| ≤ 1)
    (ht : ∀ t, |tail I t| ≤ 1) (ht0 : ∀ t, t < 19/40 → tail I t = 0) :
    Vanish (F := F) (fun κ n _ _ => model κ n (Compress.B (1/3) J n) *
      (model κ n (sel (tail I) (1/2) n) - model κ n (marks I n))) := by
  have hi : ∀ t ∈ I, 1/5 ≤ t ∧ t ≤ 21/40 := fun t hu =>
    ⟨le_trans (by norm_num : (1:ℝ)/5 ≤ 6/25) (hI hu).1, (hI hu).2.trans (by norm_num)⟩
  intro ε hε
  obtain ⟨u, hu, H⟩ := UpperSelected.model_small J (Compress.w (1/3)) (tail I)
    hJ hw ht ht0 (min (ε/2) 1) (lt_min (half_pos hε) one_pos)
  obtain ⟨v, hv, G⟩ := OddtwinHalfOddPeelingProof.model_bound_wide I center hi
    (fun t hu => center_bound t (hI hu)) one_pos
  refine ⟨min u v, lt_min hu hv, fun κ hκ hk => ?_⟩
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hk
  filter_upwards [H κ hκ h₁, G κ hκ h₂] with n hn hm s h hh
  have hb : |model κ n (Compress.B (1/3) J n)| ≤ ε/2 := hn.1.trans (min_le_left _ _)
  have hz : |model κ n (sel (tail I) (1/2) n)| ≤ 1 := hn.2.1.trans (min_le_right _ _)
  have ha : |model κ n (marks I n)| ≤ 1 := hm
  rw [abs_mul]
  exact (mul_le_mul hb ((abs_sub _ _).trans (add_le_add hz ha))
    (abs_nonneg _) (half_pos hε).le).trans_eq (by ring)

-- After deleting small parts, it suffices to identify the two signs on I.
-- Compress.w retains the affine weight above one third.
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
private lemma switch_row (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (J I : Set ℝ) (hI : I ⊆ total) (d e : ℝ)
    (hd : 1/4 < d) (he : 1/3 < e) (hde : d + 2*e < 1) (h4 : 4*d < 1 + 1/3)
    (hJ : ∀ t ∈ J, 1/3 ≤ t ∧ t ≤ e)
    (hm : ∀ n : ℕ, 0 < n → ∀ m : Multiset ℕ, m.sum = n →
      (∀ j ∈ m, d ≤ (j:ℝ)/n) → marks I n m = sel (selWt I) (1/2) n m) :
    Vanish (F := F) (band J I) := by
  have hj : Compress.Inside J := by
    intro t ht
    constructor <;> linarith only [hd, hde, (hJ t ht).1, (hJ t ht).2]
  have hj' : ∀ t ∈ J, 6/25 ≤ t ∧ t ≤ 9/20 := fun t ht =>
    ⟨(hj t ht).1, (hj t ht).2.trans (by norm_num)⟩
  have hw := Compress.rect_w_bound (1/3) (by norm_num) J hj
  have hp : ∀ t, |selWt I t| ≤ 1 := by
    intro t
    unfold selWt
    split
    next ht => exact center_bound t (hI ht)
    next => norm_num
  have ht : ∀ t, |tail I t| ≤ 1 := by
    intro t
    unfold tail
    split
    · norm_num
    · exact hp t
  have ht0 : ∀ t, t < 19/40 → tail I t = 0 := fun _ h => ite_eq_left h.le
  let b := Compress.B (1/3) J
  let z := sel (selWt I) (1/2)
  let err := fun n m => marks I n m - z n m
  have herr : ∀ n m, |err n m| ≤ 6*(8:ℝ)^m.card := by
    intro n m
    refine (abs_sub _ _).trans ?_
    have hu := raw_bound I center (fun t hu => center_bound t (hI hu)) n m
    have hv := sel_bound (selWt I) hp (1/2) n m
    have hpow : (2:ℝ)^m.card ≤ (8:ℝ)^m.card :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    unfold marks z
    linarith only [hu, hv, hpow, abs_nonneg (raw I center n m)]
  have hz : Vanish (F := F) (fun κ n s h => emp κ n s h (err n) (b n)) :=
    Compress.peel_rect F h2 (1/3) (by norm_num) J hj d (1/3) e
      (by linarith only [hd]) (by norm_num) he hde h4 hJ err herr
      (fun n hn m hs hmin => sub_eq_zero.mpr (hm n hn m hs hmin))
  have hl : Vanish (F := F) (fun κ n s h => emp κ n s h (sel (selWt I) (19/40) n) (b n)) :=
    Compress.swap_rect F h2 (1/3) (by norm_num) J hj _ hp
  have hu : Vanish (F := F) (fun κ n s h => D κ n s h (b n) (sel (tail I) (1/2) n)) :=
    UpperSelected.switch F h2 J (Compress.w (1/3)) (tail I) hj' hw ht ht0
  have hv := van_add (van_mul (1/2) (van_add
      (van_add hz (van_flip F h2 err b hz))
      (van_add hl (van_flip F h2 _ b hl))))
    (van_add hu (model_error F J I hj' hI hw ht ht0))
  unfold band
  simp_rw [scale_band J hj]
  refine van_mul (4/3) (f := fun κ n s h => D κ n s h (b n) (marks I n)) ?_
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨k, hk, fun κ hκ hkκ => ?_⟩
  filter_upwards [H κ hκ hkκ] with n hn s h hh
  have hsum := hn s h hh
  obtain ⟨h₁, h₂⟩ := emp_diff κ n s h (marks I n) (z n) (b n)
  obtain ⟨h₃, h₄⟩ := emp_diff κ n s h (z n) (sel (tail I) (1/2) n) (b n)
  unfold err at hsum
  rw [h₁, h₂, selected_split, h₃, h₄] at hsum
  unfold D dir at hsum ⊢
  convert hsum using 2
  ring

-- At the smaller row endpoint 46/125, the stronger cut 263/1000
-- makes both a terminal subset and its complement singletons.
set_option maxHeartbeats 800000 in
private lemma upper_agree (n : ℕ) (hn : 0 < n) (m : Multiset ℕ) (hm : m.sum = n)
    (hmin : ∀ j ∈ m, 263/1000 ≤ (j:ℝ)/n) :
    marks upper n m = sel (selWt upper) (1/2) n m := by
  have one (S : Finset ↥(EightSecondProof.mLabels m))
      (hpos : 0 < mass n m S) (hlt : mass n m S < 526/1000) : S.card = 1 := by
    have hbound : (S.card : ℝ) * (263/1000) ≤ mass n m S := by
      calc
        _ = ∑ _x ∈ S, (263/1000 : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ mass n m S := by
          unfold mass
          refine sum_le_sum fun x _ => ?_
          exact hmin x.1.1 (Multiset.count_pos.mp
            ((Nat.zero_le _).trans_lt ((EightSecondProof.mem_mLabels m x.1).mp x.2)))
    have htwo : (S.card : ℝ) < 2 := by linarith only [hbound, hlt]
    have htwo' : S.card < 2 := by exact_mod_cast htwo
    have hne : S.card ≠ 0 := by
      intro h
      rw [card_eq_zero.mp h] at hpos
      simp [mass] at hpos
    omega
  unfold marks raw sel
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : mass n m S ∈ upper
  · have htotal : mass n m Sᶜ + mass n m S = 1 := by
      unfold mass
      rw [sum_compl_add_sum]
      exact DswCubicOT.RoughDiscrepancy.sum_partWeight hn hm
    have hlo : 19/40 ≤ mass n m S := hS.1
    have hhi : mass n m S ≤ 1/2 := hS.2
    have h₁ := one S (by linarith only [hlo]) (by linarith only [hhi])
    have h₂ := one Sᶜ (by linarith only [htotal, hhi]) (by linarith only [htotal, hlo])
    rw [ite_eq_left hS, ite_eq_left hhi, selWt, ite_eq_left hS, h₁, h₂, mul_comm]
  · simp only [selWt, ite_eq_right hS, mul_zero, ite_self]

private lemma band_symm (J I : Set ℝ) : band (F := F) J I = band I J := by
  funext κ n s h
  exact exchange κ n s h _ _

private lemma band_split (J I : Set ℝ) (p κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    band J I κ n s h =
      band J (I ∩ Set.Iio p) κ n s h + band J (I ∩ Set.Ici p) κ n s h := by
  have he : marks I n = fun m =>
      marks (I ∩ Set.Iio p) n m + marks (I ∩ Set.Ici p) n m := by
    funext m
    unfold marks raw
    rw [← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases ht : mass n m S < p
    · simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, ht, not_le.mpr ht,
        and_true, and_false, ↓reduceIte, add_zero]
    · simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, ht, le_of_not_gt ht,
        and_true, and_false, ↓reduceIte, zero_add]
  unfold band
  rw [he, Compress.grid_add]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
private lemma upper_band (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (J : Set ℝ) (hJ : ∀ t ∈ J, 1/3 ≤ t ∧ t ≤ 3/8) :
    Vanish (F := F) (band J upper) := by
  let L := J ∩ Set.Iio (46/125)
  let U := J ∩ Set.Ici (46/125)
  have hL : Vanish (F := F) (band L upper) :=
    switch_row F h2 L upper
      (fun _ ht => ⟨le_trans (by norm_num : (6:ℝ)/25 ≤ 19/40) ht.1, ht.2⟩)
      (263/1000) (46/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun t ht => ⟨(hJ t ht.1).1, le_of_lt ht.2⟩) upper_agree
  have hU : Vanish (F := F) (band U upper) :=
    OddtwinTerminalStripProof.unscale F U upper (1/3) (by norm_num)
      (OddtwinTerminalStripProof.scaledBound F h2 U upper
        (fun x hx => ⟨hx.2, (hJ x hx.1).2.trans (by norm_num)⟩)
        (fun _ hx => hx) (1/3) (by norm_num))
  have he : band (F := F) J upper = fun κ n s h =>
      band L upper κ n s h + band U upper κ n s h := by
    funext κ n s h
    rw [band_symm J upper, band_split upper J (46/125), band_symm L upper, band_symm U upper]
  rw [he]
  exact van_add hL hU

private lemma closed_split (J : Set ℝ) (a b d : ℝ) (hab : a ≤ b) (hbd : b ≤ d)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    band J (Set.Icc a d) κ n s h =
      band J (Set.Ico a b) κ n s h + band J (Set.Icc b d) κ n s h := by
  have hl : Set.Icc a d ∩ Set.Iio b = Set.Ico a b := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hx.2.le.trans hbd⟩, hx.2⟩⟩
  have hu : Set.Icc a d ∩ Set.Ici b = Set.Icc b d := by
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hab.trans hx.1, hx.2⟩, hx.1⟩⟩
  rw [band_split J (Set.Icc a d) b, hl, hu]

private lemma middle_eq (J : Set ℝ) :
    band (F := F) J middle = fun κ n s h =>
      band J total κ n s h + (-1) * (band J low κ n s h + band J upper κ n s h) := by
  funext κ n s h
  unfold middle total low upper
  rw [closed_split J (6/25) (1/3) (1/2) (by norm_num) (by norm_num),
    closed_split J (1/3) (19/40) (1/2) (by norm_num) (by norm_num)]
  ring

-- The midpoint of 1/4 and 1 - 2r works for every real r in the open range.
theorem rows (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0) {r : ℝ}
    (ha : 1/3 < r) (hb : r < 3/8) :
    Hat.Vanish (F:=F) (fun κ n s h => Hat.D κ n s h
      (PrimeBand.Zc n (1/3) (Set.Ico (1/3) r))
      (PrimeBand.Zc n (1/3) PrimeBand.mid)) := by
  let J : Set ℝ := Set.Ico (1/3) r
  have hj : Compress.Inside J := by
    intro t ht
    constructor <;> linarith only [ht.1, ht.2, hb]
  have hfull : Vanish (F := F) (band J total) := by
    refine switch_row F h2 J total (fun _ ht => ht) (5/8 - r) r
      (by linarith only [hb]) ha (by linarith only [hb]) (by linarith only [ha])
      (fun _ ht => ⟨ht.1, ht.2.le⟩) ?_
    intro n hn m hm hmin
    exact SubRow.triple n hn m hm fun j hmem =>
      lt_of_lt_of_le (by linarith only [hb] : (1:ℝ)/4 < 5/8-r) (hmin j hmem)
  have hup := upper_band F h2 J (fun _ ht => ⟨ht.1, ht.2.le.trans hb.le⟩)
  change Vanish (F := F) (band J middle)
  rw [middle_eq J]
  exact van_add hfull (van_mul (-1) (van_add (lower_band F h2 J hj) hup))

end
end FruitG1Affine.Rows
end
