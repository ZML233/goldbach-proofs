import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore

open PrimeGap186 Finset Polynomial
open Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.SourceCertificate.AngleSum
open Physical186.Coarse PackedNat

namespace Outer186OrderTwo.RateCore
noncomputable section

def padRightW (w d : ℕ) (z : SignedWeight) : SignedWeight :=
  { z with positiveReversed := z.positiveReversed <<< (w * d),
           negativeReversed := z.negativeReversed <<< (w * d) }

private theorem get_shiftLeft_w (w x d j : ℕ) (hw : 0 < w) :
    get w (x <<< (w * d)) j = if j < d then 0 else get w x (j - d) := by
  by_cases h : j < d
  · rw [ite_eq_left h, get_eq_div_mod, Nat.shiftLeft_eq, pow_mul]
    have hmul : (2 ^ w) ^ d = (2 ^ w) ^ j * (2 ^ w) ^ (d - j) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt h)]
    have h1 : 1 ≤ d - j := by omega
    have hmul2 : (2 ^ w) ^ (d - j) = 2 ^ w * (2 ^ w) ^ (d - j - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h1]
    rw [hmul, ← mul_assoc, mul_comm x, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    rw [hmul2, mul_comm (2 ^ w), ← mul_assoc, Nat.mul_mod_left]
  · rw [ite_eq_right h, get_eq_div_mod, get_eq_div_mod, Nat.shiftLeft_eq, pow_mul]
    have hle : d ≤ j := Nat.le_of_not_gt h
    have hmul : (2 ^ w) ^ j = (2 ^ w) ^ d * (2 ^ w) ^ (j - d) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hmul, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]

private theorem sum_shiftLeft_w {w x m d : ℕ} (hw : 0 < w) :
    (∑ i ∈ range (m + d), get w (x <<< (w * d)) i) = ∑ i ∈ range m, get w x i := by
  rw [Nat.add_comm m d, Finset.sum_range_add]
  have hz : (∑ i ∈ range d, get w (x <<< (w * d)) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [get_shiftLeft_w w x d i hw, ite_eq_left (Finset.mem_range.mp hi)]
  rw [hz, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [get_shiftLeft_w w x d (d + i) hw, ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem lowField_shiftLeft_w (w x d : ℕ) (hw : 0 < w) :
    lowField w d (x <<< (w * d)) = 0 := by
  rw [lowField_pack]
  have hz : ∀ i ∈ range d, get w (x <<< (w * d)) i * (2 ^ w) ^ i = 0 := by
    intro i hi
    rw [get_shiftLeft_w w x d i hw, ite_eq_left (Finset.mem_range.mp hi), zero_mul]
  exact Finset.sum_eq_zero hz

private theorem shiftRight_shiftLeft_w (w x d : ℕ) :
    (x <<< (w * d)) >>> (w * d) = x := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem highMask_eq_signRepeat {w p n : ℕ} (hw : 0 < w) :
    highMask w p n = signRepeat w n * ((1 <<< w) - (1 <<< p)) := by
  rw [highMask_eq_pack hw, signRepeat_eq hw, DickmanNat.rep_eq_pack hw, DickmanNat.pack_eq_packedNat]
  rw [pack, pack]
  simp only [Nat.shiftLeft_eq, one_mul, mul_comm]

theorem weightSound_padRightW {w b first len m : ℕ} {F : ℕ → ℝ} {z : SignedWeight}
    (hw : 0 < w) (hml : m ≤ len)
    (hzero : ∀ i < len, m ≤ i → F (first + i) = 0)
    (hz : WeightSound w b m (fun i => F (first + i.val)) z) :
    WeightSound w b len (fun i => F (first + i.val)) (padRightW w (len - m) z) := by
  set d := len - m with hd_def
  have hlen : m + d = len := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [padRightW]
    rw [Nat.shiftLeft_eq, pow_mul, ← hlen, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hz.positiveFit (by positivity)
  · dsimp only [padRightW]
    rw [Nat.shiftLeft_eq, pow_mul, ← hlen, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hz.negativeFit (by positivity)
  · dsimp only [padRightW]
    rw [← hlen, sum_shiftLeft_w hw]
    exact hz.positiveMass
  · dsimp only [padRightW]
    rw [← hlen, sum_shiftLeft_w hw]
    exact hz.negativeMass
  · intro i
    by_cases hi : i.val < m
    · have hidx : len - 1 - i.val - d = m - 1 - i.val := by omega
      have hge : ¬ (len - 1 - i.val < d) := by omega
      have ha := hz.above ⟨i.val, hi⟩
      simpa only [weightAt, padRightW, get_shiftLeft_w w _ d _ hw, ite_eq_right hge, hidx] using ha
    · have hlt : len - 1 - i.val < d := by omega
      have h0 : F (first + i.val) = 0 := hzero i.val i.isLt (Nat.le_of_not_gt hi)
      simp only [h0, weightAt, padRightW, get_shiftLeft_w w _ d _ hw, ite_eq_left hlt, Nat.cast_zero, sub_self, zero_div, le_refl]
  · intro i
    by_cases hi : i.val < m
    · exact hz.upper ⟨i.val, hi⟩
    · have h0 : F (first + i.val) = 0 := hzero i.val i.isLt (Nat.le_of_not_gt hi)
      rw [h0]
      exact div_nonneg (Nat.cast_nonneg _) (by positivity)

noncomputable def directQuote224 (c : ℕ) (a : Cell) (m act : ℕ) (z0 : SignedWeight) : Bool × ℤ :=
  let n := a.info.length
  let d := n - act
  let orig := startAt a.info
  let first := (orig + n - 1) % 16
  let len := coarsePriceLength n orig
  let zc := min len ((d + 15 - first) / 16)
  let rest := project16 224 act (first + 16 * zc - d) (len - zc) z0.positiveReversed z0.negativeReversed
  let word := append 640 zc (signRepeat 640 zc * 2 ^ 339) rest
  let L := readPriceMass len word
  let v := readPriceDot n orig m word a.data
  (a.ok && decide ((a.info.degree = 39 ∨ a.info.degree = 40) ∧ 0 < act ∧ act ≤ n ∧
    z0.positiveMass + z0.negativeMass ≤ 2 ^ 334 ∧ coarsePriceLast n orig < m ∧ L * a.data.mass < half),
   upperPrice a.info a.data z0 L v * (2 : ℤ) ^ (164 - c))

set_option maxRecDepth 4096 in
theorem directQuote224_sound {m act c : ℕ} (hc : c ≤ 164) {a : Cell} {P : ℝ[X]} (ha : Valid m a P)
    {W : Fin a.info.length → ℝ} {z0 : SignedWeight}
    (hz : WeightSound 224 c a.info.length W (padRightW 224 (a.info.length - act) z0))
    (ho : (directQuote224 c a m act z0).1 = true) :
    (∑ i, W i * P.coeff i.val) ≤ ((directQuote224 c a m act z0).2 : ℝ) / 2 ^ (precision + 164) := by
  simp only [directQuote224, Bool.and_eq_true, decide_eq_true_eq] at ho ⊢
  obtain ⟨hok, hd, hact0, hactle, hM, hm, hL⟩ := ho
  obtain ⟨Q, F, hf, ht⟩ := ha hok
  let n := a.info.length
  let d := n - act
  let orig := startAt a.info
  let first := (orig + n - 1) % 16
  let len := coarsePriceLength n orig
  let zc := min len ((d + 15 - first) / 16)
  let rest := project16 224 act (first + 16 * zc - d) (len - zc) z0.positiveReversed z0.negativeReversed
  let word := append 640 zc (signRepeat 640 zc * 2 ^ 339) rest
  let z := padRightW 224 d z0
  have hword_eq : word = clippedQuote 224 n orig z d := by
    dsimp only [word, rest, clippedQuote, z, padRightW]
    rw [show n - d = act by omega, shiftRight_shiftLeft_w, shiftRight_shiftLeft_w,
      signRepeat_eq (by decide : 0 < 640)]
  have hword (i : ℕ) (hi : i < len) :
      get 640 word i = get 640 (coarsePriceWord 224 n orig z) i := by
    rw [hword_eq]
    exact clippedQuote_digit (by decide) (by omega : d < n) (WeightSound.priceDigitsBound hz hM)
      (lowField_shiftLeft_w 224 z0.positiveReversed d (by decide))
      (lowField_shiftLeft_w 224 z0.negativeReversed d (by decide)) hi
  have hmass := readPriceMass_bound (w := 224) (n := n) (orig := orig) (m := m) z hword
  have hpaid := hf.paid hd (by decide) (by omega : 0 < n) hz hM hm ht hmass
    (fun _ hs => (readPriceDot_eq hm hs hword hmass hL).symm)
  have hup (L : ℕ) (v : ℤ) : upperPrice a.info a.data z L v = upperPrice a.info a.data z0 L v := rfl
  rw [hup] at hpaid
  have hscale : ((upperPrice a.info a.data z0 (readPriceMass len word) (readPriceDot n orig m word a.data) : ℤ) : ℝ) /
      (2 : ℝ) ^ (precision + c) =
      (((upperPrice a.info a.data z0 (readPriceMass len word) (readPriceDot n orig m word a.data) * (2 : ℤ) ^ (164 - c)) : ℤ) : ℝ) /
      (2 : ℝ) ^ (precision + 164) := by
    generalize upperPrice a.info a.data z0 (readPriceMass len word) (readPriceDot n orig m word a.data) = u
    have hexp : precision + 164 = (precision + c) + (164 - c) := by omega
    have hc1 : (((u * (2 : ℤ) ^ (164 - c)) : ℤ) : ℝ) = (u : ℝ) * (2 : ℝ) ^ (164 - c) := by
      push_cast; rfl
    rw [hexp, pow_add (2 : ℝ) (precision + c) (164 - c), hc1]
    have hne : (2 : ℝ) ^ (164 - c) ≠ 0 := ne_of_gt (pow_pos two_pos _)
    rw [mul_div_mul_right _ _ hne]
  exact hpaid.trans_eq hscale

/-! ### 224-bit Pre-Cancelled Quantization Engine -/

def quantAngle224 (pRaw qRaw : ℕ) : ℕ × ℕ :=
  let z := highMask lanes 479 N + pRaw - qRaw
  let pNet := Single.side N z pRaw - Single.side N z qRaw
  let qNet := Single.other N z qRaw - Single.other N z pRaw
  let pQ := floorPacked 108 (pNet + signRepeat lanes N * (2 ^ 108 - 1)) (highMask lanes 108 N)
  let qQ := floorPacked 108 qNet (highMask lanes 108 N)
  let u224 := resize lanes 224 17 N (pQ + qQ)
  let m224 := resize lanes 224 17 N (Single.side N z (signRepeat lanes N * ((1 <<< 224) - 1)))
  (u224, m224)

def quantDirUp224 (act x : ℕ) : ℕ :=
  resize lanes 224 (act.log2 + 1) act
    (floorPacked 160 (lowField lanes act x + signRepeat lanes act * (2 ^ 160 - 1)) (highMask lanes 160 act))

def quantDirDn224 (act x : ℕ) : ℕ :=
  resize lanes 224 (act.log2 + 1) act
    (floorPacked 160 (lowField lanes act x) (highMask lanes 160 act))

private theorem pack_sub_pack {B n : ℕ} {f g : ℕ → ℕ}
    (hle : ∀ i < n, g i ≤ f i) :
    pack B n f - pack B n g = pack B n (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  simp only [pack, ← sum_add_distrib, ← add_mul]
  apply sum_congr rfl
  intro i hi
  rw [Nat.sub_add_cancel (hle i (mem_range.mp hi))]

private theorem pack_add_pack {B n : ℕ} (f g : ℕ → ℕ) :
    pack B n f + pack B n g = pack B n (fun i => f i + g i) := by
  simp only [pack, ← sum_add_distrib, add_mul]

private theorem pack_congr_fn {B n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    pack B n f = pack B n g := by
  unfold pack
  exact sum_congr rfl fun i hi => congrArg (· * B ^ i) (h i (mem_range.mp hi))

private theorem signRepeat_mul_pack {w n c : ℕ} (hw : 0 < w) :
    signRepeat w n * c = pack (2 ^ w) n (fun _ => c) := by
  rw [signRepeat_eq hw, DickmanNat.rep_eq_pack hw, DickmanNat.pack_eq_packedNat]

private theorem lowField_lt_pow (w n x : ℕ) : lowField w n x < (2 ^ w) ^ n := by
  rw [lowField_pack]
  exact pack_lt _ fun _ _ => get_lt w x _

private theorem lowField_idem (w n x : ℕ) : lowField w n (lowField w n x) = lowField w n x := by
  rw [lowField_pack, lowField_pack]
  exact pack_congr_fn fun i hi => get_pack hi _ (fun _ _ => get_lt w x _)

private theorem top_of_diff {pRaw qRaw i : ℕ} (hi : i < N)
    (hp : ∀ j < N, get lanes pRaw j < 2 ^ 208)
    (hq : ∀ j < N, get lanes qRaw j < 2 ^ 208)
    (hpFit : pRaw < (2 ^ lanes) ^ N) (hqFit : qRaw < (2 ^ lanes) ^ N) :
    Single.top (highMask lanes 479 N + pRaw - qRaw) i ↔
      get lanes qRaw i ≤ get lanes pRaw i := by
  have hpe : pRaw = pack (2 ^ lanes) N (get lanes pRaw) := by
    rw [pack_get, Nat.mod_eq_of_lt hpFit]
  have hqe : qRaw = pack (2 ^ lanes) N (get lanes qRaw) := by
    rw [pack_get, Nat.mod_eq_of_lt hqFit]
  have hhm : highMask lanes 479 N = pack (2 ^ lanes) N (fun _ => 2 ^ 479) := by
    rw [highMask_eq_pack (by decide : 0 < lanes)]
    exact pack_congr_fn fun _ _ => by decide
  have hsum : highMask lanes 479 N + pRaw =
      pack (2 ^ lanes) N (fun j => 2 ^ 479 + get lanes pRaw j) := by
    conv_lhs => rw [hhm, hpe]
    exact pack_add_pack _ _
  have hdiff : highMask lanes 479 N + pRaw - qRaw =
      pack (2 ^ lanes) N (fun j => 2 ^ 479 + get lanes pRaw j - get lanes qRaw j) := by
    conv_lhs => rw [hsum, hqe]
    apply pack_sub_pack
    intro j hj
    have h1 := hq j hj
    have h2 : 2 ^ 208 ≤ 2 ^ 479 := by decide
    omega
  have hget : get lanes (highMask lanes 479 N + pRaw - qRaw) i =
      2 ^ 479 + get lanes pRaw i - get lanes qRaw i := by
    rw [hdiff, get_pack hi]
    intro j hj
    have h1 := hp j hj
    have h2 := hq j hj
    have h3 : 2 ^ 479 + 2 ^ 208 < 2 ^ lanes := by decide
    omega
  unfold Single.top PackedNat.flag
  rw [hget]
  by_cases hle : get lanes qRaw i ≤ get lanes pRaw i
  · have h1 := hp i hi
    have h2 : 2 ^ 208 < 2 ^ 479 := by decide
    have hdiv : (2 ^ 479 + get lanes pRaw i - get lanes qRaw i) / 2 ^ 479 = 1 := by
      have hge : 1 * 2 ^ 479 ≤ 2 ^ 479 + get lanes pRaw i - get lanes qRaw i := by omega
      have hlt : 2 ^ 479 + get lanes pRaw i - get lanes qRaw i < 2 * 2 ^ 479 := by omega
      have hle1 : 1 ≤ (2 ^ 479 + get lanes pRaw i - get lanes qRaw i) / 2 ^ 479 :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos 479)).mpr hge
      have hlt2 : (2 ^ 479 + get lanes pRaw i - get lanes qRaw i) / 2 ^ 479 < 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 479)).mpr hlt
      omega
    simp [hdiv, hle]
  · have hdiv : (2 ^ 479 + get lanes pRaw i - get lanes qRaw i) / 2 ^ 479 = 0 :=
      Nat.div_eq_of_lt (by omega)
    simp [hdiv, hle]

theorem quantAngle224_spec {pRaw qRaw : ℕ}
    (hp : ∀ j < N, get lanes pRaw j < 2 ^ 208)
    (hq : ∀ j < N, get lanes qRaw j < 2 ^ 208)
    (hpFit : pRaw < (2 ^ lanes) ^ N) (hqFit : qRaw < (2 ^ lanes) ^ N) :
    ∀ i < N,
      let p := get lanes pRaw i
      let q := get lanes qRaw i
      let u := get 224 (quantAngle224 pRaw qRaw).1 i
      let m := get 224 (quantAngle224 pRaw qRaw).2 i
      u ≤ 2 ^ 100 ∧
      (q ≤ p → m = 2 ^ 224 - 1 ∧ ((p : ℝ) - q) / 2 ^ 108 ≤ (u : ℝ)) ∧
      (p < q → m = 0 ∧ ((p : ℝ) - q) / 2 ^ 108 ≤ -(u : ℝ)) := by
  intro i hi
  set z := highMask lanes 479 N + pRaw - qRaw with hz_def
  have htop : ∀ j < N, Single.top z j ↔ get lanes qRaw j ≤ get lanes pRaw j :=
    fun j hj => top_of_diff hj hp hq hpFit hqFit
  have hpNet : Single.side N z pRaw - Single.side N z qRaw =
      pack (2 ^ lanes) N (fun j => if get lanes qRaw j ≤ get lanes pRaw j then get lanes pRaw j - get lanes qRaw j else 0) := by
    rw [Single.side_eq, Single.side_eq, pack_sub_pack]
    · apply pack_congr_fn
      intro j hj
      simp only [htop j hj]
      by_cases hle : get lanes qRaw j ≤ get lanes pRaw j <;> simp [hle]
    · intro j hj
      simp only [htop j hj]
      by_cases hle : get lanes qRaw j ≤ get lanes pRaw j <;> simp [hle]
  have hqNet : Single.other N z qRaw - Single.other N z pRaw =
      pack (2 ^ lanes) N (fun j => if get lanes qRaw j ≤ get lanes pRaw j then 0 else get lanes qRaw j - get lanes pRaw j) := by
    rw [Single.other_eq, Single.other_eq, pack_sub_pack]
    · apply pack_congr_fn
      intro j hj
      simp only [htop j hj]
      by_cases hle : get lanes qRaw j ≤ get lanes pRaw j <;> simp [hle]
    · intro j hj
      simp only [htop j hj]
      by_cases hle : get lanes qRaw j ≤ get lanes pRaw j
      · simp [hle]
      · simp [hle]; omega
  have hrep : signRepeat lanes N * (2 ^ 108 - 1) = pack (2 ^ lanes) N (fun _ => 2 ^ 108 - 1) :=
    signRepeat_mul_pack (by decide : 0 < lanes)
  have hpQ : floorPacked 108 (Single.side N z pRaw - Single.side N z qRaw + signRepeat lanes N * (2 ^ 108 - 1)) (highMask lanes 108 N) =
      pack (2 ^ lanes) N (fun j =>
        if get lanes qRaw j ≤ get lanes pRaw j then (get lanes pRaw j - get lanes qRaw j + (2 ^ 108 - 1)) / 2 ^ 108 else 0) := by
    rw [hpNet, hrep, pack_add_pack, Swift.rounded_pack (by decide : 108 ≤ lanes)]
    · apply pack_congr_fn
      intro j _
      by_cases hle : get lanes qRaw j ≤ get lanes pRaw j
      · simp [hle]
      · simp only [hle, ↓reduceIte, zero_add]
        exact Nat.div_eq_of_lt (by decide : 2 ^ 108 - 1 < 2 ^ 108)
    · intro j hj
      by_cases hle : get lanes qRaw j ≤ get lanes pRaw j
      · simp only [hle, ↓reduceIte]
        have := hp j hj
        have : 2 ^ 208 + 2 ^ 108 < 2 ^ lanes := by decide
        omega
      · simp only [hle, ↓reduceIte, zero_add]
        exact (by decide : 2 ^ 108 - 1 < 2 ^ lanes)
  have hqQ : floorPacked 108 (Single.other N z qRaw - Single.other N z pRaw) (highMask lanes 108 N) =
      pack (2 ^ lanes) N (fun j =>
        if get lanes qRaw j ≤ get lanes pRaw j then 0 else (get lanes qRaw j - get lanes pRaw j) / 2 ^ 108) := by
    rw [hqNet, Swift.rounded_pack (by decide : 108 ≤ lanes)]
    · apply pack_congr_fn
      intro j _
      by_cases hle : get lanes qRaw j ≤ get lanes pRaw j <;> simp [hle]
    · intro j hj
      by_cases hle : get lanes qRaw j ≤ get lanes pRaw j
      · simp [hle]
      · simp only [hle, ↓reduceIte]
        have := hq j hj
        have : 2 ^ 208 < 2 ^ lanes := by decide
        omega
  have hu480 : floorPacked 108 (Single.side N z pRaw - Single.side N z qRaw + signRepeat lanes N * (2 ^ 108 - 1)) (highMask lanes 108 N) +
      floorPacked 108 (Single.other N z qRaw - Single.other N z pRaw) (highMask lanes 108 N) =
      pack (2 ^ lanes) N (fun j =>
        if get lanes qRaw j ≤ get lanes pRaw j then
          (get lanes pRaw j - get lanes qRaw j + (2 ^ 108 - 1)) / 2 ^ 108
        else (get lanes qRaw j - get lanes pRaw j) / 2 ^ 108) := by
    rw [hpQ, hqQ, pack_add_pack]
    apply pack_congr_fn
    intro j _
    by_cases hle : get lanes qRaw j ≤ get lanes pRaw j <;> simp [hle]
  have hu_lt : ∀ j < N,
      (if get lanes qRaw j ≤ get lanes pRaw j then
        (get lanes pRaw j - get lanes qRaw j + (2 ^ 108 - 1)) / 2 ^ 108
       else (get lanes qRaw j - get lanes pRaw j) / 2 ^ 108) ≤ 2 ^ 100 := by
    intro j hj
    have hmul : 2 ^ 100 * 2 ^ 108 = 2 ^ 208 := by rw [← pow_add]
    by_cases hle : get lanes qRaw j ≤ get lanes pRaw j
    · simp only [hle, ↓reduceIte]
      have h1 : get lanes pRaw j - get lanes qRaw j < 2 ^ 208 := by have := hp j hj; omega
      have h2 : get lanes pRaw j - get lanes qRaw j + (2 ^ 108 - 1) < (2 ^ 100 + 1) * 2 ^ 108 := by
        rw [Nat.add_mul, one_mul, hmul]
        have : 2 ^ 108 - 1 < 2 ^ 108 := Nat.sub_lt (Nat.two_pow_pos 108) (by decide)
        omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 108)).mpr h2)
    · simp only [hle, ↓reduceIte]
      have h1 : get lanes qRaw j - get lanes pRaw j < 2 ^ 208 := by have := hq j hj; omega
      exact le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 108)).mpr (by rw [hmul]; omega))
  have hu_get : get 224 (quantAngle224 pRaw qRaw).1 i =
      if get lanes qRaw i ≤ get lanes pRaw i then
        (get lanes pRaw i - get lanes qRaw i + (2 ^ 108 - 1)) / 2 ^ 108
      else (get lanes qRaw i - get lanes pRaw i) / 2 ^ 108 := by
    dsimp only [quantAngle224]
    rw [hu480, get_resize (by decide : 224 ≤ lanes) (by decide : N ≤ 2 ^ 17) _ hi, get_pack hi]
    · intro j hj; exact (hu_lt j hj).trans_lt (by decide)
    · intro j hj
      rw [get_pack hj]
      · exact (hu_lt j hj).trans_lt (by decide)
      · intro k hk; exact (hu_lt k hk).trans_lt (by decide)
  have hm480 : Single.side N z (signRepeat lanes N * ((1 <<< 224) - 1)) =
      pack (2 ^ lanes) N (fun j => if get lanes qRaw j ≤ get lanes pRaw j then 2 ^ 224 - 1 else 0) := by
    have hrep2 : signRepeat lanes N * ((1 <<< 224) - 1) = pack (2 ^ lanes) N (fun _ => 2 ^ 224 - 1) := by
      rw [signRepeat_mul_pack (by decide : 0 < lanes)]
      exact pack_congr_fn fun _ _ => by rw [Nat.shiftLeft_eq, one_mul]
    rw [Single.side_eq, hrep2]
    apply pack_congr_fn
    intro j hj
    have hgp : get lanes (pack (2 ^ lanes) N (fun _ => 2 ^ 224 - 1)) j = 2 ^ 224 - 1 :=
      get_pack hj (fun _ => 2 ^ 224 - 1) (fun _ _ => by decide)
    simp only [htop j hj, hgp]
  have hm_get : get 224 (quantAngle224 pRaw qRaw).2 i =
      if get lanes qRaw i ≤ get lanes pRaw i then 2 ^ 224 - 1 else 0 := by
    dsimp only [quantAngle224]
    rw [hm480, get_resize (by decide : 224 ≤ lanes) (by decide : N ≤ 2 ^ 17) _ hi, get_pack hi]
    · intro _ _; split_ifs <;> decide
    · intro j hj
      rw [get_pack hj]
      · split_ifs <;> decide
      · intro _ _; split_ifs <;> decide
  refine ⟨by rw [hu_get]; exact hu_lt i hi, ?_, ?_⟩
  · intro hle
    refine ⟨by rw [hm_get, ite_eq_left hle], ?_⟩
    rw [hu_get, ite_eq_left hle]
    have hdiff : ((get lanes pRaw i : ℝ) - (get lanes qRaw i : ℝ)) = ((get lanes pRaw i - get lanes qRaw i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]
    rw [hdiff]
    have hup := DickmanNat.le_up (get lanes pRaw i - get lanes qRaw i) (2 ^ 108) (Nat.two_pow_pos 108)
    rw [DickmanNat.up, Nat.add_sub_assoc (Nat.two_pow_pos 108)] at hup
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hup
  · intro hlt
    have hnle : ¬ get lanes qRaw i ≤ get lanes pRaw i := by omega
    refine ⟨by rw [hm_get, ite_eq_right hnle], ?_⟩
    rw [hu_get, ite_eq_right hnle]
    have hdiff : ((get lanes pRaw i : ℝ) - (get lanes qRaw i : ℝ)) = -((get lanes qRaw i - get lanes pRaw i : ℕ) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]; ring
    rw [hdiff, neg_div]
    apply neg_le_neg
    have hdiv := Nat.cast_div_le (α := ℝ) (m := get lanes qRaw i - get lanes pRaw i) (n := 2 ^ 108)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdiv

theorem quantDirUp224_spec {act x : ℕ} (hx : ∀ i < act, get lanes x i < 2 ^ 251) :
    ∀ i < act,
      get 224 (quantDirUp224 act x) i ≤ 2 ^ 91 ∧
      (get lanes x i : ℝ) / 2 ^ 160 ≤ (get 224 (quantDirUp224 act x) i : ℝ) := by
  intro i hi
  have hrep : signRepeat lanes act * (2 ^ 160 - 1) = pack (2 ^ lanes) act (fun _ => 2 ^ 160 - 1) :=
    signRepeat_mul_pack (by decide : 0 < lanes)
  have hfl : floorPacked 160 (lowField lanes act x + signRepeat lanes act * (2 ^ 160 - 1)) (highMask lanes 160 act) =
      pack (2 ^ lanes) act (fun j => (get lanes x j + (2 ^ 160 - 1)) / 2 ^ 160) := by
    rw [lowField_pack, hrep, pack_add_pack, Swift.rounded_pack (by decide : 160 ≤ lanes)]
    intro j hj
    have := hx j hj
    have : 2 ^ 251 + 2 ^ 160 < 2 ^ lanes := by decide
    omega
  have hle91 : ∀ j < act, (get lanes x j + (2 ^ 160 - 1)) / 2 ^ 160 ≤ 2 ^ 91 := by
    intro j hj
    have h1 := hx j hj
    have hmul : 2 ^ 91 * 2 ^ 160 = 2 ^ 251 := by rw [← pow_add]
    have h2 : get lanes x j + (2 ^ 160 - 1) < (2 ^ 91 + 1) * 2 ^ 160 := by
      rw [Nat.add_mul, one_mul, hmul]
      have : 2 ^ 160 - 1 < 2 ^ 160 := Nat.sub_lt (Nat.two_pow_pos 160) (by decide)
      omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 160)).mpr h2)
  have hget : get 224 (quantDirUp224 act x) i = (get lanes x i + (2 ^ 160 - 1)) / 2 ^ 160 := by
    unfold quantDirUp224
    rw [hfl, get_resize (by decide : 224 ≤ lanes) Nat.lt_log2_self.le _ hi, get_pack hi]
    · intro j hj; exact (hle91 j hj).trans_lt (by decide)
    · intro j hj
      rw [get_pack hj]
      · exact (hle91 j hj).trans_lt (by decide)
      · intro k hk; exact (hle91 k hk).trans_lt (by decide)
  rw [hget]
  refine ⟨hle91 i hi, ?_⟩
  have hup := DickmanNat.le_up (get lanes x i) (2 ^ 160) (Nat.two_pow_pos 160)
  rw [DickmanNat.up, Nat.add_sub_assoc (Nat.two_pow_pos 160)] at hup
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hup

theorem quantDirDn224_spec {act x : ℕ} (hx : ∀ i < act, get lanes x i < 2 ^ 251) :
    ∀ i < act,
      get 224 (quantDirDn224 act x) i < 2 ^ 91 ∧
      (get 224 (quantDirDn224 act x) i : ℝ) ≤ (get lanes x i : ℝ) / 2 ^ 160 := by
  intro i hi
  have hfl : floorPacked 160 (lowField lanes act x) (highMask lanes 160 act) =
      pack (2 ^ lanes) act (fun j => get lanes x j / 2 ^ 160) := by
    rw [lowField_pack, Swift.rounded_pack (by decide : 160 ≤ lanes)]
    intro j hj
    exact (hx j hj).trans (by decide)
  have hlt91 : ∀ j < act, get lanes x j / 2 ^ 160 < 2 ^ 91 := by
    intro j hj
    have h1 := hx j hj
    have hmul : 2 ^ 91 * 2 ^ 160 = 2 ^ 251 := by rw [← pow_add]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 160)).mpr (by rw [hmul]; exact h1)
  have hget : get 224 (quantDirDn224 act x) i = get lanes x i / 2 ^ 160 := by
    unfold quantDirDn224
    rw [hfl, get_resize (by decide : 224 ≤ lanes) Nat.lt_log2_self.le _ hi, get_pack hi]
    · intro j hj; exact (hlt91 j hj).trans (by decide)
    · intro j hj
      rw [get_pack hj]
      · exact (hlt91 j hj).trans (by decide)
      · intro k hk; exact (hlt91 k hk).trans (by decide)
  rw [hget]
  refine ⟨hlt91 i hi, ?_⟩
  have hdiv := Nat.cast_div_le (α := ℝ) (m := get lanes x i) (n := 2 ^ 160)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdiv

def guardFirst (b : Bool) (r : Bool × ℤ) : Bool × ℤ := (b && r.1, r.2)

theorem guardFirst_snd (b : Bool) (r : Bool × ℤ) : (guardFirst b r).2 = r.2 := rfl

noncomputable def fastWeight224 (angTbl : ℕ → ℕ × ℕ) (chFirst chActive dUp dDn allM errFn : ℕ → ℕ)
    (y : ℕ) : SignedWeight :=
  let k := y % 4
  let first := chFirst k
  let act := chActive k
  let off := N - (first + act)
  let um := angTbl (y / 4)
  let uSlice := lowField 224 act (um.1 >>> (224 * off))
  let mSlice := lowField 224 act (um.2 >>> (224 * off))
  let mergedD := (dUp k &&& mSlice) + (dDn k &&& (allM k - mSlice))
  let r := Batch.fast 224 16 act uSlice mergedD
  let p := r &&& mSlice
  let q := r - p
  ⟨p, q, digitSum 224 p, digitSum 224 q, errFn (y / 4)⟩

noncomputable def fastRate224 (c : ℕ) (angTbl : ℕ → ℕ × ℕ) (m : ℕ)
    (chFirst chActive dUp dDn allM errFn : ℕ → ℕ) : Rate :=
  Rate.one fun a y =>
    guardFirst (decide (y < 212 ∧ a.info.first = chFirst (y % 4)))
      (directQuote224 c a m (chActive (y % 4)) (fastWeight224 angTbl chFirst chActive dUp dDn allM errFn y))

private theorem allM_eq_pack (act : ℕ) :
    (1 <<< (224 * act)) - 1 = pack (2 ^ 224) act (fun _ => 2 ^ 224 - 1) := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]
  induction act with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, sum_range_succ, ← pack, ← ih, pow_succ]
    have h1 : 1 ≤ (2 ^ 224) ^ n := Nat.one_le_pow n _ (Nat.two_pow_pos 224)
    have h2 : 1 ≤ (2 ^ 224) ^ n * 2 ^ 224 := Nat.mul_pos h1 (Nat.two_pow_pos 224)
    have h3 : 1 ≤ 2 ^ 224 := by decide
    zify [h1, h2, h3]
    ring

theorem fastWeight224_sound {c : ℕ} {angTbl : ℕ → ℕ × ℕ} {chFirst chActive dUp dDn allM errFn : ℕ → ℕ}
    {y : ℕ} {W : Fin (chActive (y % 4)) → ℝ} {dVal : Fin (chActive (y % 4)) → ℝ} {aVal : Fin (chActive (y % 4)) → ℝ}
    {pRaw qRaw : ℕ}
    (hactN : chFirst (y % 4) + chActive (y % 4) ≤ N)
    (hang : angTbl (y / 4) = quantAngle224 pRaw qRaw)
    (hp : ∀ j < N, get lanes pRaw j < 2 ^ 208)
    (hq : ∀ j < N, get lanes qRaw j < 2 ^ 208)
    (hpFit : pRaw < (2 ^ lanes) ^ N) (hqFit : qRaw < (2 ^ lanes) ^ N)
    (hA : ∀ i : Fin (chActive (y % 4)),
      aVal i ≤ ((get lanes pRaw (N - (chFirst (y % 4) + chActive (y % 4)) + (chActive (y % 4) - 1 - i.val)) : ℝ) -
             (get lanes qRaw (N - (chFirst (y % 4) + chActive (y % 4)) + (chActive (y % 4) - 1 - i.val)) : ℝ)) / 2 ^ 108)
    (hDnn : ∀ i, 0 ≤ dVal i)
    (hW : ∀ i, W i = dVal i * aVal i)
    (hDUp_lt : ∀ j < chActive (y % 4), get 224 (dUp (y % 4)) j ≤ 2 ^ 106)
    (hDDn_lt : ∀ j < chActive (y % 4), get 224 (dDn (y % 4)) j < 2 ^ 106)
    (hDUp_ge : ∀ i : Fin (chActive (y % 4)),
      dVal i ≤ (get 224 (dUp (y % 4)) (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ c)
    (hDDn_le : ∀ i : Fin (chActive (y % 4)),
      (get 224 (dDn (y % 4)) (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ c ≤ dVal i)
    (hallM : allM (y % 4) = (1 <<< (224 * chActive (y % 4))) - 1)
    (herr : ∀ i, W i ≤ (errFn (y / 4) : ℝ) / 2 ^ c) :
    WeightSound 224 c (chActive (y % 4)) W (fastWeight224 angTbl chFirst chActive dUp dDn allM errFn y) := by
  let k := y % 4
  let first := chFirst k
  let act := chActive k
  let off := N - (first + act)
  have hact_le : act ≤ 2 ^ 17 := (Nat.le_add_left act first).trans (hactN.trans (by decide))
  let uSlice := lowField 224 act ((angTbl (y / 4)).1 >>> (224 * off))
  let mSlice := lowField 224 act ((angTbl (y / 4)).2 >>> (224 * off))
  let mergedD := (dUp k &&& mSlice) + (dDn k &&& (allM k - mSlice))
  let r := Batch.fast 224 16 act uSlice mergedD
  let p := r &&& mSlice
  let q := r - p
  have hspec := quantAngle224_spec hp hq hpFit hqFit
  have hmSlice_get : ∀ j < act,
      get 224 mSlice j = if get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) then 2 ^ 224 - 1 else 0 := by
    intro j hj
    have hoj : off + j < N := by have h1 : first + act ≤ N := hactN; omega
    rw [show mSlice = lowField 224 act ((angTbl (y / 4)).2 >>> (224 * off)) from rfl,
      get_lowField 224 _ hj, get_shiftRight, hang]
    by_cases hle : get lanes qRaw (off + j) ≤ get lanes pRaw (off + j)
    · rw [ite_eq_left hle]; exact ((hspec (off + j) hoj).2.1 hle).1
    · rw [ite_eq_right hle]; exact ((hspec (off + j) hoj).2.2 (by omega)).1
  have huSlice_le : ∀ j < act, get 224 uSlice j ≤ 2 ^ 100 := by
    intro j hj
    have hoj : off + j < N := by have h1 : first + act ≤ N := hactN; omega
    rw [show uSlice = lowField 224 act ((angTbl (y / 4)).1 >>> (224 * off)) from rfl,
      get_lowField 224 _ hj, get_shiftRight, hang]
    exact (hspec (off + j) hoj).1
  have hall_sub : allM k - mSlice =
      pack (2 ^ 224) act (fun j => if get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) then 0 else 2 ^ 224 - 1) := by
    have ha : allM k = pack (2 ^ 224) act (fun _ => 2 ^ 224 - 1) := by
      rw [hallM, allM_eq_pack]
    have hm : mSlice = pack (2 ^ 224) act (fun j => get 224 mSlice j) := by
      rw [← lowField_pack, show mSlice = lowField 224 act _ from rfl, lowField_idem]
    rw [ha, hm, pack_sub_pack]
    · apply pack_congr_fn
      intro j hj
      rw [hmSlice_get j hj]
      by_cases hle : get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) <;> simp [hle]
    · intro j hj
      rw [hmSlice_get j hj]
      by_cases hle : get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) <;> simp [hle]
  have hmSlice_lt : mSlice < (2 ^ 224) ^ act := lowField_lt_pow 224 act _
  have hcomp_lt : allM k - mSlice < (2 ^ 224) ^ act := by
    rw [hall_sub]
    exact pack_lt _ fun _ _ => by split_ifs <;> decide
  have hland1 : dUp k &&& mSlice =
      pack (2 ^ 224) act (fun j => if get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) then get 224 (dUp k) j else 0) := by
    have hlt : (dUp k &&& mSlice) < (2 ^ 224) ^ act := Nat.and_le_right.trans_lt hmSlice_lt
    rw [← Nat.mod_eq_of_lt hlt, ← pack_get]
    apply pack_congr_fn
    intro j hj
    rw [get_land, hmSlice_get j hj]
    by_cases hle : get lanes qRaw (off + j) ≤ get lanes pRaw (off + j)
    · rw [ite_eq_left hle, ite_eq_left hle, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (get_lt 224 _ _)]
    · rw [ite_eq_right hle, ite_eq_right hle, Nat.and_zero]
  have hland2 : dDn k &&& (allM k - mSlice) =
      pack (2 ^ 224) act (fun j => if get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) then 0 else get 224 (dDn k) j) := by
    have hlt : (dDn k &&& (allM k - mSlice)) < (2 ^ 224) ^ act := Nat.and_le_right.trans_lt hcomp_lt
    rw [← Nat.mod_eq_of_lt hlt, ← pack_get]
    apply pack_congr_fn
    intro j hj
    rw [get_land, hall_sub, get_pack hj _ (fun _ _ => by split_ifs <;> decide)]
    by_cases hle : get lanes qRaw (off + j) ≤ get lanes pRaw (off + j)
    · rw [ite_eq_left hle, ite_eq_left hle, Nat.and_zero]
    · rw [ite_eq_right hle, ite_eq_right hle, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (get_lt 224 _ _)]
  have hmerged : mergedD =
      pack (2 ^ 224) act (fun j => if get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) then get 224 (dUp k) j else get 224 (dDn k) j) := by
    rw [show mergedD = (dUp k &&& mSlice) + (dDn k &&& (allM k - mSlice)) from rfl, hland1, hland2, pack_add_pack]
    apply pack_congr_fn
    intro j _
    by_cases hle : get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) <;> simp [hle]
  have hmerged_get : ∀ j < act,
      get 224 mergedD j = if get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) then get 224 (dUp k) j else get 224 (dDn k) j := by
    intro j hj
    rw [hmerged, get_pack hj]
    intro _ _; split_ifs <;> exact get_lt 224 _ _
  have hmerged_le : ∀ j < act, get 224 mergedD j ≤ 2 ^ 106 := by
    intro j hj
    rw [hmerged_get j hj]
    split_ifs
    · exact hDUp_lt j hj
    · exact (hDDn_lt j hj).le
  have hprod_lt : ∀ i < act, ∀ j < act, get 224 uSlice i * get 224 mergedD j < 2 ^ 224 := by
    intro i hi j hj
    exact (Nat.mul_le_mul (huSlice_le i hi) (hmerged_le j hj)).trans_lt (by decide)
  have hr_eq : r = pack (2 ^ 224) act (fun j => get 224 uSlice j * get 224 mergedD j) :=
    Batch.fast_eq (by decide : 0 < 224) (by decide : 0 < 16) hprod_lt
  have hr_get : ∀ j < act, get 224 r j = get 224 uSlice j * get 224 mergedD j := by
    intro j hj
    rw [hr_eq, get_pack hj]
    intro l hl; exact hprod_lt l hl l hl
  have hp_eq : p = pack (2 ^ 224) act (fun j =>
      if get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) then get 224 uSlice j * get 224 (dUp k) j else 0) := by
    have hlt : p < (2 ^ 224) ^ act := Nat.and_le_right.trans_lt hmSlice_lt
    rw [← Nat.mod_eq_of_lt hlt, ← pack_get]
    apply pack_congr_fn
    intro j hj
    rw [show p = r &&& mSlice from rfl, get_land, hr_get j hj, hmerged_get j hj, hmSlice_get j hj]
    by_cases hle : get lanes qRaw (off + j) ≤ get lanes pRaw (off + j)
    · rw [ite_eq_left hle, ite_eq_left hle, ite_eq_left hle, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt ((Nat.mul_le_mul (huSlice_le j hj) (hDUp_lt j hj)).trans_lt (by decide))]
    · rw [ite_eq_right hle, ite_eq_right hle, ite_eq_right hle, Nat.and_zero]
  have hq_eq : q = pack (2 ^ 224) act (fun j =>
      if get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) then 0 else get 224 uSlice j * get 224 (dDn k) j) := by
    rw [show q = r - p from rfl, hr_eq, hp_eq, pack_sub_pack]
    · apply pack_congr_fn
      intro j hj
      rw [hmerged_get j hj]
      by_cases hle : get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) <;> simp [hle]
    · intro j hj
      rw [hmerged_get j hj]
      by_cases hle : get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) <;> simp [hle]
  have hp_get : ∀ j < act, get 224 p j =
      if get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) then get 224 uSlice j * get 224 (dUp k) j else 0 := by
    intro j hj
    rw [hp_eq, get_pack hj]
    intro l hl
    split_ifs
    · exact (Nat.mul_le_mul (huSlice_le l hl) (hDUp_lt l hl)).trans_lt (by decide)
    · exact Nat.two_pow_pos 224
  have hq_get : ∀ j < act, get 224 q j =
      if get lanes qRaw (off + j) ≤ get lanes pRaw (off + j) then 0 else get 224 uSlice j * get 224 (dDn k) j := by
    intro j hj
    rw [hq_eq, get_pack hj]
    intro l hl
    split_ifs
    · exact Nat.two_pow_pos 224
    · exact (Nat.mul_le_mul (huSlice_le l hl) (hDDn_lt l hl).le).trans_lt (by decide)
  have hp_fit : p < (2 ^ 224) ^ act := Nat.and_le_right.trans_lt hmSlice_lt
  have hq_fit : q < (2 ^ 224) ^ act := by
    rw [hq_eq]
    exact pack_lt _ fun l hl => by
      split_ifs
      · exact Nat.two_pow_pos 224
      · exact (Nat.mul_le_mul (huSlice_le l hl) (hDDn_lt l hl).le).trans_lt (by decide)
  have hp_sum_lt : (∑ j ∈ range act, get 224 p j) < 2 ^ 224 - 1 := by
    calc (∑ j ∈ range act, get 224 p j)
        ≤ ∑ _j ∈ range act, 2 ^ 206 := by
          apply sum_le_sum; intro j hj
          have hj' := mem_range.mp hj
          rw [hp_get j hj']
          split_ifs
          · exact (Nat.mul_le_mul (huSlice_le j hj') (hDUp_lt j hj')).trans_eq (by rw [← pow_add])
          · exact Nat.zero_le _
      _ = act * 2 ^ 206 := by rw [sum_const, card_range, smul_eq_mul]
      _ ≤ 2 ^ 17 * 2 ^ 206 := Nat.mul_le_mul_right _ hact_le
      _ < 2 ^ 224 - 1 := by decide
  have hq_sum_lt : (∑ j ∈ range act, get 224 q j) < 2 ^ 224 - 1 := by
    calc (∑ j ∈ range act, get 224 q j)
        ≤ ∑ _j ∈ range act, 2 ^ 206 := by
          apply sum_le_sum; intro j hj
          have hj' := mem_range.mp hj
          rw [hq_get j hj']
          split_ifs
          · exact Nat.zero_le _
          · exact (Nat.mul_le_mul (huSlice_le j hj') (hDDn_lt j hj').le).trans_eq (by rw [← pow_add])
      _ = act * 2 ^ 206 := by rw [sum_const, card_range, smul_eq_mul]
      _ ≤ 2 ^ 17 * 2 ^ 206 := Nat.mul_le_mul_right _ hact_le
      _ < 2 ^ 224 - 1 := by decide
  refine ⟨hp_fit, hq_fit, ?_, ?_, ?_, herr⟩
  · change (∑ j ∈ range act, get 224 p j) ≤ digitSum 224 p
    have hp_pack : p = pack (2 ^ 224) act (get 224 p) := by rw [pack_get, Nat.mod_eq_of_lt hp_fit]
    conv_rhs => rw [hp_pack]
    rw [digitSum_pack _ hp_sum_lt]
  · change (∑ j ∈ range act, get 224 q j) ≤ digitSum 224 q
    have hq_pack : q = pack (2 ^ 224) act (get 224 q) := by rw [pack_get, Nat.mod_eq_of_lt hq_fit]
    conv_rhs => rw [hq_pack]
    rw [digitSum_pack _ hq_sum_lt]
  · intro i
    set j := act - 1 - i.val
    have hi_lt : i.val < act := i.isLt
    have hj : j < act := by omega
    have hoj : off + j < N := by
      have h1 : first + act ≤ N := hactN
      omega
    dsimp only [weightAt, fastWeight224]
    rw [hW i, hp_get j hj, hq_get j hj]
    have hu_eq : get 224 uSlice j = get 224 (quantAngle224 pRaw qRaw).1 (off + j) := by
      rw [show uSlice = lowField 224 act ((angTbl (y / 4)).1 >>> (224 * off)) from rfl,
        get_lowField 224 _ hj, get_shiftRight, hang]
    rw [hu_eq]
    by_cases hle : get lanes qRaw (off + j) ≤ get lanes pRaw (off + j)
    · rw [ite_eq_left hle, ite_eq_left hle, Nat.cast_zero, sub_zero, Nat.cast_mul]
      have hA' : aVal i ≤ (get 224 (quantAngle224 pRaw qRaw).1 (off + j) : ℝ) :=
        (hA i).trans ((hspec (off + j) hoj).2.1 hle).2
      have h1 : dVal i * aVal i ≤ dVal i * (get 224 (quantAngle224 pRaw qRaw).1 (off + j) : ℝ) :=
        mul_le_mul_of_nonneg_left hA' (hDnn i)
      have h2 : dVal i * (get 224 (quantAngle224 pRaw qRaw).1 (off + j) : ℝ) ≤
          ((get 224 (dUp k) j : ℝ) / 2 ^ c) * (get 224 (quantAngle224 pRaw qRaw).1 (off + j) : ℝ) :=
        mul_le_mul_of_nonneg_right (hDUp_ge i) (Nat.cast_nonneg _)
      calc dVal i * aVal i ≤ ((get 224 (dUp k) j : ℝ) / 2 ^ c) * (get 224 (quantAngle224 pRaw qRaw).1 (off + j) : ℝ) := h1.trans h2
        _ = (get 224 (quantAngle224 pRaw qRaw).1 (off + j) : ℝ) * (get 224 (dUp k) j : ℝ) / 2 ^ c := by ring
    · rw [ite_eq_right hle, ite_eq_right hle, Nat.cast_zero, zero_sub, Nat.cast_mul]
      have hA' : aVal i ≤ -(get 224 (quantAngle224 pRaw qRaw).1 (off + j) : ℝ) :=
        (hA i).trans ((hspec (off + j) hoj).2.2 (by omega)).2
      have h1 : dVal i * aVal i ≤ dVal i * -(get 224 (quantAngle224 pRaw qRaw).1 (off + j) : ℝ) :=
        mul_le_mul_of_nonneg_left hA' (hDnn i)
      have h2 : ((get 224 (dDn k) j : ℝ) / 2 ^ c) * (get 224 (quantAngle224 pRaw qRaw).1 (off + j) : ℝ) ≤
          dVal i * (get 224 (quantAngle224 pRaw qRaw).1 (off + j) : ℝ) :=
        mul_le_mul_of_nonneg_right (hDDn_le i) (Nat.cast_nonneg _)
      calc dVal i * aVal i ≤ -(dVal i * (get 224 (quantAngle224 pRaw qRaw).1 (off + j) : ℝ)) := by linarith
        _ ≤ -(((get 224 (dDn k) j : ℝ) / 2 ^ c) * (get 224 (quantAngle224 pRaw qRaw).1 (off + j) : ℝ)) := neg_le_neg h2
        _ = -((get 224 (quantAngle224 pRaw qRaw).1 (off + j) : ℝ) * (get 224 (dDn k) j : ℝ)) / 2 ^ c := by ring

theorem jetDensity_zero_of_ge {f : Family} {W : ℕ → ℝ} {stop : ℕ}
    (hf : f.Bounded) (hw : Support stop W) {k r : ℕ}
    (hr : stop ≤ r + (f.channels - k) * f.start) :
    jetDensity f W k r = 0 := by
  unfold jetDensity complement removed
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with hlt
  · by_cases hjs : j < (f.channels - k) * f.start
    · have hz := (hf (f.channels - k) (Nat.sub_le ..)).2 j hjs
      dsimp only
      rw [hz, Nat.cast_zero, zero_div, mul_zero]
    · have hw0 := hw (r + j) (by omega) hlt
      rw [hw0, zero_mul]
  · rfl

theorem jetPrice_zero_of_ge {f : Family} {W : ℕ → ℝ} {stop : ℕ}
    (hf : f.Bounded) (hw : Support stop W) {y r : ℕ}
    (hr : stop ≤ r + (f.channels - y % 4) * f.start) :
    10 ^ 10 * price (combined (erasedV (jetDensity f W)) 0) y r = 0 := by
  rw [← AngleSum.keys_angle 0 (jetDensity f W) y r, jetDensity_zero_of_ge hf hw hr, mul_zero, zero_mul]

theorem keys_mod4 (b : Fin 6) (y : ℕ) (hy : y < 212) :
    AngleSum.keys b y = AngleSum.keys b (4 * (y / 4)) := by
  have : ∀ (bv : Fin 6) (yv : Fin 212), AngleSum.keys bv yv.val = AngleSum.keys bv (4 * (yv.val / 4)) := by
    decide +kernel
  exact this b ⟨y, hy⟩

set_option maxRecDepth 32768 in
theorem fastJetRate224_sound {t : FaceTable} (htbl : ∀ s u v, t s u v = fullSigns s u v)
    {angTbl : ℕ → ℕ × ℕ}
    (hangTbl : ∀ i < 53, angTbl i = quantAngle224
      (AngleSum.wide t (AngleSum.keys 0 (4 * i)) true 0 N)
      (AngleSum.wide t (AngleSum.keys 0 (4 * i)) false 0 N))
    {m stop : ℕ} {f : Family} {W : ℕ → ℝ} {x : ℕ}
    {corr chFirst chActive dUp dDn allM : ℕ → ℕ}
    (hf : f.Bounded) (hx : RadialTable W x) (hsupp : Support stop W)
    (hc : ∀ k ≤ f.channels, corr k = priceCorr (pairCorr x (f.raw k)))
    (hcut : ∀ k < 4, stop ≤ chFirst k + chActive k + (f.channels - k) * f.start)
    (hdUp : ∀ k < 4, dUp k = quantDirUp224 (chActive k) (dirFactor (corr (f.channels - k)) (chFirst k) (chActive k) true))
    (hdDn : ∀ k < 4, dDn k = quantDirDn224 (chActive k) (dirFactor (corr (f.channels - k)) (chFirst k) (chActive k) false))
    (hallM : ∀ k < 4, allM k = (1 <<< (224 * chActive k)) - 1) :
    (fastRate224 16 angTbl m chFirst chActive dUp dDn allM
      (fun idx => strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 176)).Sound m 164
      (fun y r => 10 ^ 10 * price (combined (erasedV (jetDensity f W)) 0) y r) := by
  apply Rate.one_sound
  intro a y P ha hN hok
  simp only [guardFirst, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hy212, hfirst⟩, hq⟩ := hok
  have hk4 : y % 4 < 4 := Nat.mod_lt y (by decide)
  have hle : chActive (y % 4) ≤ a.info.length := by
    simp only [directQuote224, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2.2.2.1
  have hactN : chFirst (y % 4) + chActive (y % 4) ≤ N := by omega
  have hidx53 : y / 4 < 53 := by omega
  have hks : AngleSum.keys 0 y = AngleSum.keys 0 (4 * (y / 4)) := keys_mod4 0 y hy212
  set ks := AngleSum.keys 0 (4 * (y / 4))
  set z := priceCorr (pairCorr x (f.raw (f.channels - y % 4)))
  have hyb : ∀ i < N, get lanes (f.raw (f.channels - y % 4)) i ≤ 2 ^ 225 := (hf _ (Nat.sub_le ..)).1
  have hz : ∀ i < N, get Wide z i < 2 ^ 521 := fun i hi => priced_lt hx.cap hyb hi
  have hcorr : corr (f.channels - y % 4) = z := hc _ (Nat.sub_le ..)
  have hpRaw_lt : ∀ j < N, get lanes (AngleSum.wide t ks true 0 N) j < 2 ^ 208 :=
    AngleSum.wide_digits htbl ks true (by omega) (AngleSum.keys_room 0 (4 * (y / 4)))
  have hqRaw_lt : ∀ j < N, get lanes (AngleSum.wide t ks false 0 N) j < 2 ^ 208 :=
    AngleSum.wide_digits htbl ks false (by omega) (AngleSum.keys_room 0 (4 * (y / 4)))
  have hws_full := AngleSum.weight_sound htbl ks (first := 0) (len := N) (by omega) (AngleSum.keys_room 0 (4 * (y / 4)))
  have hpFit : AngleSum.wide t ks true 0 N < (2 ^ lanes) ^ N := hws_full.positiveFit
  have hqFit : AngleSum.wide t ks false 0 N < (2 ^ lanes) ^ N := hws_full.negativeFit
  have hdfT_lt : ∀ j < chActive (y % 4), get lanes (dirFactor z (chFirst (y % 4)) (chActive (y % 4)) true) j < 2 ^ 251 :=
    fun j hj => (dirFactor_lt hz hactN hj true).trans (by decide)
  have hdfF_lt : ∀ j < chActive (y % 4), get lanes (dirFactor z (chFirst (y % 4)) (chActive (y % 4)) false) j < 2 ^ 251 :=
    fun j hj => (dirFactor_lt hz hactN hj false).trans (by decide)
  have hws0 : WeightSound 224 16 (chActive (y % 4))
      (fun i => 10 ^ 10 * price (combined (erasedV (jetDensity f W)) 0) y (chFirst (y % 4) + i.val))
      (fastWeight224 angTbl chFirst chActive dUp dDn allM (fun idx => strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 176) y) := by
    refine fastWeight224_sound (c := 16)
      (dVal := fun i => (get Wide z (chFirst (y % 4) + i.val) : ℝ) / 2 ^ 448)
      (aVal := fun i => (ks.map (angle (chFirst (y % 4) + i.val))).sum)
      hactN (hangTbl (y / 4) hidx53) hpRaw_lt hqRaw_lt hpFit hqFit ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hallM (y % 4) hk4) ?_
    · intro i
      have hiN : chFirst (y % 4) + i.val < N := by have := i.isLt; omega
      have hab := hws_full.above ⟨chFirst (y % 4) + i.val, hiN⟩
      have hidx_eq : N - 1 - (chFirst (y % 4) + i.val) =
          N - (chFirst (y % 4) + chActive (y % 4)) + (chActive (y % 4) - 1 - i.val) := by
        have := i.isLt; omega
      simpa only [Nat.zero_add, weightAt, AngleSum.weight, hidx_eq] using hab
    · intro i; positivity
    · intro i
      have hiN : chFirst (y % 4) + i.val < N := by have := i.isLt; omega
      rw [show z = priceCorr (pairCorr x (f.raw (f.channels - y % 4))) from rfl,
        priced_real hx hyb hiN, ← hks]
      exact (AngleSum.keys_angle 0 (jetDensity f W) y (chFirst (y % 4) + i.val)).symm
    · intro j hj
      rw [hdUp (y % 4) hk4, hcorr]
      exact (quantDirUp224_spec hdfT_lt j hj).1.trans (by decide)
    · intro j hj
      rw [hdDn (y % 4) hk4, hcorr]
      exact (quantDirDn224_spec hdfF_lt j hj).1.trans_le (by decide)
    · intro i
      have hj : chActive (y % 4) - 1 - i.val < chActive (y % 4) := by have := i.isLt; omega
      rw [hdUp (y % 4) hk4, hcorr]
      have hq := (quantDirUp224_spec hdfT_lt _ hj).2
      have hpb := (priceDigit_bounds (get Wide z (chFirst (y % 4) + i.val))).2
      have hdg := dirFactor_get hz hactN hj true
      rw [show chActive (y % 4) - 1 - (chActive (y % 4) - 1 - i.val) = i.val by have := i.isLt; omega] at hdg
      rw [hdg] at hq
      calc (get Wide z (chFirst (y % 4) + i.val) : ℝ) / 2 ^ 448
          ≤ (priceDigit (get Wide z (chFirst (y % 4) + i.val)) true : ℝ) / 2 ^ 176 := hpb
        _ = ((priceDigit (get Wide z (chFirst (y % 4) + i.val)) true : ℝ) / 2 ^ 160) / 2 ^ 16 := by
            rw [div_div, ← pow_add]
        _ ≤ (get 224 (quantDirUp224 (chActive (y % 4)) (dirFactor z (chFirst (y % 4)) (chActive (y % 4)) true))
              (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 16 := div_le_div_of_nonneg_right hq (by positivity)
    · intro i
      have hj : chActive (y % 4) - 1 - i.val < chActive (y % 4) := by have := i.isLt; omega
      rw [hdDn (y % 4) hk4, hcorr]
      have hq := (quantDirDn224_spec hdfF_lt _ hj).2
      have hpb := (priceDigit_bounds (get Wide z (chFirst (y % 4) + i.val))).1
      have hdg := dirFactor_get hz hactN hj false
      rw [show chActive (y % 4) - 1 - (chActive (y % 4) - 1 - i.val) = i.val by have := i.isLt; omega] at hdg
      rw [hdg] at hq
      calc (get 224 (quantDirDn224 (chActive (y % 4)) (dirFactor z (chFirst (y % 4)) (chActive (y % 4)) false))
            (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 16
          ≤ ((priceDigit (get Wide z (chFirst (y % 4) + i.val)) false : ℝ) / 2 ^ 160) / 2 ^ 16 :=
            div_le_div_of_nonneg_right hq (by positivity)
        _ = (priceDigit (get Wide z (chFirst (y % 4) + i.val)) false : ℝ) / 2 ^ 176 := by
            rw [div_div, ← pow_add]
        _ ≤ (get Wide z (chFirst (y % 4) + i.val) : ℝ) / 2 ^ 448 := hpb
    · intro i
      have hiN : chFirst (y % 4) + i.val < N := by have := i.isLt; omega
      have hupA := hws_full.upper ⟨chFirst (y % 4) + i.val, hiN⟩
      have hupD : (get Wide z (chFirst (y % 4) + i.val) : ℝ) / 2 ^ 448 ≤ (2 : ℝ) ^ 250 / 2 ^ 176 := by
        have := (priceDigit_bounds (get Wide z (chFirst (y % 4) + i.val))).2
        have hlt := priceDigit_lt (hz _ hiN) true
        exact this.trans (div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) (by positivity))
      have hW_eq : 10 ^ 10 * price (combined (erasedV (jetDensity f W)) 0) y (chFirst (y % 4) + i.val) =
          (get Wide z (chFirst (y % 4) + i.val) : ℝ) / 2 ^ 448 * (ks.map (angle (chFirst (y % 4) + i.val))).sum := by
        rw [show z = priceCorr (pairCorr x (f.raw (f.channels - y % 4))) from rfl,
          priced_real hx hyb hiN, ← hks]
        exact (AngleSum.keys_angle 0 (jetDensity f W) y (chFirst (y % 4) + i.val)).symm
      rw [hW_eq]
      have hA_le : (ks.map (angle (chFirst (y % 4) + i.val))).sum ≤ ((strideSum ks * 2 ^ 194 : ℕ) : ℝ) / 2 ^ 108 := by
        simpa only [Nat.zero_add, AngleSum.weight] using hupA
      have hmul : (get Wide z (chFirst (y % 4) + i.val) : ℝ) / 2 ^ 448 *
          (ks.map (angle (chFirst (y % 4) + i.val))).sum ≤
          ((2 : ℝ) ^ 250 / 2 ^ 176) * (((strideSum ks * 2 ^ 194 : ℕ) : ℝ) / 2 ^ 108) := by
        have hnn : (0 : ℝ) ≤ ((strideSum ks * 2 ^ 194 : ℕ) : ℝ) / 2 ^ 108 := by positivity
        calc _ ≤ (get Wide z (chFirst (y % 4) + i.val) : ℝ) / 2 ^ 448 *
              (((strideSum ks * 2 ^ 194 : ℕ) : ℝ) / 2 ^ 108) :=
              mul_le_mul_of_nonneg_left hA_le (by positivity)
          _ ≤ ((2 : ℝ) ^ 250 / 2 ^ 176) * (((strideSum ks * 2 ^ 194 : ℕ) : ℝ) / 2 ^ 108) :=
              mul_le_mul_of_nonneg_right hupD hnn
      refine hmul.trans_eq ?_
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        div_mul_div_comm, ← pow_add]
      have h1 : (2 : ℝ) ^ 250 * ((strideSum ks : ℝ) * (2 : ℝ) ^ 194) =
          (strideSum ks : ℝ) * (2 : ℝ) ^ 176 * (2 : ℝ) ^ (176 + 108 - 16) := by
        rw [mul_assoc, ← pow_add, show 176 + (176 + 108 - 16) = 250 + 194 by decide, pow_add]; ring
      have h2 : (2 : ℝ) ^ (176 + 108) = (2 : ℝ) ^ 16 * (2 : ℝ) ^ (176 + 108 - 16) := by
        rw [← pow_add]
      rw [h1, h2, mul_div_mul_right _ _ (ne_of_gt (pow_pos (by norm_num) _))]
  have hws : WeightSound 224 16 a.info.length
      (fun i => 10 ^ 10 * price (combined (erasedV (jetDensity f W)) 0) y (a.info.first + i.val))
      (padRightW 224 (a.info.length - chActive (y % 4))
        (fastWeight224 angTbl chFirst chActive dUp dDn allM (fun idx => strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 176) y)) := by
    rw [hfirst]
    exact weightSound_padRightW (w := 224) (b := 16) (first := chFirst (y % 4)) (len := a.info.length)
      (m := chActive (y % 4)) (F := fun r => 10 ^ 10 * price (combined (erasedV (jetDensity f W)) 0) y r)
      (z := fastWeight224 angTbl chFirst chActive dUp dDn allM (fun idx => strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 176) y)
      (by omega) hle (fun i _ hi => jetPrice_zero_of_ge hf hsupp (by have := hcut (y % 4) hk4; omega)) hws0
  rw [guardFirst_snd]
  exact directQuote224_sound (c := 16) (by omega) ha hws hq

private theorem priceNum_pos (r : ℕ) : 0 < priceNum r := by
  unfold priceNum
  split_ifs <;> decide

theorem palmPrice_zero_of_shift {p : RankData} {q y r cut : ℕ}
    (ctx : PalmSetup p 0 q) (hl : rankMaskFirst 0 40 ≤ rankMaskEnd 0)
    (hrN : r < N) (hrc : cut ≤ r) (hsh : palmCorr p 0 (3 - y % 4) >>> (lanes * cut) = 0) :
    10 ^ 10 * price (combined (p.outerRadial (physicalSourceRadialMask 0 q 40)) 0) y r = 0 := by
  have hz : get lanes (palmCorr p 0 (3 - y % 4)) r = 0 := by
    have hlt : palmCorr p 0 (3 - y % 4) < (2 ^ lanes) ^ cut := by
      rw [← pow_mul]
      exact Store.shifted_zero hsh
    rw [get_eq_div_mod]
    have hle : (2 ^ lanes) ^ cut ≤ (2 ^ lanes) ^ r := Nat.pow_le_pow_right (by positivity) hrc
    rw [Nat.div_eq_of_lt (hlt.trans_le hle), Nat.zero_mod]
  have heq : get lanes (palmCorr p 0 (3 - y % 4)) r =
      priceNum r * get lanes (p.erasedPacked (3 - y % 4) (rankMaskFirst 0 40) (rankMaskEnd 0)) r := by
    rw [palmCorr, pricedFields_eq, get_pack hrN]
    intro j hj
    exact (Nat.mul_le_mul (priceNum_le j) (erasedPacked_bound ctx.hr ctx.ho (3 - y % 4) hl ctx.hn hj)).trans_lt
      (by decide +kernel)
  rw [heq] at hz
  have hzero : get lanes (p.erasedPacked (3 - y % 4) (rankMaskFirst 0 40) (rankMaskEnd 0)) r = 0 :=
    (Nat.mul_eq_zero.mp hz).resolve_left (priceNum_pos r).ne'
  have hed : p.erasedDensity (palmWindow 0) (3 - y % 4) r = 0 := by
    have hg := p.erasedPacked_get ctx.hr ctx.ho (3 - y % 4) hl ctx.hn hrN
    rw [hzero, Nat.cast_zero, zero_div] at hg
    exact hg.symm
  rw [window_eq ctx.hq ctx.nonlow]
  change 10 ^ 10 * price (combined (erasedV (fun k r => p.erasedDensity (palmWindow 0) (3 - k) r)) 0) y r = 0
  rw [← AngleSum.keys_angle 0 (fun k r => p.erasedDensity (palmWindow 0) (3 - k) r) y r, hed, mul_zero, zero_mul]

set_option maxRecDepth 32768 in
theorem fastPalmRate224_sound {t : FaceTable} (htbl : ∀ s u v, t s u v = fullSigns s u v)
    {angTbl : ℕ → ℕ × ℕ}
    (hangTbl : ∀ i < 53, angTbl i = quantAngle224
      (AngleSum.wide t (AngleSum.keys 0 (4 * i)) true 0 N)
      (AngleSum.wide t (AngleSum.keys 0 (4 * i)) false 0 N))
    {m : ℕ} {p : RankData} {q : ℕ}
    {corr chFirst chActive dUp dDn allM : ℕ → ℕ}
    (ctx : PalmSetup p 0 q) (hl : rankMaskFirst 0 40 ≤ rankMaskEnd 0)
    (hc : ∀ k ≤ 3, corr k = palmCorr p 0 k)
    (hsh : ∀ k < 4, corr (3 - k) >>> (lanes * (chFirst k + chActive k)) = 0)
    (hdUp : ∀ k < 4, dUp k = quantDirUp224 (chActive k)
      (revResize lanes lanes ((chActive k).log2 + 1) (chActive k) (corr (3 - k) >>> (lanes * chFirst k))))
    (hdDn : ∀ k < 4, dDn k = quantDirDn224 (chActive k)
      (revResize lanes lanes ((chActive k).log2 + 1) (chActive k) (corr (3 - k) >>> (lanes * chFirst k))))
    (hallM : ∀ k < 4, allM k = (1 <<< (224 * chActive k)) - 1) :
    (fastRate224 32 angTbl m chFirst chActive dUp dDn allM
      (fun idx => DickmanNat.up (strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 194 * (10 ^ 10 * N * RankData.rawScale)) (2 ^ 268))).Sound m 164
      (fun y r => 10 ^ 10 * price (combined (p.outerRadial (physicalSourceRadialMask 0 q 40)) 0) y r) := by
  apply Rate.one_sound
  intro a y P ha hN hok
  simp only [guardFirst, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hy212, hfirst⟩, hq⟩ := hok
  have hk4 : y % 4 < 4 := Nat.mod_lt y (by decide)
  have hle : chActive (y % 4) ≤ a.info.length := by
    simp only [directQuote224, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2.2.2.1
  have hactN : chFirst (y % 4) + chActive (y % 4) ≤ N := by omega
  have hidx53 : y / 4 < 53 := by omega
  have hks : AngleSum.keys 0 y = AngleSum.keys 0 (4 * (y / 4)) := keys_mod4 0 y hy212
  set ks := AngleSum.keys 0 (4 * (y / 4))
  set lo := rankMaskFirst 0 40
  set hi := rankMaskEnd 0
  set k := 3 - y % 4
  set z := p.outerFactor k lo hi (chFirst (y % 4)) (chActive (y % 4))
  set err := 10 ^ 10 * N * RankData.rawScale
  have he_lt : err < 2 ^ 251 := by decide +kernel
  have hfactor : ∀ j < chActive (y % 4), get lanes z j ≤ err := by
    intro j hj
    rw [show z = p.outerFactor k lo hi (chFirst (y % 4)) (chActive (y % 4)) from rfl,
      p.outerFactor_get ctx.hr ctx.ho _ hl ctx.hn hactN hj]
    change _ ≤ 10 ^ 10 * N * RankData.rawScale
    rw [mul_assoc]
    exact Nat.mul_le_mul (priceNum_le _) (erasedPacked_bound ctx.hr ctx.ho _ hl ctx.hn (by omega))
  have hz_lt : ∀ j < chActive (y % 4), get lanes z j < 2 ^ 251 :=
    fun j hj => (hfactor j hj).trans_lt he_lt
  have hcorr_eq : revResize lanes lanes ((chActive (y % 4)).log2 + 1) (chActive (y % 4))
      (corr k >>> (lanes * chFirst (y % 4))) = z := by
    rw [hc k (by omega)]
    simp only [z, RankData.outerFactor, memoMark_eq, palmCorr, lo, hi]
  have hpRaw_lt : ∀ j < N, get lanes (AngleSum.wide t ks true 0 N) j < 2 ^ 208 :=
    AngleSum.wide_digits htbl ks true (by omega) (AngleSum.keys_room 0 (4 * (y / 4)))
  have hqRaw_lt : ∀ j < N, get lanes (AngleSum.wide t ks false 0 N) j < 2 ^ 208 :=
    AngleSum.wide_digits htbl ks false (by omega) (AngleSum.keys_room 0 (4 * (y / 4)))
  have hws_full := AngleSum.weight_sound htbl ks (first := 0) (len := N) (by omega) (AngleSum.keys_room 0 (4 * (y / 4)))
  have hpFit : AngleSum.wide t ks true 0 N < (2 ^ lanes) ^ N := hws_full.positiveFit
  have hqFit : AngleSum.wide t ks false 0 N < (2 ^ lanes) ^ N := hws_full.negativeFit
  have hRaw : (RankData.rawScale : ℝ) = 2 ^ 192 := by
    exact_mod_cast (show RankData.rawScale = 2 ^ 192 by decide)
  have hv : ∀ i : Fin (chActive (y % 4)),
      ((get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192) =
      10 ^ 10 * facePrice (chFirst (y % 4) + i.val) * p.erasedDensity (palmWindow 0) k (chFirst (y % 4) + i.val) := by
    intro i
    have hj : chActive (y % 4) - 1 - i.val < chActive (y % 4) := by have := i.isLt; omega
    have hrev : chActive (y % 4) - 1 - (chActive (y % 4) - 1 - i.val) = i.val := by have := i.isLt; omega
    rw [show z = p.outerFactor k lo hi (chFirst (y % 4)) (chActive (y % 4)) from rfl,
      p.outerFactor_get ctx.hr ctx.ho _ hl ctx.hn hactN hj,
      hrev, Nat.cast_mul, priceNum_eq, mul_div_assoc, ← hRaw,
      p.erasedPacked_get ctx.hr ctx.ho k hl ctx.hn (by have := i.isLt; omega)]
    rfl
  have hws0 : WeightSound 224 32 (chActive (y % 4))
      (fun i => 10 ^ 10 * price (combined (p.outerRadial (physicalSourceRadialMask 0 q 40)) 0) y (chFirst (y % 4) + i.val))
      (fastWeight224 angTbl chFirst chActive dUp dDn allM
        (fun idx => DickmanNat.up (strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 194 * (10 ^ 10 * N * RankData.rawScale)) (2 ^ 268)) y) := by
    refine fastWeight224_sound (c := 32)
      (dVal := fun i => (get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192)
      (aVal := fun i => (ks.map (angle (chFirst (y % 4) + i.val))).sum)
      hactN (hangTbl (y / 4) hidx53) hpRaw_lt hqRaw_lt hpFit hqFit ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hallM (y % 4) hk4) ?_
    · intro i
      have hiN : chFirst (y % 4) + i.val < N := by have := i.isLt; omega
      have hab := hws_full.above ⟨chFirst (y % 4) + i.val, hiN⟩
      have hidx_eq : N - 1 - (chFirst (y % 4) + i.val) =
          N - (chFirst (y % 4) + chActive (y % 4)) + (chActive (y % 4) - 1 - i.val) := by
        have := i.isLt; omega
      simpa only [Nat.zero_add, weightAt, AngleSum.weight, hidx_eq] using hab
    · intro i; positivity
    · intro i
      rw [hv i, window_eq ctx.hq ctx.nonlow]
      have hka := AngleSum.keys_angle 0 (fun j r => p.erasedDensity (palmWindow 0) (3 - j) r) y (chFirst (y % 4) + i.val)
      rw [hks] at hka
      exact hka.symm
    · intro j hj
      rw [hdUp (y % 4) hk4, show 3 - y % 4 = k from rfl, hcorr_eq]
      exact (quantDirUp224_spec hz_lt j hj).1.trans (by decide)
    · intro j hj
      rw [hdDn (y % 4) hk4, show 3 - y % 4 = k from rfl, hcorr_eq]
      exact (quantDirDn224_spec hz_lt j hj).1.trans_le (by decide)
    · intro i
      have hj : chActive (y % 4) - 1 - i.val < chActive (y % 4) := by have := i.isLt; omega
      rw [hdUp (y % 4) hk4, show 3 - y % 4 = k from rfl, hcorr_eq]
      have hq := (quantDirUp224_spec hz_lt _ hj).2
      calc (get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192
          = ((get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 160) / 2 ^ 32 := by
            rw [div_div, ← pow_add]
        _ ≤ (get 224 (quantDirUp224 (chActive (y % 4)) z) (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 32 :=
            div_le_div_of_nonneg_right hq (by positivity)
    · intro i
      have hj : chActive (y % 4) - 1 - i.val < chActive (y % 4) := by have := i.isLt; omega
      rw [hdDn (y % 4) hk4, show 3 - y % 4 = k from rfl, hcorr_eq]
      have hq := (quantDirDn224_spec hz_lt _ hj).2
      calc (get 224 (quantDirDn224 (chActive (y % 4)) z) (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 32
          ≤ ((get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 160) / 2 ^ 32 :=
            div_le_div_of_nonneg_right hq (by positivity)
        _ = (get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192 := by
            rw [div_div, ← pow_add]
    · intro i
      have hiN : chFirst (y % 4) + i.val < N := by have := i.isLt; omega
      have hj : chActive (y % 4) - 1 - i.val < chActive (y % 4) := by have := i.isLt; omega
      have hupA := hws_full.upper ⟨chFirst (y % 4) + i.val, hiN⟩
      have hA_le : (ks.map (angle (chFirst (y % 4) + i.val))).sum ≤ ((strideSum ks * 2 ^ 194 : ℕ) : ℝ) / 2 ^ 108 := by
        simpa only [Nat.zero_add, AngleSum.weight] using hupA
      have hD_le : (get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192 ≤ (err : ℝ) / 2 ^ 192 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hfactor _ hj) (by positivity)
      have hW_eq : 10 ^ 10 * price (combined (p.outerRadial (physicalSourceRadialMask 0 q 40)) 0) y (chFirst (y % 4) + i.val) =
          ((get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192) * (ks.map (angle (chFirst (y % 4) + i.val))).sum := by
        rw [hv i, window_eq ctx.hq ctx.nonlow]
        have hka := AngleSum.keys_angle 0 (fun j r => p.erasedDensity (palmWindow 0) (3 - j) r) y (chFirst (y % 4) + i.val)
        rw [hks] at hka
        exact hka.symm
      rw [hW_eq]
      have hmul : ((get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192) *
          (ks.map (angle (chFirst (y % 4) + i.val))).sum ≤
          ((strideSum ks * 2 ^ 194 * err : ℕ) : ℝ) / 2 ^ 300 := by
        have hnn : (0 : ℝ) ≤ ((strideSum ks * 2 ^ 194 : ℕ) : ℝ) / 2 ^ 108 := by positivity
        calc _ ≤ ((get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192) *
              (((strideSum ks * 2 ^ 194 : ℕ) : ℝ) / 2 ^ 108) :=
              mul_le_mul_of_nonneg_left hA_le (by positivity)
          _ ≤ ((err : ℝ) / 2 ^ 192) * (((strideSum ks * 2 ^ 194 : ℕ) : ℝ) / 2 ^ 108) :=
              mul_le_mul_of_nonneg_right hD_le hnn
          _ = ((strideSum ks * 2 ^ 194 * err : ℕ) : ℝ) / 2 ^ 300 := by
              rw [div_mul_div_comm, ← pow_add, show (192 : ℕ) + 108 = 300 by decide]
              congr 1
              simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              ring
      have hup := DickmanNat.le_up (strideSum ks * 2 ^ 194 * err) (2 ^ 268) (Nat.two_pow_pos 268)
      have hup' : ((strideSum ks * 2 ^ 194 * err : ℕ) : ℝ) / 2 ^ 300 ≤
          ((DickmanNat.up (strideSum ks * 2 ^ 194 * err) (2 ^ 268) : ℕ) : ℝ) / 2 ^ 32 := by
        rw [show (300 : ℕ) = 268 + 32 by decide, pow_add, ← div_div]
        have hupR : ((strideSum ks * 2 ^ 194 * err : ℕ) : ℝ) / (2 : ℝ) ^ 268 ≤
            ((DickmanNat.up (strideSum ks * 2 ^ 194 * err) (2 ^ 268) : ℕ) : ℝ) := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using hup
        exact div_le_div_of_nonneg_right hupR (by positivity)
      exact hmul.trans hup'
  have hws : WeightSound 224 32 a.info.length
      (fun i => 10 ^ 10 * price (combined (p.outerRadial (physicalSourceRadialMask 0 q 40)) 0) y (a.info.first + i.val))
      (padRightW 224 (a.info.length - chActive (y % 4))
        (fastWeight224 angTbl chFirst chActive dUp dDn allM
          (fun idx => DickmanNat.up (strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 194 * (10 ^ 10 * N * RankData.rawScale)) (2 ^ 268)) y)) := by
    rw [hfirst]
    exact weightSound_padRightW (w := 224) (b := 32) (first := chFirst (y % 4)) (len := a.info.length)
      (m := chActive (y % 4))
      (F := fun r => 10 ^ 10 * price (combined (p.outerRadial (physicalSourceRadialMask 0 q 40)) 0) y r)
      (z := fastWeight224 angTbl chFirst chActive dUp dDn allM
        (fun idx => DickmanNat.up (strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 194 * (10 ^ 10 * N * RankData.rawScale)) (2 ^ 268)) y)
      (by omega) hle (fun i hi hge => by
        have hshk : palmCorr p 0 (3 - y % 4) >>> (lanes * (chFirst (y % 4) + chActive (y % 4))) = 0 := by
          rw [← hc (3 - y % 4) (by omega)]
          exact hsh (y % 4) hk4
        exact palmPrice_zero_of_shift ctx hl (by omega) (by omega) hshk) hws0
  rw [guardFirst_snd]
  exact directQuote224_sound (c := 32) (by omega) ha hws hq

/-! ### Fine 224-bit Quantization (`dShift = 145`, `c = 47`, 32,768× tighter) -/

def quantDirUp224Fine (act x : ℕ) : ℕ :=
  resize lanes 224 (act.log2 + 1) act
    (floorPacked 145 (lowField lanes act x + signRepeat lanes act * (2 ^ 145 - 1)) (highMask lanes 145 act))

def quantDirDn224Fine (act x : ℕ) : ℕ :=
  resize lanes 224 (act.log2 + 1) act
    (floorPacked 145 (lowField lanes act x) (highMask lanes 145 act))

theorem quantDirUp224Fine_spec {act x : ℕ} (hx : ∀ i < act, get lanes x i < 2 ^ 251) :
    ∀ i < act,
      get 224 (quantDirUp224Fine act x) i ≤ 2 ^ 106 ∧
      (get lanes x i : ℝ) / 2 ^ 145 ≤ (get 224 (quantDirUp224Fine act x) i : ℝ) := by
  intro i hi
  have hrep : signRepeat lanes act * (2 ^ 145 - 1) = pack (2 ^ lanes) act (fun _ => 2 ^ 145 - 1) :=
    signRepeat_mul_pack (by decide : 0 < lanes)
  have hfl : floorPacked 145 (lowField lanes act x + signRepeat lanes act * (2 ^ 145 - 1)) (highMask lanes 145 act) =
      pack (2 ^ lanes) act (fun j => (get lanes x j + (2 ^ 145 - 1)) / 2 ^ 145) := by
    rw [lowField_pack, hrep, pack_add_pack, Swift.rounded_pack (by decide : 145 ≤ lanes)]
    intro j hj
    have := hx j hj
    have hpow : 2 ^ 251 + 2 ^ 145 < 2 ^ lanes := by
      have h1 : 2 ^ 145 < 2 ^ 251 := Nat.pow_lt_pow_right (by decide) (by decide)
      have h2 : 2 ^ 252 ≤ 2 ^ lanes := Nat.pow_le_pow_right (by decide) (by decide)
      have h3 : 2 ^ 252 = 2 ^ 251 + 2 ^ 251 := by rw [pow_succ, Nat.mul_two]
      omega
    omega
  have hle106 : ∀ j < act, (get lanes x j + (2 ^ 145 - 1)) / 2 ^ 145 ≤ 2 ^ 106 := by
    intro j hj
    have h1 := hx j hj
    have hmul : 2 ^ 106 * 2 ^ 145 = 2 ^ 251 := by rw [← pow_add]
    have h2 : get lanes x j + (2 ^ 145 - 1) < (2 ^ 106 + 1) * 2 ^ 145 := by
      rw [Nat.add_mul, one_mul, hmul]
      have : 2 ^ 145 - 1 < 2 ^ 145 := Nat.sub_lt (Nat.two_pow_pos 145) (by decide)
      omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 145)).mpr h2)
  have hget : get 224 (quantDirUp224Fine act x) i = (get lanes x i + (2 ^ 145 - 1)) / 2 ^ 145 := by
    unfold quantDirUp224Fine
    rw [hfl, get_resize (by decide : 224 ≤ lanes) Nat.lt_log2_self.le _ hi, get_pack hi]
    · intro j hj; exact (hle106 j hj).trans_lt (by decide)
    · intro j hj
      rw [get_pack hj]
      · exact (hle106 j hj).trans_lt (by decide)
      · intro k hk; exact (hle106 k hk).trans_lt (by decide)
  rw [hget]
  refine ⟨hle106 i hi, ?_⟩
  have hup := DickmanNat.le_up (get lanes x i) (2 ^ 145) (Nat.two_pow_pos 145)
  rw [DickmanNat.up, Nat.add_sub_assoc (Nat.two_pow_pos 145)] at hup
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hup

theorem quantDirDn224Fine_spec {act x : ℕ} (hx : ∀ i < act, get lanes x i < 2 ^ 251) :
    ∀ i < act,
      get 224 (quantDirDn224Fine act x) i < 2 ^ 106 ∧
      (get 224 (quantDirDn224Fine act x) i : ℝ) ≤ (get lanes x i : ℝ) / 2 ^ 145 := by
  intro i hi
  have hfl : floorPacked 145 (lowField lanes act x) (highMask lanes 145 act) =
      pack (2 ^ lanes) act (fun j => get lanes x j / 2 ^ 145) := by
    rw [lowField_pack, Swift.rounded_pack (by decide : 145 ≤ lanes)]
    intro j hj
    exact (hx j hj).trans (Nat.pow_lt_pow_right (by decide) (by decide))
  have hlt106 : ∀ j < act, get lanes x j / 2 ^ 145 < 2 ^ 106 := by
    intro j hj
    have h1 := hx j hj
    have hmul : 2 ^ 106 * 2 ^ 145 = 2 ^ 251 := by rw [← pow_add]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 145)).mpr (by rw [hmul]; exact h1)
  have hget : get 224 (quantDirDn224Fine act x) i = get lanes x i / 2 ^ 145 := by
    unfold quantDirDn224Fine
    rw [hfl, get_resize (by decide : 224 ≤ lanes) Nat.lt_log2_self.le _ hi, get_pack hi]
    · intro j hj; exact (hlt106 j hj).trans (by decide)
    · intro j hj
      rw [get_pack hj]
      · exact (hlt106 j hj).trans (by decide)
      · intro k hk; exact (hlt106 k hk).trans (by decide)
  rw [hget]
  refine ⟨hlt106 i hi, ?_⟩
  have hdiv := Nat.cast_div_le (α := ℝ) (m := get lanes x i) (n := 2 ^ 145)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdiv

set_option maxRecDepth 32768 in
theorem fastPalmRate224Fine_sound {t : FaceTable} (htbl : ∀ s u v, t s u v = fullSigns s u v)
    {angTbl : ℕ → ℕ × ℕ}
    (hangTbl : ∀ i < 53, angTbl i = quantAngle224
      (AngleSum.wide t (AngleSum.keys 0 (4 * i)) true 0 N)
      (AngleSum.wide t (AngleSum.keys 0 (4 * i)) false 0 N))
    {m : ℕ} {p : RankData} {q : ℕ}
    {corr chFirst chActive dUp dDn allM : ℕ → ℕ}
    (ctx : PalmSetup p 0 q) (hl : rankMaskFirst 0 40 ≤ rankMaskEnd 0)
    (hc : ∀ k ≤ 3, corr k = palmCorr p 0 k)
    (hsh : ∀ k < 4, corr (3 - k) >>> (lanes * (chFirst k + chActive k)) = 0)
    (hdUp : ∀ k < 4, dUp k = quantDirUp224Fine (chActive k)
      (revResize lanes lanes ((chActive k).log2 + 1) (chActive k) (corr (3 - k) >>> (lanes * chFirst k))))
    (hdDn : ∀ k < 4, dDn k = quantDirDn224Fine (chActive k)
      (revResize lanes lanes ((chActive k).log2 + 1) (chActive k) (corr (3 - k) >>> (lanes * chFirst k))))
    (hallM : ∀ k < 4, allM k = (1 <<< (224 * chActive k)) - 1) :
    (fastRate224 47 angTbl m chFirst chActive dUp dDn allM
      (fun idx => DickmanNat.up (strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 194 * (10 ^ 10 * N * RankData.rawScale)) (2 ^ 253))).Sound m 164
      (fun y r => 10 ^ 10 * price (combined (p.outerRadial (physicalSourceRadialMask 0 q 40)) 0) y r) := by
  apply Rate.one_sound
  intro a y P ha hN hok
  simp only [guardFirst, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hy212, hfirst⟩, hq⟩ := hok
  have hk4 : y % 4 < 4 := Nat.mod_lt y (by decide)
  have hle : chActive (y % 4) ≤ a.info.length := by
    simp only [directQuote224, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2.2.2.1
  have hactN : chFirst (y % 4) + chActive (y % 4) ≤ N := by omega
  have hidx53 : y / 4 < 53 := by omega
  have hks : AngleSum.keys 0 y = AngleSum.keys 0 (4 * (y / 4)) := keys_mod4 0 y hy212
  set ks := AngleSum.keys 0 (4 * (y / 4))
  set lo := rankMaskFirst 0 40
  set hi := rankMaskEnd 0
  set k := 3 - y % 4
  set z := p.outerFactor k lo hi (chFirst (y % 4)) (chActive (y % 4))
  set err := 10 ^ 10 * N * RankData.rawScale
  have he_lt : err < 2 ^ 251 := by decide +kernel
  have hfactor : ∀ j < chActive (y % 4), get lanes z j ≤ err := by
    intro j hj
    rw [show z = p.outerFactor k lo hi (chFirst (y % 4)) (chActive (y % 4)) from rfl,
      p.outerFactor_get ctx.hr ctx.ho _ hl ctx.hn hactN hj]
    change _ ≤ 10 ^ 10 * N * RankData.rawScale
    rw [mul_assoc]
    exact Nat.mul_le_mul (priceNum_le _) (erasedPacked_bound ctx.hr ctx.ho _ hl ctx.hn (by omega))
  have hz_lt : ∀ j < chActive (y % 4), get lanes z j < 2 ^ 251 :=
    fun j hj => (hfactor j hj).trans_lt he_lt
  have hcorr_eq : revResize lanes lanes ((chActive (y % 4)).log2 + 1) (chActive (y % 4))
      (corr k >>> (lanes * chFirst (y % 4))) = z := by
    rw [hc k (by omega)]
    simp only [z, RankData.outerFactor, memoMark_eq, palmCorr, lo, hi]
  have hpRaw_lt : ∀ j < N, get lanes (AngleSum.wide t ks true 0 N) j < 2 ^ 208 :=
    AngleSum.wide_digits htbl ks true (by omega) (AngleSum.keys_room 0 (4 * (y / 4)))
  have hqRaw_lt : ∀ j < N, get lanes (AngleSum.wide t ks false 0 N) j < 2 ^ 208 :=
    AngleSum.wide_digits htbl ks false (by omega) (AngleSum.keys_room 0 (4 * (y / 4)))
  have hws_full := AngleSum.weight_sound htbl ks (first := 0) (len := N) (by omega) (AngleSum.keys_room 0 (4 * (y / 4)))
  have hpFit : AngleSum.wide t ks true 0 N < (2 ^ lanes) ^ N := hws_full.positiveFit
  have hqFit : AngleSum.wide t ks false 0 N < (2 ^ lanes) ^ N := hws_full.negativeFit
  have hRaw : (RankData.rawScale : ℝ) = 2 ^ 192 := by
    exact_mod_cast (show RankData.rawScale = 2 ^ 192 by decide)
  have hv : ∀ i : Fin (chActive (y % 4)),
      ((get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192) =
      10 ^ 10 * facePrice (chFirst (y % 4) + i.val) * p.erasedDensity (palmWindow 0) k (chFirst (y % 4) + i.val) := by
    intro i
    have hj : chActive (y % 4) - 1 - i.val < chActive (y % 4) := by have := i.isLt; omega
    have hrev : chActive (y % 4) - 1 - (chActive (y % 4) - 1 - i.val) = i.val := by have := i.isLt; omega
    rw [show z = p.outerFactor k lo hi (chFirst (y % 4)) (chActive (y % 4)) from rfl,
      p.outerFactor_get ctx.hr ctx.ho _ hl ctx.hn hactN hj,
      hrev, Nat.cast_mul, priceNum_eq, mul_div_assoc, ← hRaw,
      p.erasedPacked_get ctx.hr ctx.ho k hl ctx.hn (by have := i.isLt; omega)]
    rfl
  have hws0 : WeightSound 224 47 (chActive (y % 4))
      (fun i => 10 ^ 10 * price (combined (p.outerRadial (physicalSourceRadialMask 0 q 40)) 0) y (chFirst (y % 4) + i.val))
      (fastWeight224 angTbl chFirst chActive dUp dDn allM
        (fun idx => DickmanNat.up (strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 194 * (10 ^ 10 * N * RankData.rawScale)) (2 ^ 253)) y) := by
    refine fastWeight224_sound (c := 47)
      (dVal := fun i => (get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192)
      (aVal := fun i => (ks.map (angle (chFirst (y % 4) + i.val))).sum)
      hactN (hangTbl (y / 4) hidx53) hpRaw_lt hqRaw_lt hpFit hqFit ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hallM (y % 4) hk4) ?_
    · intro i
      have hiN : chFirst (y % 4) + i.val < N := by have := i.isLt; omega
      have hab := hws_full.above ⟨chFirst (y % 4) + i.val, hiN⟩
      have hidx_eq : N - 1 - (chFirst (y % 4) + i.val) =
          N - (chFirst (y % 4) + chActive (y % 4)) + (chActive (y % 4) - 1 - i.val) := by
        have := i.isLt; omega
      simpa only [Nat.zero_add, weightAt, AngleSum.weight, hidx_eq] using hab
    · intro i; positivity
    · intro i
      rw [hv i, window_eq ctx.hq ctx.nonlow]
      have hka := AngleSum.keys_angle 0 (fun j r => p.erasedDensity (palmWindow 0) (3 - j) r) y (chFirst (y % 4) + i.val)
      rw [hks] at hka
      exact hka.symm
    · intro j hj
      rw [hdUp (y % 4) hk4, show 3 - y % 4 = k from rfl, hcorr_eq]
      exact (quantDirUp224Fine_spec hz_lt j hj).1
    · intro j hj
      rw [hdDn (y % 4) hk4, show 3 - y % 4 = k from rfl, hcorr_eq]
      exact (quantDirDn224Fine_spec hz_lt j hj).1
    · intro i
      have hj : chActive (y % 4) - 1 - i.val < chActive (y % 4) := by have := i.isLt; omega
      rw [hdUp (y % 4) hk4, show 3 - y % 4 = k from rfl, hcorr_eq]
      have hq := (quantDirUp224Fine_spec hz_lt _ hj).2
      calc (get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192
          = ((get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 145) / 2 ^ 47 := by
            rw [div_div, ← pow_add]
        _ ≤ (get 224 (quantDirUp224Fine (chActive (y % 4)) z) (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 47 :=
            div_le_div_of_nonneg_right hq (by positivity)
    · intro i
      have hj : chActive (y % 4) - 1 - i.val < chActive (y % 4) := by have := i.isLt; omega
      rw [hdDn (y % 4) hk4, show 3 - y % 4 = k from rfl, hcorr_eq]
      have hq := (quantDirDn224Fine_spec hz_lt _ hj).2
      calc (get 224 (quantDirDn224Fine (chActive (y % 4)) z) (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 47
          ≤ ((get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 145) / 2 ^ 47 :=
            div_le_div_of_nonneg_right hq (by positivity)
        _ = (get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192 := by
            rw [div_div, ← pow_add]
    · intro i
      have hiN : chFirst (y % 4) + i.val < N := by have := i.isLt; omega
      have hj : chActive (y % 4) - 1 - i.val < chActive (y % 4) := by have := i.isLt; omega
      have hupA := hws_full.upper ⟨chFirst (y % 4) + i.val, hiN⟩
      have hA_le : (ks.map (angle (chFirst (y % 4) + i.val))).sum ≤ ((strideSum ks * 2 ^ 194 : ℕ) : ℝ) / 2 ^ 108 := by
        simpa only [Nat.zero_add, AngleSum.weight] using hupA
      have hD_le : (get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192 ≤ (err : ℝ) / 2 ^ 192 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hfactor _ hj) (by positivity)
      have hW_eq : 10 ^ 10 * price (combined (p.outerRadial (physicalSourceRadialMask 0 q 40)) 0) y (chFirst (y % 4) + i.val) =
          ((get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192) * (ks.map (angle (chFirst (y % 4) + i.val))).sum := by
        rw [hv i, window_eq ctx.hq ctx.nonlow]
        have hka := AngleSum.keys_angle 0 (fun j r => p.erasedDensity (palmWindow 0) (3 - j) r) y (chFirst (y % 4) + i.val)
        rw [hks] at hka
        exact hka.symm
      rw [hW_eq]
      have hmul : ((get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192) *
          (ks.map (angle (chFirst (y % 4) + i.val))).sum ≤
          ((strideSum ks * 2 ^ 194 * err : ℕ) : ℝ) / 2 ^ 300 := by
        have hnn : (0 : ℝ) ≤ ((strideSum ks * 2 ^ 194 : ℕ) : ℝ) / 2 ^ 108 := by positivity
        calc _ ≤ ((get lanes z (chActive (y % 4) - 1 - i.val) : ℝ) / 2 ^ 192) *
              (((strideSum ks * 2 ^ 194 : ℕ) : ℝ) / 2 ^ 108) :=
              mul_le_mul_of_nonneg_left hA_le (by positivity)
          _ ≤ ((err : ℝ) / 2 ^ 192) * (((strideSum ks * 2 ^ 194 : ℕ) : ℝ) / 2 ^ 108) :=
              mul_le_mul_of_nonneg_right hD_le hnn
          _ = ((strideSum ks * 2 ^ 194 * err : ℕ) : ℝ) / 2 ^ 300 := by
              rw [div_mul_div_comm, ← pow_add, show (192 : ℕ) + 108 = 300 by decide]
              congr 1
              simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              ring
      have hup := DickmanNat.le_up (strideSum ks * 2 ^ 194 * err) (2 ^ 253) (Nat.two_pow_pos 253)
      have hup' : ((strideSum ks * 2 ^ 194 * err : ℕ) : ℝ) / 2 ^ 300 ≤
          ((DickmanNat.up (strideSum ks * 2 ^ 194 * err) (2 ^ 253) : ℕ) : ℝ) / 2 ^ 47 := by
        rw [show (300 : ℕ) = 253 + 47 by decide, pow_add, ← div_div]
        have hupR : ((strideSum ks * 2 ^ 194 * err : ℕ) : ℝ) / (2 : ℝ) ^ 253 ≤
            ((DickmanNat.up (strideSum ks * 2 ^ 194 * err) (2 ^ 253) : ℕ) : ℝ) := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using hup
        exact div_le_div_of_nonneg_right hupR (by positivity)
      exact hmul.trans hup'
  have hws : WeightSound 224 47 a.info.length
      (fun i => 10 ^ 10 * price (combined (p.outerRadial (physicalSourceRadialMask 0 q 40)) 0) y (a.info.first + i.val))
      (padRightW 224 (a.info.length - chActive (y % 4))
        (fastWeight224 angTbl chFirst chActive dUp dDn allM
          (fun idx => DickmanNat.up (strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 194 * (10 ^ 10 * N * RankData.rawScale)) (2 ^ 253)) y)) := by
    rw [hfirst]
    exact weightSound_padRightW (w := 224) (b := 47) (first := chFirst (y % 4)) (len := a.info.length)
      (m := chActive (y % 4))
      (F := fun r => 10 ^ 10 * price (combined (p.outerRadial (physicalSourceRadialMask 0 q 40)) 0) y r)
      (z := fastWeight224 angTbl chFirst chActive dUp dDn allM
        (fun idx => DickmanNat.up (strideSum (AngleSum.keys 0 (4 * idx)) * 2 ^ 194 * (10 ^ 10 * N * RankData.rawScale)) (2 ^ 253)) y)
      (by omega) hle (fun i hi hge => by
        have hshk : palmCorr p 0 (3 - y % 4) >>> (lanes * (chFirst (y % 4) + chActive (y % 4))) = 0 := by
          rw [← hc (3 - y % 4) (by omega)]
          exact hsh (y % 4) hk4
        exact palmPrice_zero_of_shift ctx hl (by omega) (by omega) hshk) hws0
  rw [guardFirst_snd]
  exact directQuote224_sound (c := 47) (by omega) ha hws hq

/-! ### Full-precision 480-bit `fastJetRate` (used for short HIGH tail `Row16`) -/

noncomputable def directQuote (a : Cell) (m act : ℕ) (z0 : SignedWeight) : Bool × ℤ :=
  let n := a.info.length
  let d := n - act
  let orig := startAt a.info
  let first := (orig + n - 1) % 16
  let len := coarsePriceLength n orig
  let zc := min len ((d + 15 - first) / 16)
  let rest := project16 lanes act (first + 16 * zc - d) (len - zc) z0.positiveReversed z0.negativeReversed
  let word := append 640 zc (signRepeat 640 zc * 2 ^ 339) rest
  let L := readPriceMass len word
  let v := readPriceDot n orig m word a.data
  (a.ok && decide ((a.info.degree = 39 ∨ a.info.degree = 40) ∧ 0 < act ∧ act ≤ n ∧
    z0.positiveMass + z0.negativeMass ≤ 2 ^ 334 ∧ coarsePriceLast n orig < m ∧ L * a.data.mass < half),
   upperPrice a.info a.data z0 L v)

theorem directQuote_sound {m act c : ℕ} {a : Cell} {P : ℝ[X]} (ha : Valid m a P)
    {W : Fin a.info.length → ℝ} {z0 : SignedWeight}
    (hz : WeightSound lanes c a.info.length W (padRightW lanes (a.info.length - act) z0))
    (ho : (directQuote a m act z0).1 = true) :
    (∑ i, W i * P.coeff i.val) ≤ ((directQuote a m act z0).2 : ℝ) / 2 ^ (precision + c) := by
  simp only [directQuote, Bool.and_eq_true, decide_eq_true_eq] at ho ⊢
  obtain ⟨hok, hd, hact0, hactle, hM, hm, hL⟩ := ho
  obtain ⟨Q, F, hf, ht⟩ := ha hok
  let n := a.info.length
  let d := n - act
  let orig := startAt a.info
  let first := (orig + n - 1) % 16
  let len := coarsePriceLength n orig
  let zc := min len ((d + 15 - first) / 16)
  let rest := project16 lanes act (first + 16 * zc - d) (len - zc) z0.positiveReversed z0.negativeReversed
  let word := append 640 zc (signRepeat 640 zc * 2 ^ 339) rest
  let z := padRightW lanes d z0
  have hword_eq : word = clippedQuote lanes n orig z d := by
    dsimp only [word, rest, clippedQuote, z, padRightW]
    rw [show n - d = act by omega, shiftRight_shiftLeft_w, shiftRight_shiftLeft_w,
      signRepeat_eq (by decide : 0 < 640)]
  have hword (i : ℕ) (hi : i < len) :
      get 640 word i = get 640 (coarsePriceWord lanes n orig z) i := by
    rw [hword_eq]
    exact clippedQuote_digit (by decide) (by omega : d < n) (WeightSound.priceDigitsBound hz hM)
      (lowField_shiftLeft_w lanes z0.positiveReversed d (by decide))
      (lowField_shiftLeft_w lanes z0.negativeReversed d (by decide)) hi
  have hmass := readPriceMass_bound (w := lanes) (n := n) (orig := orig) (m := m) z hword
  have hpaid := hf.paid hd (by decide) (by omega : 0 < n) hz hM hm ht hmass
    (fun _ hs => (readPriceDot_eq hm hs hword hmass hL).symm)
  have hup (L : ℕ) (v : ℤ) : upperPrice a.info a.data z L v = upperPrice a.info a.data z0 L v := rfl
  rw [hup] at hpaid
  exact hpaid

noncomputable def fastJetWeight (t : FaceTable) (chFirst chActive dfT dfF repAdd mask : ℕ → ℕ) (y : ℕ) : SignedWeight :=
  let k := y % 4
  let first := chFirst k
  let act := chActive k
  let ks := AngleSum.keys 0 y
  let pRaw := AngleSum.wide t ks true first act
  let qRaw := AngleSum.wide t ks false first act
  let pq := Single.short act pRaw qRaw (dfT k) (dfF k)
  let p := floorPacked 120 (pq.1 + repAdd k) (mask k)
  let q := floorPacked 120 pq.2 (mask k)
  ⟨p, q, digitSum lanes p, digitSum lanes q,
    DickmanNat.up (strideSum ks * 2 ^ 194 * 2 ^ 250) (2 ^ 120)⟩

noncomputable def fastJetRate (t : FaceTable) (m : ℕ) (chFirst chActive dfT dfF repAdd mask : ℕ → ℕ) : Rate :=
  Rate.one fun a y =>
    guardFirst (decide (a.info.first = chFirst (y % 4)))
      (directQuote a m (chActive (y % 4)) (fastJetWeight t chFirst chActive dfT dfF repAdd mask y))

private theorem rounded_batchDual (act pRaw qRaw dfT dfF err : ℕ) :
    roundedWeight lanes act 120
      (batchDualProduct act dfT dfF ⟨pRaw, qRaw, digitSum lanes pRaw, digitSum lanes qRaw, err⟩) =
    (let pq := Single.short act pRaw qRaw dfT dfF
     let p := floorPacked 120 (pq.1 + DickmanNat.rep lanes act * (2 ^ 120 - 1)) (highMask lanes 120 act)
     let q := floorPacked 120 pq.2 (highMask lanes 120 act)
     ⟨p, q, digitSum lanes p, digitSum lanes q, DickmanNat.up (err * 2 ^ 250) (2 ^ 120)⟩) := by
  unfold batchDualProduct roundedWeight
  cases Single.short act pRaw qRaw dfT dfF
  rfl

private theorem fastWeight_congr {d act pRaw qRaw e x1 x2 y1 y2 r1 r2 m1 m2 : ℕ}
    (hx : x1 = x2) (hy : y1 = y2) (hr : r1 = r2) (hm : m1 = m2) :
    (let pq := Single.short act pRaw qRaw x1 y1
     let p := floorPacked d (pq.1 + r1) m1
     let q := floorPacked d pq.2 m1
     (⟨p, q, digitSum lanes p, digitSum lanes q, e⟩ : SignedWeight)) =
    (let pq := Single.short act pRaw qRaw x2 y2
     let p := floorPacked d (pq.1 + r2) m2
     let q := floorPacked d pq.2 m2
     (⟨p, q, digitSum lanes p, digitSum lanes q, e⟩ : SignedWeight)) := by
  subst hx hy hr hm; rfl

theorem fastJetRate_sound {t : FaceTable} (htbl : ∀ s u v, t s u v = fullSigns s u v)
    {m stop : ℕ} {f : Family} {W : ℕ → ℝ} {x : ℕ}
    {corr chFirst chActive dfT dfF repAdd mask : ℕ → ℕ}
    (hf : f.Bounded) (hx : RadialTable W x) (hsupp : Support stop W)
    (hc : ∀ k ≤ f.channels, corr k = priceCorr (pairCorr x (f.raw k)))
    (hcut : ∀ k < 4, stop ≤ chFirst k + chActive k + (f.channels - k) * f.start)
    (ht : ∀ k < 4, dfT k = dirFactor (corr (f.channels - k)) (chFirst k) (chActive k) true)
    (hfl : ∀ k < 4, dfF k = dirFactor (corr (f.channels - k)) (chFirst k) (chActive k) false)
    (hrep : ∀ k < 4, repAdd k = signRepeat lanes (chActive k) * (2 ^ 120 - 1))
    (hmask : ∀ k < 4, mask k = signRepeat lanes (chActive k) * ((1 <<< lanes) - (1 <<< 120))) :
    (fastJetRate t m chFirst chActive dfT dfF repAdd mask).Sound m 164
      (fun y r => 10 ^ 10 * price (combined (erasedV (jetDensity f W)) 0) y r) := by
  apply Rate.one_sound
  intro a y P ha hN hok
  simp only [guardFirst, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hfirst, hq⟩ := hok
  have hk4 : y % 4 < 4 := Nat.mod_lt y (by decide)
  have hle : chActive (y % 4) ≤ a.info.length := by
    simp only [directQuote, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2.2.2.1
  have hactN : chFirst (y % 4) + chActive (y % 4) ≤ N := by omega
  have hws0 : WeightSound lanes 164 (chActive (y % 4))
      (fun i => 10 ^ 10 * price (combined (erasedV (jetDensity f W)) 0) y (chFirst (y % 4) + i.val))
      (AngleSum.mergedJets t f 0 corr y (chFirst (y % 4)) (chActive (y % 4))) :=
    AngleSum.mergedJets_sound htbl hf hx hc 0 y hactN
  have heq : fastJetWeight t chFirst chActive dfT dfF repAdd mask y =
      AngleSum.mergedJets t f 0 corr y (chFirst (y % 4)) (chActive (y % 4)) := by
    have h1 := ht (y % 4) hk4
    have h2 := hfl (y % 4) hk4
    have h3 : repAdd (y % 4) = DickmanNat.rep lanes (chActive (y % 4)) * (2 ^ 120 - 1) := by
      rw [hrep (y % 4) hk4, signRepeat_eq (by decide : 0 < lanes)]
    have h4 : mask (y % 4) = highMask lanes 120 (chActive (y % 4)) := by
      rw [hmask (y % 4) hk4, highMask_eq_signRepeat (by decide : 0 < lanes)]
    rw [AngleSum.mergedJets, batchDualFace, AngleSum.weight, rounded_batchDual]
    exact fastWeight_congr (d := 120) h1 h2 h3 h4
  rw [← heq] at hws0
  have hws : WeightSound lanes 164 a.info.length
      (fun i => 10 ^ 10 * price (combined (erasedV (jetDensity f W)) 0) y (a.info.first + i.val))
      (padRightW lanes (a.info.length - chActive (y % 4)) (fastJetWeight t chFirst chActive dfT dfF repAdd mask y)) := by
    rw [hfirst]
    refine weightSound_padRightW (w := lanes) (b := 164)
      (F := fun r => 10 ^ 10 * price (combined (erasedV (jetDensity f W)) 0) y r)
      (by decide) hle (fun i _ hi => ?_) hws0
    exact jetPrice_zero_of_ge hf hsupp (by have := hcut (y % 4) hk4; omega)
  rw [guardFirst_snd]
  exact directQuote_sound ha hws hq

end
end Outer186OrderTwo.RateCore
