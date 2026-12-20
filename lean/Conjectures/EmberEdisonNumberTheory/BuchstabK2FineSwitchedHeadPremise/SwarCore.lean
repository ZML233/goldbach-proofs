import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedHeadCheckBase.SwHeadCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMassDecomp.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwHeadInterface

/-!
# Generic SWAR Bit-Algebra Soundness for Switched Folded Head Checker

Parametric soundness lemmas in lane width `L` for the GMP SWAR primitives in
`SwHeadCheckCore`: `repBits`, `bitMask`, `mobiusUpFast`, `absDiffSWAR`, `dotSWAR`,
and block/Kronecker packing identities.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadBridge

open scoped BigOperators Classical

/-- Pack `N` lanes of bit-width `L` into a single natural number. -/
def packL (L N : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, f i * (2 ^ L) ^ i

lemma packL_zero (L : ℕ) (f : ℕ → ℕ) : packL L 0 f = 0 := by
  simp [packL]

lemma packL_one (L : ℕ) (f : ℕ → ℕ) : packL L 1 f = f 0 := by
  simp [packL]

lemma packL_congr {L N : ℕ} {f g : ℕ → ℕ} (h : ∀ i < N, f i = g i) :
    packL L N f = packL L N g := by
  unfold packL
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]

lemma packL_add (L N : ℕ) (f g : ℕ → ℕ) :
    packL L N f + packL L N g = packL L N (fun i => f i + g i) := by
  simp only [packL, ← Finset.sum_add_distrib, add_mul]

lemma packL_sub {L N : ℕ} {f g : ℕ → ℕ} (h : ∀ i < N, g i ≤ f i) :
    packL L N f - packL L N g = packL L N (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [packL_add]
  exact packL_congr fun i hi => (Nat.sub_add_cancel (h i hi)).symm

lemma packL_mul_left (L N c : ℕ) (f : ℕ → ℕ) :
    c * packL L N f = packL L N (fun i => c * f i) := by
  simp only [packL, Finset.mul_sum, mul_assoc]

lemma packL_mul_right (L N c : ℕ) (f : ℕ → ℕ) :
    packL L N f * c = packL L N (fun i => f i * c) := by
  simp only [packL, Finset.sum_mul, mul_right_comm]

lemma packL_split (L M : ℕ) (f : ℕ → ℕ) :
    packL L (M + M) f = packL L M f + (packL L M (fun i => f (M + i)) <<< (M * L)) := by
  simp only [packL, Finset.sum_range_add, Nat.shiftLeft_eq, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add, pow_mul]
  ring

lemma packL_lt (L N : ℕ) (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ L) :
    packL L N f < (2 ^ L) ^ N := by
  induction N with
  | zero => simp [packL]
  | succ n ih =>
    simp only [packL, Finset.sum_range_succ, pow_succ]
    have h1 : packL L n f < (2 ^ L) ^ n := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : f n + 1 ≤ 2 ^ L := hf n (Nat.lt_succ_self n)
    have h3 : (f n + 1) * (2 ^ L) ^ n ≤ 2 ^ L * (2 ^ L) ^ n := Nat.mul_le_mul_right _ h2
    have h4 : f n * (2 ^ L) ^ n + (2 ^ L) ^ n = (f n + 1) * (2 ^ L) ^ n := by ring
    have h5 : (2 ^ L) ^ n * 2 ^ L = 2 ^ L * (2 ^ L) ^ n := mul_comm _ _
    unfold packL at h1
    lia

lemma packL_block (L M K : ℕ) (hM : 0 < M) (F : ℕ → ℕ → ℕ) :
    packL (L * M) K (fun j => packL L M (fun i => F j i)) =
      packL L (M * K) (fun idx => F (idx / M) (idx % M)) := by
  induction K with
  | zero => simp [packL]
  | succ k ih =>
    simp only [packL, Finset.sum_range_succ] at ih ⊢
    rw [ih, show M * (k + 1) = M * k + M by ring, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < M := Finset.mem_range.mp hi
    have hdiv : (M * k + i) / M = k := by
      rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hi_lt, Nat.add_zero]
    have hmod : (M * k + i) % M = i := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi_lt]
    rw [hdiv, hmod, mul_assoc]
    congr 1
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
    congr 1
    ring

lemma packL_kronecker (L M K : ℕ) (hM : 0 < M) (f g : ℕ → ℕ) :
    packL L M f * packL (L * M) K g =
      packL L (M * K) (fun idx => f (idx % M) * g (idx / M)) := by
  rw [← packL_block L M K hM (fun j i => f i * g j)]
  simp only [packL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc]
  congr 1
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma testBit_add_mul_two_pow {a b s : ℕ} (ha : a < 2 ^ s) (k : ℕ) :
    (a + b * 2 ^ s).testBit k = if k < s then a.testBit k else b.testBit (k - s) := by
  by_cases hks : k < s
  · simp only [hks, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hsub : s = k + ((s - k - 1) + 1) := by lia
    have hpow : 2 ^ s = 2 ^ k * (2 * 2 ^ (s - k - 1)) := by
      conv_lhs => rw [hsub, pow_add, pow_succ']
    have hdiv : (a + b * 2 ^ s) / 2 ^ k = a / 2 ^ k + b * (2 * 2 ^ (s - k - 1)) := by
      rw [hpow, ← mul_assoc, mul_comm b (2 ^ k), mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
    rw [hdiv]
    have hmod : (a / 2 ^ k + b * (2 * 2 ^ (s - k - 1))) % 2 = (a / 2 ^ k) % 2 := by
      rw [show b * (2 * 2 ^ (s - k - 1)) = 2 * (b * 2 ^ (s - k - 1)) by ring,
        Nat.add_mul_mod_self_left]
    rw [hmod]
  · simp only [hks, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hks' : k = s + (k - s) := by lia
    have hdiv : (a + b * 2 ^ s) / 2 ^ k = b / 2 ^ (k - s) := by
      conv_lhs => rw [hks', pow_add, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos s), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdiv]

lemma or_shiftLeft_eq_add {a b s : ℕ} (ha : a < 2 ^ s) :
    a ||| (b <<< s) = a + b * 2 ^ s := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_add_mul_two_pow ha]
  by_cases hks : k < s
  · have hge : ¬ s ≤ k := by lia
    simp [hks, hge]
  · have hge : s ≤ k := by lia
    have ha0 : a.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge))
    simp [hks, hge, ha0]

lemma testBit_packL (L : ℕ) (hL : 0 < L) (N : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ L) (k : ℕ) :
    (packL L N f).testBit k = if k / L < N then (f (k / L)).testBit (k % L) else false := by
  induction N with
  | zero => simp [packL]
  | succ n ih =>
    have hstep : packL L (n + 1) f = packL L n f + f n * 2 ^ (n * L) := by
      simp only [packL, Finset.sum_range_succ, pow_mul, mul_comm n L]
    have hlt : packL L n f < 2 ^ (n * L) := by
      rw [mul_comm n L, pow_mul]
      exact packL_lt L n f (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    rw [hstep, testBit_add_mul_two_pow hlt]
    by_cases hk : k < n * L
    · have hdiv_lt : k / L < n := (Nat.div_lt_iff_lt_mul hL).mpr hk
      have hdiv_lt' : k / L < n + 1 := Nat.lt_succ_of_lt hdiv_lt
      simp only [hk, hdiv_lt', ↓reduceIte]
      rw [ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))]
      simp only [hdiv_lt, ↓reduceIte]
    · simp only [hk, ↓reduceIte]
      have hge : n ≤ k / L := (Nat.le_div_iff_mul_le hL).mpr (Nat.le_of_not_lt hk)
      by_cases hk2 : k < (n + 1) * L
      · have hdiv_lt' : k / L < n + 1 := (Nat.div_lt_iff_lt_mul hL).mpr hk2
        have hdiv_eq : k / L = n := by lia
        have hmod_eq : k - n * L = k % L := by
          have hdm := Nat.div_add_mod k L
          rw [hdiv_eq, mul_comm L n] at hdm
          lia
        simp only [hdiv_lt', ↓reduceIte]
        rw [hdiv_eq, hmod_eq]
      · have hge2 : n + 1 ≤ k / L := (Nat.le_div_iff_mul_le hL).mpr (Nat.le_of_not_lt hk2)
        have hnot : ¬ k / L < n + 1 := by lia
        simp only [hnot, ↓reduceIte]
        have hksub : L ≤ k - n * L := by
          have : (n + 1) * L = n * L + L := by ring
          lia
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (hf n (Nat.lt_succ_self n)) (Nat.pow_le_pow_right (by decide) hksub))

lemma packL_and (L : ℕ) (hL : 0 < L) (N : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ L) (hg : ∀ i < N, g i < 2 ^ L) :
    packL L N f &&& packL L N g = packL L N (fun i => f i &&& g i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, testBit_packL L hL N f hf, testBit_packL L hL N g hg,
    testBit_packL L hL N _ (fun i hi => lt_of_le_of_lt Nat.and_le_left (hf i hi))]
  by_cases h : k / L < N <;> simp [h, Nat.testBit_and]

lemma packL_or (L : ℕ) (hL : 0 < L) (N : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ L) (hg : ∀ i < N, g i < 2 ^ L) :
    packL L N f ||| packL L N g = packL L N (fun i => f i ||| g i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, testBit_packL L hL N f hf, testBit_packL L hL N g hg,
    testBit_packL L hL N _ (fun i hi => Nat.or_lt_two_pow (hf i hi) (hg i hi))]
  by_cases h : k / L < N <;> simp [h, Nat.testBit_or]

lemma packL_xor (L : ℕ) (hL : 0 < L) (N : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ L) (hg : ∀ i < N, g i < 2 ^ L) :
    packL L N f ^^^ packL L N g = packL L N (fun i => f i ^^^ g i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, testBit_packL L hL N f hf, testBit_packL L hL N g hg,
    testBit_packL L hL N _ (fun i hi => Nat.xor_lt_two_pow (hf i hi) (hg i hi))]
  by_cases h : k / L < N <;> simp [h, Nat.testBit_xor]

lemma packL_shiftRight_lane (L : ℕ) (hL : 0 < L) (N s : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ L) :
    packL L N f >>> (s * L) = packL L N (fun i => if i + s < N then f (i + s) else 0) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, testBit_packL L hL N f hf,
    testBit_packL L hL N _ (fun i _ => by
      split_ifs with h
      · exact hf (i + s) h
      · exact Nat.two_pow_pos L)]
  have hdiv : (k + s * L) / L = k / L + s := by
    rw [Nat.add_mul_div_right _ _ hL]
  have hmod : (k + s * L) % L = k % L := by
    rw [Nat.add_mul_mod_self_right]
  rw [Nat.add_comm (s * L) k, hdiv, hmod]
  by_cases h1 : k / L + s < N
  · have h2 : k / L < N := by lia
    simp [h1, h2]
  · by_cases h2 : k / L < N <;> simp [h1, h2]

lemma packL_shiftRight_within (L N s : ℕ) (f : ℕ → ℕ)
    (hdvd : ∀ i < N, 2 ^ s ∣ f i) :
    packL L N f >>> s = packL L N (fun i => f i >>> s) := by
  rw [Nat.shiftRight_eq_div_pow]
  have heq : packL L N f = packL L N (fun i => f i >>> s) * 2 ^ s := by
    rw [packL_mul_right]
    refine packL_congr fun i hi => ?_
    rw [Nat.shiftRight_eq_div_pow, Nat.div_mul_cancel (hdvd i hi)]
  rw [heq, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]

lemma and_two_pow_sub_one_of_lt {x w : ℕ} (hx : x < 2 ^ w) :
    x &&& (2 ^ w - 1) = x := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < w
  · simp [hk]
  · have hge : w ≤ k := by lia
    have h0 : x.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge))
    simp [hk, h0]

lemma packL_and_laneMask (L : ℕ) (hL : 0 < L) (N : ℕ) (hN : 0 < N) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ L) :
    packL L N f &&& ((1 <<< L) - 1) = f 0 := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, testBit_packL L hL N f hf, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < L
  · have hdiv : k / L = 0 := Nat.div_eq_of_lt hk
    have hmod : k % L = k := Nat.mod_eq_of_lt hk
    simp [hk, hdiv, hmod, hN]
  · have hge : L ≤ k := by lia
    have h0 : (f 0).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf 0 hN) (Nat.pow_le_pow_right (by decide) hge))
    simp [hk, h0]

lemma repBits_eq_packL (pat w : ℕ) (hpat : pat < 2 ^ w) :
    ∀ d : ℕ, repBits pat w d = packL w (2 ^ d) (fun _ => pat)
  | 0 => by simp [repBits, packL]
  | d + 1 => by
    simp only [repBits]
    rw [repBits_eq_packL pat w hpat d]
    have hlt : packL w (2 ^ d) (fun _ => pat) < 2 ^ (w <<< d) := by
      rw [Nat.shiftLeft_eq, pow_mul]
      exact packL_lt w (2 ^ d) (fun _ => pat) (fun _ _ => hpat)
    rw [or_shiftLeft_eq_add hlt]
    rw [pow_succ', two_mul, packL_split w (2 ^ d) (fun _ => pat)]
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_comm (2 ^ d) w]

lemma bitMask_eq_packL (L : ℕ) (hL : 0 < L) (d b : ℕ) (hb : b < d) :
    bitMask L d b = packL L (2 ^ d) (fun m => if m.testBit b then 2 ^ L - 1 else 0) := by
  unfold bitMask
  set halfW : ℕ := L <<< b
  have hhalfW_eq : halfW = L * 2 ^ b := Nat.shiftLeft_eq L b
  have hhalfW_pos : 0 < halfW := by rw [hhalfW_eq]; exact Nat.mul_pos hL (Nat.two_pow_pos b)
  set pairW : ℕ := halfW <<< 1
  have hpairW_eq : pairW = 2 * halfW := by
    change halfW <<< 1 = 2 * halfW
    rw [Nat.shiftLeft_eq, pow_one, mul_comm]
  have hpairW_pos : 0 < pairW := by lia
  have hblk_eq : (1 <<< halfW) - 1 = 2 ^ halfW - 1 := by rw [Nat.shiftLeft_eq, one_mul]
  have hper_eq : ((1 <<< halfW) - 1) <<< halfW = (2 ^ halfW - 1) * 2 ^ halfW := by
    rw [hblk_eq, Nat.shiftLeft_eq]
  have hper_lt : ((1 <<< halfW) - 1) <<< halfW < 2 ^ pairW := by
    rw [hper_eq, hpairW_eq, two_mul, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos halfW) Nat.zero_lt_one)
      (Nat.two_pow_pos halfW)
  rw [repBits_eq_packL _ pairW hper_lt (d - b - 1)]
  have htot : 2 ^ (d - b - 1) * pairW = 2 ^ d * L := by
    rw [hpairW_eq, hhalfW_eq]
    have hpow : 2 ^ (d - b - 1) * 2 * 2 ^ b = 2 ^ d := by
      rw [← pow_succ, ← pow_add]
      congr 1; lia
    calc 2 ^ (d - b - 1) * (2 * (L * 2 ^ b))
        = (2 ^ (d - b - 1) * 2 * 2 ^ b) * L := by ring
      _ = 2 ^ d * L := by rw [hpow]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_packL pairW hpairW_pos (2 ^ (d - b - 1)) _ (fun _ _ => hper_lt),
    testBit_packL L hL (2 ^ d) _ (fun _ _ => by
      split_ifs
      · exact Nat.sub_lt (Nat.two_pow_pos L) Nat.zero_lt_one
      · exact Nat.two_pow_pos L)]
  have hlt_iff : k / pairW < 2 ^ (d - b - 1) ↔ k / L < 2 ^ d := by
    rw [Nat.div_lt_iff_lt_mul hpairW_pos, Nat.div_lt_iff_lt_mul hL, htot]
  by_cases hlt : k / L < 2 ^ d
  · have hlt' : k / pairW < 2 ^ (d - b - 1) := hlt_iff.mpr hlt
    simp only [hlt, hlt', ↓reduceIte]
    have htb_per :
        (((1 <<< halfW) - 1) <<< halfW).testBit (k % pairW) =
          decide (halfW ≤ k % pairW) := by
      rw [hper_eq]
      have h0 := testBit_add_mul_two_pow (a := 0) (b := 2 ^ halfW - 1) (s := halfW)
        (Nat.two_pow_pos halfW) (k % pairW)
      rw [Nat.zero_add] at h0
      rw [h0]
      by_cases hcm : k % pairW < halfW
      · simp [hcm, show ¬ halfW ≤ k % pairW by lia]
      · have hle : halfW ≤ k % pairW := by lia
        have hlt_rem : k % pairW - halfW < halfW := by
          have := Nat.mod_lt k hpairW_pos
          lia
        simp [hcm, hle, Nat.testBit_two_pow_sub_one, hlt_rem]
    rw [htb_per]
    have hbit_eq : decide (halfW ≤ k % pairW) = (k / L).testBit b := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv_hw : k / halfW = (k / L) / 2 ^ b := by
        rw [hhalfW_eq, ← Nat.div_div_eq_div_mul]
      have hq : (k % pairW) / halfW = (k / halfW) % 2 := by
        rw [hpairW_eq]
        have hdm := Nat.div_add_mod k (2 * halfW)
        have hmod_lt : k % (2 * halfW) < 2 * halfW := Nat.mod_lt k (by lia)
        have hdiv1 : k / halfW = 2 * (k / (2 * halfW)) + (k % (2 * halfW)) / halfW := by
          conv_lhs => rw [← hdm]
          rw [show 2 * halfW * (k / (2 * halfW)) = halfW * (2 * (k / (2 * halfW))) by ring,
            Nat.mul_add_div hhalfW_pos]
        rw [hdiv1, Nat.mul_add_mod_self_left]
        exact (Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hhalfW_pos).mpr hmod_lt)).symm
      rw [← hdiv_hw]
      have hiff : halfW ≤ k % pairW ↔ (k / halfW) % 2 = 1 := by
        rw [← hq]
        have hmod_lt : k % pairW < 2 * halfW := by rw [← hpairW_eq]; exact Nat.mod_lt k hpairW_pos
        constructor
        · intro hle
          have h1 : 1 ≤ (k % pairW) / halfW := (Nat.le_div_iff_mul_le hhalfW_pos).mpr (by lia)
          have h2 : (k % pairW) / halfW < 2 := (Nat.div_lt_iff_lt_mul hhalfW_pos).mpr hmod_lt
          lia
        · intro heq
          have h1 : 1 ≤ (k % pairW) / halfW := by lia
          have := (Nat.le_div_iff_mul_le hhalfW_pos).mp h1
          lia
      simp [hiff]
    rw [hbit_eq]
    cases (k / L).testBit b with
    | false => simp
    | true =>
      simp only [↓reduceIte, Nat.testBit_two_pow_sub_one]
      exact (decide_eq_true (Nat.mod_lt k hL)).symm
  · have hlt' : ¬ k / pairW < 2 ^ (d - b - 1) := fun h => hlt (hlt_iff.mp h)
    simp [hlt, hlt']

lemma testBit_two_pow_add (a n k : ℕ) (hn : n.testBit a = false) :
    (2 ^ a + n).testBit k = (decide (a = k) || n.testBit k) := by
  induction a generalizing n k with
  | zero =>
    have hev : n % 2 = 0 := by
      rw [Nat.testBit_zero] at hn
      simp only [decide_eq_false_iff_not] at hn
      lia
    cases k with
    | zero =>
      simp only [pow_zero, Nat.testBit_zero, decide_true, Bool.true_or]
      have : (1 + n) % 2 = 1 := by lia
      simp [this]
    | succ k' =>
      simp only [pow_zero, Nat.testBit_succ, decide_eq_false (Nat.zero_ne_add_one k'), Bool.false_or]
      have hdiv : (1 + n) / 2 = n / 2 := by lia
      rw [hdiv]
  | succ a' ih =>
    rw [Nat.testBit_succ] at hn
    cases k with
    | zero =>
      simp only [pow_succ', Nat.testBit_zero, decide_eq_false (Nat.succ_ne_zero a'), Bool.false_or]
      have : (2 * 2 ^ a' + n) % 2 = n % 2 := Nat.mul_add_mod_self_left 2 (2 ^ a') n
      rw [this]
    | succ k' =>
      simp only [pow_succ', Nat.testBit_succ, Nat.succ.injEq]
      have hdiv : (2 * 2 ^ a' + n) / 2 = 2 ^ a' + n / 2 := Nat.mul_add_div (by decide) (2 ^ a') n
      rw [hdiv]
      exact ih (n / 2) k' hn

/-- Superset sum over bit coordinates in `S` (fixing coordinates outside `S`). -/
noncomputable def mobiusOver (d : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ m' ∈ Finset.range (2 ^ d),
    if (∀ b ∈ S, m.testBit b = true → m'.testBit b = true) ∧
       (∀ b, b ∉ S → m'.testBit b = m.testBit b)
    then f m' else 0

lemma mobiusOver_empty (d : ℕ) (f : ℕ → ℕ) {m : ℕ} (hm : m < 2 ^ d) :
    mobiusOver d ∅ f m = f m := by
  unfold mobiusOver
  rw [Finset.sum_eq_single m]
  · simp
  · intro m' _ hne
    split_ifs with h
    · exact absurd (Nat.eq_of_testBit_eq fun b => h.2 b (by simp)) hne
    · rfl
  · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot

lemma mobiusOver_mono {d : ℕ} {S T : Finset ℕ} (hST : S ⊆ T) (f : ℕ → ℕ) (m : ℕ) :
    mobiusOver d S f m ≤ mobiusOver d T f m := by
  unfold mobiusOver
  refine Finset.sum_le_sum fun m' _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    refine ⟨fun b hb hmb => ?_, fun b hb => h1.2 b (fun hbS => hb (hST hbS))⟩
    by_cases hbS : b ∈ S
    · exact h1.1 b hbS hmb
    · rw [h1.2 b hbS, hmb]
  · exact Nat.zero_le _
  · exact le_rfl

/-- Full upward Möbius transform over all `d` bit coordinates. -/
noncomputable def mobiusFull (d : ℕ) (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ m' ∈ Finset.range (2 ^ d),
    if (∀ b < d, m.testBit b = true → m'.testBit b = true) then f m' else 0

lemma mobiusOver_range (d : ℕ) (f : ℕ → ℕ) {m : ℕ} (hm : m < 2 ^ d) :
    mobiusOver d (Finset.range d) f m = mobiusFull d f m := by
  unfold mobiusOver mobiusFull
  refine Finset.sum_congr rfl fun m' hm' => ?_
  have hm'_lt : m' < 2 ^ d := Finset.mem_range.mp hm'
  have hhi : ∀ b, b ∉ Finset.range d → m'.testBit b = m.testBit b := fun b hb => by
    have hbd : d ≤ b := by
      simp only [Finset.mem_range] at hb; lia
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm'_lt (Nat.pow_le_pow_right (by decide) hbd)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hbd))]
  have hiff :
      ((∀ b ∈ Finset.range d, m.testBit b = true → m'.testBit b = true) ∧
        (∀ b, b ∉ Finset.range d → m'.testBit b = m.testBit b)) ↔
      (∀ b < d, m.testBit b = true → m'.testBit b = true) := by
    constructor
    · intro h b hb; exact h.1 b (Finset.mem_range.mpr hb)
    · intro h; exact ⟨fun b hb => h b (Finset.mem_range.mp hb), hhi⟩
  simp only [hiff]

lemma mobiusUp_step (L : ℕ) (hL : 0 < L) (d b : ℕ) (hb : b < d) (S : Finset ℕ) (hbS : b ∉ S)
    (f : ℕ → ℕ) (hbound : ∀ m < 2 ^ d, mobiusOver d S f m < 2 ^ L) :
    let cur := packL L (2 ^ d) (mobiusOver d S f)
    cur + ((cur &&& bitMask L d b) >>> (L <<< b)) =
      packL L (2 ^ d) (mobiusOver d (insert b S) f) := by
  dsimp only
  set g := mobiusOver d S f
  rw [bitMask_eq_packL L hL d b hb,
    packL_and L hL (2 ^ d) g _ hbound (fun _ _ => by
      split_ifs
      · exact Nat.sub_lt (Nat.two_pow_pos L) Nat.zero_lt_one
      · exact Nat.two_pow_pos L)]
  have hland :
      packL L (2 ^ d) (fun m => g m &&& if m.testBit b = true then 2 ^ L - 1 else 0) =
        packL L (2 ^ d) (fun m => if m.testBit b = true then g m else 0) := by
    refine packL_congr fun m hm => ?_
    cases m.testBit b with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      exact and_two_pow_sub_one_of_lt (hbound m hm)
  rw [hland, show L <<< b = 2 ^ b * L by rw [Nat.shiftLeft_eq, mul_comm],
    packL_shiftRight_lane L hL (2 ^ d) (2 ^ b) _ (fun m hm => by
      split_ifs
      · exact hbound m hm
      · exact Nat.two_pow_pos L),
    packL_add]
  refine packL_congr fun m hm => ?_
  by_cases hmb : m.testBit b = false
  · have hm2_lt : m + 2 ^ b < 2 ^ d := by
      have hq_even : (m / 2 ^ b) % 2 = 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq] at hmb
        simp only [decide_eq_false_iff_not] at hmb
        lia
      have h2b_pos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hd_split : 2 ^ d = 2 ^ b * (2 * 2 ^ (d - b - 1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1; lia
      have hq_lt : m / 2 ^ b < 2 * 2 ^ (d - b - 1) := by
        rw [hd_split] at hm
        exact (Nat.div_lt_iff_lt_mul h2b_pos).mpr (by rw [mul_comm]; exact hm)
      have hdm := Nat.div_add_mod m (2 ^ b)
      have hmod_lt := Nat.mod_lt m h2b_pos
      have hmul : 2 ^ b * (m / 2 ^ b + 1 + 1) ≤ 2 ^ b * (2 * 2 ^ (d - b - 1)) :=
        Nat.mul_le_mul_left _ (by lia)
      have heq1 : 2 ^ b * (m / 2 ^ b + 1 + 1) = 2 ^ b * (m / 2 ^ b) + 2 ^ b + 2 ^ b := by ring
      rw [hd_split]; lia
    have hbit_add : ∀ k, (m + 2 ^ b).testBit k = (decide (k = b) || m.testBit k) := fun k => by
      rw [Nat.add_comm]
      simpa [eq_comm] using testBit_two_pow_add b m k hmb
    have hm2_b : (m + 2 ^ b).testBit b = true := by simp [hbit_add]
    simp only [hm2_lt, hm2_b, ↓reduceIte, g, mobiusOver, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m' _ => ?_
    have h0_iff :
        ((∀ k ∈ S, m.testBit k = true → m'.testBit k = true) ∧
          ∀ k, k ∉ S → m'.testBit k = m.testBit k) ↔
        ((∀ k ∈ S, m.testBit k = true → m'.testBit k = true) ∧
          m'.testBit b = false ∧ ∀ k, k ∉ insert b S → m'.testBit k = m.testBit k) := by
      constructor
      · rintro ⟨hl, hr⟩
        exact ⟨hl, hmb ▸ hr b hbS, fun k hk => hr k (fun h => hk (Finset.mem_insert_of_mem h))⟩
      · rintro ⟨hl, hmb', hr⟩
        refine ⟨hl, fun k hk => ?_⟩
        by_cases hkb : k = b
        · subst hkb; rw [hmb', hmb]
        · exact hr k (by simp [hkb, hk])
    have h1_iff :
        ((∀ k ∈ S, (m + 2 ^ b).testBit k = true → m'.testBit k = true) ∧
          ∀ k, k ∉ S → m'.testBit k = (m + 2 ^ b).testBit k) ↔
        ((∀ k ∈ S, m.testBit k = true → m'.testBit k = true) ∧
          m'.testBit b = true ∧ ∀ k, k ∉ insert b S → m'.testBit k = m.testBit k) := by
      constructor
      · rintro ⟨hl, hr⟩
        refine ⟨fun k hk hmk => hl k hk (by rw [hbit_add, hmk, Bool.or_true]),
          by simpa [hbit_add] using hr b hbS, fun k hk => ?_⟩
        have hkb : k ≠ b := fun h => hk (h ▸ Finset.mem_insert_self b S)
        have hkS : k ∉ S := fun h => hk (Finset.mem_insert_of_mem h)
        have h := hr k hkS
        rw [hbit_add] at h
        simpa [hkb] using h
      · rintro ⟨hl, hmb', hr⟩
        refine ⟨fun k hk hmk => hl k hk (by
          have hkb : k ≠ b := fun h => hbS (h ▸ hk)
          rw [hbit_add] at hmk
          simpa [hkb] using hmk), fun k hk => ?_⟩
        by_cases hkb : k = b
        · subst hkb; simp [hbit_add, hmb']
        · rw [hbit_add, hr k (by simp [hkb, hk])]; simp [hkb]
    have ht_iff :
        ((∀ k ∈ insert b S, m.testBit k = true → m'.testBit k = true) ∧
          ∀ k, k ∉ insert b S → m'.testBit k = m.testBit k) ↔
        ((∀ k ∈ S, m.testBit k = true → m'.testBit k = true) ∧
          ∀ k, k ∉ insert b S → m'.testBit k = m.testBit k) := by
      constructor
      · rintro ⟨hl, hr⟩; exact ⟨fun k hk => hl k (Finset.mem_insert_of_mem hk), hr⟩
      · rintro ⟨hl, hr⟩
        refine ⟨fun k hk hmk => ?_, hr⟩
        rcases Finset.mem_insert.mp hk with rfl | hkS
        · rw [hmb] at hmk; exact absurd hmk Bool.false_ne_true
        · exact hl k hkS hmk
    simp only [h0_iff, h1_iff, ht_iff]
    cases m'.testBit b <;>
      by_cases hP : ∀ k ∈ S, m.testBit k = true → m'.testBit k = true <;>
      by_cases hQ : ∀ k, k ∉ insert b S → m'.testBit k = m.testBit k <;>
      simp [hP]
  · have hmbt : m.testBit b = true := by cases hm_eq : m.testBit b <;> simp_all
    have hm2_b_false : (m + 2 ^ b).testBit b = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hmbt ⊢
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hmbt ⊢
      rw [Nat.add_div_right _ (Nat.two_pow_pos b)]
      lia
    simp only [hm2_b_false, Bool.false_eq_true, ↓reduceIte, ite_self, Nat.add_zero, g, mobiusOver]
    refine Finset.sum_congr rfl fun m' _ => ?_
    have hiff :
        ((∀ k ∈ S, m.testBit k = true → m'.testBit k = true) ∧
          ∀ k, k ∉ S → m'.testBit k = m.testBit k) ↔
        ((∀ k ∈ insert b S, m.testBit k = true → m'.testBit k = true) ∧
          ∀ k, k ∉ insert b S → m'.testBit k = m.testBit k) := by
      constructor
      · rintro ⟨hl, hr⟩
        refine ⟨fun k hk hmk => ?_, fun k hk => hr k (fun h => hk (Finset.mem_insert_of_mem h))⟩
        rcases Finset.mem_insert.mp hk with hkb | hkS
        · rw [hkb, hr b hbS, hmbt]
        · exact hl k hkS hmk
      · rintro ⟨hl, hr⟩
        refine ⟨fun k hk => hl k (Finset.mem_insert_of_mem hk), fun k hk => ?_⟩
        by_cases hkb : k = b
        · rw [hkb, hl b (Finset.mem_insert_self b S) hmbt, hmbt]
        · exact hr k (by simp [hkb, hk])
    simp [hiff]

lemma mobiusUpFast_list (L : ℕ) (hL : 0 < L) (d : ℕ) (f : ℕ → ℕ) :
    ∀ (bs : List ℕ) (S : Finset ℕ),
      bs.Nodup →
      (∀ b ∈ bs, b < d) →
      (∀ b ∈ bs, b ∉ S) →
      (∀ m < 2 ^ d, mobiusOver d (S ∪ bs.toFinset) f m < 2 ^ L) →
      mobiusUpFast (bs.map fun b => (bitMask L d b, L <<< b)) (packL L (2 ^ d) (mobiusOver d S f)) =
        packL L (2 ^ d) (mobiusOver d (S ∪ bs.toFinset) f)
  | [], S, _, _, _, _ => by simp [mobiusUpFast]
  | b :: rest, S, hnd, hbd, hdisj, hbound => by
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, mobiusUpFast]
    have hb_lt : b < d := hbd b List.mem_cons_self
    have hbS : b ∉ S := hdisj b List.mem_cons_self
    have hsub : S ⊆ S ∪ (b :: rest).toFinset := Finset.subset_union_left
    have hboundS : ∀ m < 2 ^ d, mobiusOver d S f m < 2 ^ L := fun m hm =>
      lt_of_le_of_lt (mobiusOver_mono hsub f m) (hbound m hm)
    rw [mobiusUp_step L hL d b hb_lt S hbS f hboundS]
    have hunion : insert b S ∪ rest.toFinset = S ∪ (b :: rest).toFinset := by
      ext x; simp
    have hih := mobiusUpFast_list L hL d f rest (insert b S) hnd.2
      (fun x hx => hbd x (List.mem_cons_of_mem b hx))
      (fun x hx hmem => by
        rcases Finset.mem_insert.mp hmem with rfl | hxS
        · exact hnd.1 hx
        · exact hdisj x (List.mem_cons_of_mem b hx) hxS)
      (by rw [hunion]; exact hbound)
    rw [hih, hunion]

private lemma precompMasks_go_eq (L d : ℕ) :
    ∀ k : ℕ, precompMasks.go L d k = ((List.range k).reverse).map (fun b => (bitMask L d b, L <<< b))
  | 0 => by simp [precompMasks.go]
  | k + 1 => by
    simp only [precompMasks.go, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons]
    rw [precompMasks_go_eq L d k]

lemma mobiusUpFast_precompMasks (L : ℕ) (hL : 0 < L) (d : ℕ) (f : ℕ → ℕ)
    (hbound : ∀ m < 2 ^ d, mobiusFull d f m < 2 ^ L) :
    mobiusUpFast (precompMasks L d) (packL L (2 ^ d) f) =
      packL L (2 ^ d) (mobiusFull d f) := by
  unfold precompMasks
  rw [precompMasks_go_eq L d d]
  have htoFin : (List.range d).reverse.toFinset = Finset.range d := by
    ext x; simp
  have hnd : (List.range d).reverse.Nodup := List.nodup_reverse.mpr List.nodup_range
  have hbd : ∀ b ∈ (List.range d).reverse, b < d := by
    intro b hb; simpa using hb
  have hstart : packL L (2 ^ d) f = packL L (2 ^ d) (mobiusOver d ∅ f) :=
    packL_congr fun m hm => (mobiusOver_empty d f hm).symm
  rw [hstart]
  have hres := mobiusUpFast_list L hL d f (List.range d).reverse ∅ hnd hbd (by simp)
    (by
      intro m hm
      rw [Finset.empty_union, htoFin, mobiusOver_range d f hm]
      exact hbound m hm)
  rw [hres, Finset.empty_union, htoFin]
  exact packL_congr fun m hm => mobiusOver_range d f hm

private lemma precompMasksHi7_eq (L : ℕ) :
    precompMasksHi7 L = ([13, 12, 11, 10, 9, 8, 7] : List ℕ).map (fun b => (bitMask L 14 b, L <<< b)) := by
  rfl

private lemma mobiusUpFast_hi_general (L : ℕ) (hL : 0 < L) (d : ℕ) (S : Finset ℕ) (bs : List ℕ)
    (hnd : bs.Nodup) (hbd : ∀ b ∈ bs, b < d) (hdisj : ∀ b ∈ bs, b ∉ S)
    (hunion : S ∪ bs.toFinset = Finset.range d)
    (f : ℕ → ℕ) (hbound : ∀ m < 2 ^ d, mobiusFull d f m < 2 ^ L) :
    mobiusUpFast (bs.map fun b => (bitMask L d b, L <<< b)) (packL L (2 ^ d) (mobiusOver d S f)) =
      packL L (2 ^ d) (mobiusFull d f) := by
  have hres := mobiusUpFast_list L hL d f bs S hnd hbd hdisj (by
    intro m hm
    rw [hunion, mobiusOver_range d f hm]
    exact hbound m hm)
  rw [hres, hunion]
  exact packL_congr fun m hm => mobiusOver_range d f hm

lemma mobiusUpFast_precompMasksHi7 (L : ℕ) (hL : 0 < L) (f : ℕ → ℕ)
    (hbound : ∀ m < 2 ^ 14, mobiusFull 14 f m < 2 ^ L) :
    mobiusUpFast (precompMasksHi7 L) (packL L (2 ^ 14) (mobiusOver 14 (Finset.range 7) f)) =
      packL L (2 ^ 14) (mobiusFull 14 f) := by
  rw [precompMasksHi7_eq]
  refine mobiusUpFast_hi_general L hL 14 (Finset.range 7) [13, 12, 11, 10, 9, 8, 7] ?_ ?_ ?_ ?_ f hbound
  · simp
  · intro b hb; simp at hb; lia
  · intro b hb; simp at hb ⊢; lia
  · ext x; simp; lia

private lemma or_two_pow_of_lt {x s : ℕ} (hx : x < 2 ^ s) :
    x ||| 2 ^ s = 2 ^ s + x := by
  have h := or_shiftLeft_eq_add (a := x) (b := 1) (s := s) hx
  rw [Nat.shiftLeft_eq, one_mul, Nat.add_comm] at h
  exact h

private lemma xor_two_pow_add_of_lt {x s : ℕ} (hx : x < 2 ^ s) :
    (2 ^ s + x) ^^^ 2 ^ s = x := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, testBit_two_pow_add s x k (Nat.testBit_lt_two_pow hx), Nat.testBit_two_pow]
  by_cases hk : s = k
  · subst hk
    simp [Nat.testBit_lt_two_pow hx]
  · simp [hk]

private lemma and_two_pow_guard {G p q s : ℕ} (hG : G = 2 ^ s) (hp : p < G) (hq : q < G) :
    (G + p - q) &&& G = if q ≤ p then G else 0 := by
  subst hG
  by_cases hqp : q ≤ p
  · have hsub_lt : p - q < 2 ^ s := by lia
    have hsplit : 2 ^ s + p - q = 2 ^ s + (p - q) := by lia
    rw [hsplit]
    simp only [hqp, ↓reduceIte]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, testBit_two_pow_add s (p - q) k (Nat.testBit_lt_two_pow hsub_lt),
      Nat.testBit_two_pow]
    by_cases hk : s = k <;> simp [hk]
  · have hlt : 2 ^ s + p - q < 2 ^ s := by lia
    simp only [hqp, ↓reduceIte]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hk : s = k
    · subst hk; simp [Nat.testBit_lt_two_pow hlt]
    · simp [hk]

lemma absDiffSWAR_sound (L : ℕ) (hL : 2 ≤ L) (N : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i < N, p i < 2 ^ (L - 1)) (hq : ∀ i < N, q i < 2 ^ (L - 1)) :
    absDiffSWAR L (packL L N (fun _ => 2 ^ (L - 1))) (packL L N (fun _ => 2 ^ (L - 1) - 1))
        (packL L N p) (packL L N q) =
      packL L N (fun i => ((p i : ℤ) - (q i : ℤ)).natAbs) := by
  set G : ℕ := 2 ^ (L - 1)
  set P : ℕ := 2 ^ (L - 1) - 1
  have hLpos : 0 < L := by lia
  have h2G : 2 * G = 2 ^ L := by
    change 2 * 2 ^ (L - 1) = 2 ^ L
    rw [← pow_succ']
    congr 1; lia
  have hG_pos : 0 < G := Nat.two_pow_pos (L - 1)
  have hG_lt : G < 2 ^ L := by lia
  have hP_lt : P < 2 ^ L := by lia
  have hp_lt : ∀ i < N, p i < 2 ^ L := fun i hi => lt_trans (hp i hi) hG_lt
  have hq_lt : ∀ i < N, q i < 2 ^ L := fun i hi => lt_trans (hq i hi) hG_lt
  have hd1_eq : (packL L N p ||| packL L N (fun _ => G)) - packL L N q =
      packL L N (fun i => G + p i - q i) := by
    rw [packL_or L hLpos N p _ hp_lt (fun _ _ => hG_lt)]
    have hor : packL L N (fun i => p i ||| G) = packL L N (fun i => G + p i) :=
      packL_congr fun i hi => or_two_pow_of_lt (hp i hi)
    rw [hor, packL_sub (fun i hi => by have := hq i hi; lia)]
  have hd2_eq : (packL L N q ||| packL L N (fun _ => G)) - packL L N p =
      packL L N (fun i => G + q i - p i) := by
    rw [packL_or L hLpos N q _ hq_lt (fun _ _ => hG_lt)]
    have hor : packL L N (fun i => q i ||| G) = packL L N (fun i => G + q i) :=
      packL_congr fun i hi => or_two_pow_of_lt (hq i hi)
    rw [hor, packL_sub (fun i hi => by have := hp i hi; lia)]
  have hd1_lt : ∀ i < N, G + p i - q i < 2 ^ L := fun i hi => by
    have := hp i hi; lia
  have hd2_lt : ∀ i < N, G + q i - p i < 2 ^ L := fun i hi => by
    have := hq i hi; lia
  have hgeBits : packL L N (fun i => G + p i - q i) &&& packL L N (fun _ => G) =
      packL L N (fun i => if q i ≤ p i then G else 0) := by
    rw [packL_and L hLpos N _ _ hd1_lt (fun _ _ => hG_lt)]
    exact packL_congr fun i hi => and_two_pow_guard rfl (hp i hi) (hq i hi)
  have hgeSh : packL L N (fun i => if q i ≤ p i then G else 0) >>> (L - 1) =
      packL L N (fun i => if q i ≤ p i then 1 else 0) := by
    rw [packL_shiftRight_within L N (L - 1) _ (fun i _ => by split_ifs; exact dvd_refl _; exact dvd_zero _)]
    refine packL_congr fun i _ => ?_
    split_ifs
    · rw [Nat.shiftRight_eq_div_pow, Nat.div_self hG_pos]
    · rw [Nat.shiftRight_eq_div_pow, Nat.zero_div]
  have hgeMask : packL L N (fun i => if q i ≤ p i then G else 0) -
      packL L N (fun i => if q i ≤ p i then 1 else 0) =
      packL L N (fun i => if q i ≤ p i then P else 0) := by
    rw [packL_sub (fun i _ => by split_ifs; exact hG_pos; exact le_rfl)]
    refine packL_congr fun i _ => ?_
    split_ifs <;> rfl
  have hltMask : packL L N (fun _ => P) ^^^ packL L N (fun i => if q i ≤ p i then P else 0) =
      packL L N (fun i => if q i ≤ p i then 0 else P) := by
    rw [packL_xor L hLpos N _ _ (fun _ _ => hP_lt) (fun i _ => by split_ifs; exact hP_lt; exact Nat.two_pow_pos L)]
    refine packL_congr fun i _ => ?_
    split_ifs
    · exact Nat.xor_self P
    · exact Nat.xor_zero P
  have hpart1 : (packL L N (fun i => G + p i - q i) ^^^ packL L N (fun _ => G)) &&&
      packL L N (fun i => if q i ≤ p i then P else 0) =
      packL L N (fun i => if q i ≤ p i then p i - q i else 0) := by
    rw [packL_xor L hLpos N _ _ hd1_lt (fun _ _ => hG_lt),
      packL_and L hLpos N _ _ (fun i hi => Nat.xor_lt_two_pow (hd1_lt i hi) hG_lt)
        (fun i _ => by split_ifs; exact hP_lt; exact Nat.two_pow_pos L)]
    refine packL_congr fun i hi => ?_
    by_cases hqp : q i ≤ p i
    · simp only [hqp, ↓reduceIte]
      have hsplit : G + p i - q i = G + (p i - q i) := by lia
      have hlt : p i - q i < G := by have := hp i hi; lia
      rw [hsplit, xor_two_pow_add_of_lt hlt, and_two_pow_sub_one_of_lt hlt]
    · simp only [hqp, ↓reduceIte, Nat.and_zero]
  have hpart2 : (packL L N (fun i => G + q i - p i) ^^^ packL L N (fun _ => G)) &&&
      packL L N (fun i => if q i ≤ p i then 0 else P) =
      packL L N (fun i => if q i ≤ p i then 0 else q i - p i) := by
    rw [packL_xor L hLpos N _ _ hd2_lt (fun _ _ => hG_lt),
      packL_and L hLpos N _ _ (fun i hi => Nat.xor_lt_two_pow (hd2_lt i hi) hG_lt)
        (fun i _ => by split_ifs; exact Nat.two_pow_pos L; exact hP_lt)]
    refine packL_congr fun i hi => ?_
    by_cases hqp : q i ≤ p i
    · simp only [hqp, ↓reduceIte, Nat.and_zero]
    · simp only [hqp, ↓reduceIte]
      have hsplit : G + q i - p i = G + (q i - p i) := by lia
      have hlt : q i - p i < G := by have := hq i hi; lia
      rw [hsplit, xor_two_pow_add_of_lt hlt, and_two_pow_sub_one_of_lt hlt]
  unfold absDiffSWAR
  dsimp only
  rw [hd1_eq, hd2_eq, hgeBits, hgeSh, hgeMask, hltMask, hpart1, hpart2,
    packL_or L hLpos N _ _
      (fun i hi => by split_ifs; have := hp i hi; lia; exact Nat.two_pow_pos L)
      (fun i hi => by split_ifs; exact Nat.two_pow_pos L; have := hq i hi; lia)]
  refine packL_congr fun i _ => ?_
  by_cases hqp : q i ≤ p i
  · simp only [hqp, ↓reduceIte, Nat.or_zero]; lia
  · simp only [hqp, ↓reduceIte, Nat.zero_or]; lia

lemma dotSWAR_sound (L : ℕ) (_hL : 0 < L) (N : ℕ) (hN : 0 < N) (a w : ℕ → ℕ) (Ma Mw : ℕ)
    (ha : ∀ i < N, a i ≤ Ma) (hw : ∀ j < N, w j ≤ Mw)
    (hbound : N * Ma * Mw < 2 ^ L) :
    dotSWAR (L * (N - 1)) ((1 <<< L) - 1) (packL L N a) (packL L N w) =
      ∑ i ∈ Finset.range N, a i * w (N - 1 - i) := by
  set R : ℕ := 2 ^ L
  have hR_pos : 0 < R := Nat.two_pow_pos L
  have hprod_sum :
      packL L N a * packL L N w =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, (a p.1 * w p.2) * R ^ (p.1 + p.2) := by
    rw [Finset.sum_product, packL, packL, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change a i * R ^ i * (w j * R ^ j) = a i * w j * R ^ (i + j)
    rw [pow_add]; ring
  set S := Finset.range N ×ˢ Finset.range N
  set Slo := S.filter (fun p => p.1 + p.2 < N - 1)
  set Smid := S.filter (fun p => p.1 + p.2 = N - 1)
  set Shi := S.filter (fun p => N ≤ p.1 + p.2)
  have hpart :
      ∑ p ∈ S, (a p.1 * w p.2) * R ^ (p.1 + p.2) =
        (∑ p ∈ Slo, (a p.1 * w p.2) * R ^ (p.1 + p.2)) +
        (∑ p ∈ Smid, (a p.1 * w p.2) * R ^ (p.1 + p.2)) +
        (∑ p ∈ Shi, (a p.1 * w p.2) * R ^ (p.1 + p.2)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 + p.2 < N - 1)
      (fun p => (a p.1 * w p.2) * R ^ (p.1 + p.2))).symm
    rw [h1]
    have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun p => ¬ p.1 + p.2 < N - 1))
      (fun p => p.1 + p.2 = N - 1) (fun p => (a p.1 * w p.2) * R ^ (p.1 + p.2))).symm
    rw [h2, ← add_assoc]
    congr 1
    · congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [Finset.mem_filter, Smid]; lia
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [Finset.mem_filter, Shi]; lia
  set c : ℕ → ℕ := fun k => ∑ p ∈ S.filter (fun p => p.1 + p.2 = k), a p.1 * w p.2
  have hc_lt : ∀ k < N, c k < R := by
    intro k hk
    have hcard : (S.filter (fun p => p.1 + p.2 = k)).card ≤ N := by
      have hsub : S.filter (fun p => p.1 + p.2 = k) ⊆
          (Finset.range N).image (fun i => (i, k - i)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hpk⟩
        rcases Finset.mem_product.mp hpS with ⟨hi, _⟩
        exact Finset.mem_image.mpr ⟨p.1, hi, by ext <;> simp; lia⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hle : c k ≤ (S.filter (fun p => p.1 + p.2 = k)).card * (Ma * Mw) := by
      calc c k ≤ ∑ _p ∈ S.filter (fun p => p.1 + p.2 = k), Ma * Mw := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hi, hj⟩
            exact Nat.mul_le_mul (ha p.1 (Finset.mem_range.mp hi)) (hw p.2 (Finset.mem_range.mp hj))
        _ = (S.filter (fun p => p.1 + p.2 = k)).card * (Ma * Mw) := by simp
    calc c k ≤ (S.filter (fun p => p.1 + p.2 = k)).card * (Ma * Mw) := hle
      _ ≤ N * (Ma * Mw) := Nat.mul_le_mul_right _ hcard
      _ = N * Ma * Mw := by ring
      _ < R := hbound
  have hlo_eq : ∑ p ∈ Slo, (a p.1 * w p.2) * R ^ (p.1 + p.2) = packL L (N - 1) c := by
    rw [packL]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Slo) (t := Finset.range (N - 1))
      (g := fun p => p.1 + p.2) (f := fun p => (a p.1 * w p.2) * R ^ (p.1 + p.2))
      (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
    rw [← hfib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < N - 1 := Finset.mem_range.mp hk
    rw [Finset.sum_mul]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [Finset.mem_filter, Slo]
      constructor
      · rintro ⟨⟨hpS, _⟩, rfl⟩; exact ⟨hpS, rfl⟩
      · rintro ⟨hpS, rfl⟩; exact ⟨⟨hpS, hk_lt⟩, rfl⟩
    · rw [(Finset.mem_filter.mp hp).2]
  have hlo_lt : ∑ p ∈ Slo, (a p.1 * w p.2) * R ^ (p.1 + p.2) < R ^ (N - 1) := by
    rw [hlo_eq]
    exact packL_lt L (N - 1) c (fun k hk => hc_lt k (by lia))
  have hmid_eq : ∑ p ∈ Smid, (a p.1 * w p.2) * R ^ (p.1 + p.2) = c (N - 1) * R ^ (N - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  have hc_mid_eq : c (N - 1) = ∑ i ∈ Finset.range N, a i * w (N - 1 - i) := by
    symm
    refine Finset.sum_nbij (fun i => (i, N - 1 - i)) ?_ ?_ ?_ ?_
    · intro i hi
      have hi_lt : i < N := Finset.mem_range.mp hi
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hi_lt, by lia⟩, by lia⟩
    · intro i₁ _ i₂ _ h
      exact congrArg Prod.fst h
    · intro p hp
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨p.1, Finset.mem_coe.mpr (Finset.mem_range.mpr hp.1.1), by ext <;> simp; lia⟩
    · intro i _; rfl
  have hhi_eq : ∃ qHi, ∑ p ∈ Shi, (a p.1 * w p.2) * R ^ (p.1 + p.2) = qHi * R * R ^ (N - 1) := by
    refine ⟨∑ p ∈ Shi, (a p.1 * w p.2) * R ^ (p.1 + p.2 - N), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hge : N ≤ p.1 + p.2 := (Finset.mem_filter.mp hp).2
    have hexp : p.1 + p.2 = (p.1 + p.2 - N) + 1 + (N - 1) := by lia
    conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
    ring
  rcases hhi_eq with ⟨qHi, hhi⟩
  unfold dotSWAR
  rw [hprod_sum, hpart, hmid_eq, hhi, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
  have hpow : 2 ^ (L * (N - 1)) = R ^ (N - 1) := pow_mul 2 L (N - 1)
  rw [hpow]
  have hsum_eq :
      (∑ p ∈ Slo, (a p.1 * w p.2) * R ^ (p.1 + p.2)) + c (N - 1) * R ^ (N - 1) +
          qHi * R * R ^ (N - 1) =
        (∑ p ∈ Slo, (a p.1 * w p.2) * R ^ (p.1 + p.2)) + (c (N - 1) + qHi * R) * R ^ (N - 1) := by
    ring
  rw [hsum_eq, Nat.add_mul_div_right _ _ (pow_pos hR_pos (N - 1)),
    Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
  have hmid_lt : c (N - 1) < R := hc_lt (N - 1) (by lia)
  have hand_mod : (c (N - 1) + qHi * R) &&& (R - 1) = c (N - 1) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, testBit_add_mul_two_pow hmid_lt]
    by_cases hk : k < L
    · simp [hk]
    · have hge : L ≤ k := by lia
      have h0 : (c (N - 1)).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hmid_lt (Nat.pow_le_pow_right (by decide) hge))
      simp [hk, h0]
  rw [hand_mod, hc_mid_eq]

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadBridge
