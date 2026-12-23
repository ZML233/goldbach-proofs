import Conjectures.TriangleLogSaving.Fb09.Defs
import Conjectures.TriangleLogSaving.Fb09.Primorial
import Conjectures.TriangleLogSaving.Fb09.Constants
import Conjectures.TriangleLogSaving.Fb09.SingularSeries
import Conjectures.TriangleLogSaving.Fb09.RoughDecomp
import Conjectures.TriangleLogSaving.Fb09.ScaleWindow
import Conjectures.TriangleLogSaving.Fb09.PrimeAPInst
import Conjectures.TriangleLogSaving.Fb09.Blocks
import Conjectures.TriangleLogSaving.Fb09.Rebalance
import Conjectures.TriangleLogSaving.Fb09.BrunSieve
import Conjectures.TriangleLogSaving.Fb09.ExpectationsCore
import Conjectures.TriangleLogSaving.Fb09.SemiprimeCore

noncomputable section

namespace Fb09

open scoped Classical

private lemma coprime_mod_of_mem_JW_bridge {k q : ℕ} (hq : q ∈ JW k) :
    Nat.Coprime (q % W k) (W k) := by
  have hcop : Nat.Coprime q (W k) := (Finset.mem_filter.mp hq).2
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  rw [← Nat.gcd_rec (W k) q, Nat.gcd_comm]
  exact hcop

private lemma cube_gt_of_win_prime {n q : ℕ} (hn : 1024 ≤ n) (hq : q ∈ win n) :
    n < (n - q) ^ 3 := by
  have h4 : n ≤ 4 * (n - q) := (win_reflect_mem hq).1
  have h1 : n ^ 3 ≤ 64 * (n - q) ^ 3 := by
    calc
      n ^ 3 ≤ (4 * (n - q)) ^ 3 := Nat.pow_le_pow_left h4 3
      _ = 64 * (n - q) ^ 3 := by ring
  have h2 : 64 * n < n ^ 3 := by
    have hsq : 64 < n * n := by nlinarith only [hn]
    calc
      64 * n < (n * n) * n := Nat.mul_lt_mul_of_pos_right hsq (by omega)
      _ = n ^ 3 := by ring
  omega

private lemma cube_gt_of_win_sq {n q p : ℕ} (hn : 1024 ≤ n) (hq : q ∈ win n)
    (hmul : n - q = p * p) : n < p ^ 3 := by
  have h4 : n ≤ 4 * (p * p) := hmul ▸ (win_reflect_mem hq).1
  have h1 : n ^ 3 ≤ 64 * (p ^ 3) ^ 2 := by
    calc
      n ^ 3 ≤ (4 * (p * p)) ^ 3 := Nat.pow_le_pow_left h4 3
      _ = 64 * (p ^ 3) ^ 2 := by ring
  have h2 : 64 * n ^ 2 < n ^ 3 := by
    have hpos : 0 < n ^ 2 := by positivity
    calc
      64 * n ^ 2 < n * n ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) hpos
      _ = n ^ 3 := by ring
  have hsq : n ^ 2 < (p ^ 3) ^ 2 := by omega
  by_contra hle
  have hle' : p ^ 3 ≤ n := Nat.le_of_not_lt hle
  have hpow : (p ^ 3) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hle' 2
  omega

private lemma cube_gt_of_fifth_gt {n p₁ : ℕ} (hp₁ : 1 ≤ p₁) (h5 : n ^ 2 < p₁ ^ 5) :
    n < p₁ ^ 3 := by
  by_contra hle
  have hle' : p₁ ^ 3 ≤ n := Nat.le_of_not_lt hle
  have h6 : p₁ ^ 6 ≤ n ^ 2 := by
    calc
      p₁ ^ 6 = (p₁ ^ 3) ^ 2 := by ring
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hle' 2
  have h56 : p₁ ^ 5 ≤ p₁ ^ 6 := by
    have hmul : p₁ ^ 5 * 1 ≤ p₁ ^ 5 * p₁ := Nat.mul_le_mul_left (p₁ ^ 5) hp₁
    calc
      p₁ ^ 5 = p₁ ^ 5 * 1 := (mul_one _).symm
      _ ≤ p₁ ^ 5 * p₁ := hmul
      _ = p₁ ^ 6 := by ring
  omega

private lemma Pset_fiber_card_eq {n m a : ℕ}
    (hn : 1024 ≤ n) (heven : Even n) (hm : 0 < m) (ha : a < m) (hmn : m ≤ n) :
    (((keep n (win n)).filter fun q => Nat.Prime (n - q)).filter fun q => q % m = a).card =
      ((Finset.Ico ((n + 3) / 4) (n / 2)).filter fun x =>
        Nat.Prime x ∧ x % m = (n + m - a) % m).card := by
  have hfilt :
      (((keep n (win n)).filter fun q => Nat.Prime (n - q)).filter fun q => q % m = a) =
        ((win n).filter fun q => q % m = a ∧ Nat.Prime (n - q)) := by
    ext q
    simp only [keep, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hqw, _⟩, hp⟩, hmod⟩
      exact ⟨hqw, hmod, hp⟩
    · rintro ⟨hqw, hmod, hp⟩
      exact ⟨⟨⟨hqw, prime_rough_of_gt hp (cube_gt_of_win_prime hn hqw)⟩, hp⟩, hmod⟩
  rw [hfilt, win_bij_x_pred_even heven m a Nat.Prime hm ha hmn]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  tauto

private lemma Aset_fiber_card_eq {n m a : ℕ}
    (hn : 1024 ≤ n) (heven : Even n) (hm : 0 < m) (ha : a < m) (hmn : m ≤ n) :
    (((keep n (win n)).filter (hit n)).filter fun q => q % m = a).card =
      (hitXSet n m ((n + m - a) % m)).card := by
  let Qpred : ℕ → Prop := fun x =>
    ∃ p₁ p₂, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧
      n < p₁ ^ 3 ∧ p₁ ^ 5 ≤ n ^ 2 ∧ x = p₁ * p₂
  have hfilt :
      (((keep n (win n)).filter (hit n)).filter fun q => q % m = a) =
        ((win n).filter fun q => q % m = a ∧ Qpred (n - q)) := by
    ext q
    simp only [keep, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hqw, hr⟩, hh⟩, hmod⟩
      exact ⟨hqw, hmod, (hit_iff_semiprime_bound hn hqw hr).mp hh⟩
    · rintro ⟨hqw, hmod, p₁, p₂, hp₁, hp₂, hlt, h3, h5, hmul⟩
      have hr : rough n (n - q) :=
        hmul ▸ semiprime_rough_of_gt hp₁ hp₂ (le_of_lt hlt) h3
      have hh : hit n q :=
        (hit_iff_semiprime_bound hn hqw hr).mpr ⟨p₁, p₂, hp₁, hp₂, hlt, h3, h5, hmul⟩
      exact ⟨⟨⟨hqw, hr⟩, hh⟩, hmod⟩
  rw [hfilt, win_bij_x_pred_even heven m a Qpred hm ha hmn]
  rfl

private lemma Bset_fiber_card_bounds {n m a : ℕ}
    (hn : 1024 ≤ n) (heven : Even n) (hm : 0 < m) (ha : a < m) (hmn : m ≤ n) :
    (highXSet n m ((n + m - a) % m)).card ≤
      (((keep n (win n)).filter fun q => ¬ Nat.Prime (n - q) ∧ ¬ hit n q).filter fun q =>
        q % m = a).card ∧
    (((keep n (win n)).filter fun q => ¬ Nat.Prime (n - q) ∧ ¬ hit n q).filter fun q =>
        q % m = a).card ≤
      (highXSet n m ((n + m - a) % m)).card + (Nat.sqrt n + 1) := by
  let Bpred : ℕ → Prop := fun x =>
    (∃ p : ℕ, Nat.Prime p ∧ x = p * p) ∨
      (∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ n ^ 2 < p₁ ^ 5 ∧ x = p₁ * p₂)
  have hfilt :
      (((keep n (win n)).filter fun q => ¬ Nat.Prime (n - q) ∧ ¬ hit n q).filter fun q =>
        q % m = a) =
        ((win n).filter fun q => q % m = a ∧ Bpred (n - q)) := by
    ext q
    simp only [keep, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hqw, hr⟩, hB⟩, hmod⟩
      exact ⟨hqw, hmod, (high_semiprime_iff hn hqw hr).mp hB⟩
    · rintro ⟨hqw, hmod, hBpred⟩
      have hr : rough n (n - q) := by
        rcases hBpred with ⟨p, hp, hmul⟩ | ⟨p₁, p₂, hp₁, hp₂, hlt, h5, hmul⟩
        · exact hmul ▸ semiprime_rough_of_gt hp hp le_rfl (cube_gt_of_win_sq hn hqw hmul)
        · exact hmul ▸ semiprime_rough_of_gt hp₁ hp₂ (le_of_lt hlt)
            (cube_gt_of_fifth_gt hp₁.one_le h5)
      have hB : ¬ Nat.Prime (n - q) ∧ ¬ hit n q := (high_semiprime_iff hn hqw hr).mpr hBpred
      exact ⟨⟨⟨hqw, hr⟩, hB⟩, hmod⟩
  rw [hfilt, win_bij_x_pred_even heven m a Bpred hm ha hmn]
  set rMod : ℕ := (n + m - a) % m
  set SB : Finset ℕ := (Finset.Ico ((n + 3) / 4) (n / 2)).filter fun x =>
    x % m = rMod ∧ Bpred x
  set Sq : Finset ℕ := (Finset.range n).filter fun x => ∃ p : ℕ, Nat.Prime p ∧ x = p * p
  have hsub_lo : highXSet n m rMod ⊆ SB := by
    intro x hx
    simp only [highXSet, SB, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.1, Or.inr hx.2.2⟩
  have hsub_hi : SB ⊆ highXSet n m rMod ∪ Sq := by
    intro x hx
    simp only [SB, Finset.mem_filter, Finset.mem_Ico] at hx
    rw [Finset.mem_union]
    rcases hx.2.2 with hsq | hhigh
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsq⟩
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hx.1, hx.2.1, hhigh⟩
  refine ⟨Finset.card_le_card hsub_lo, ?_⟩
  calc
    SB.card ≤ (highXSet n m rMod ∪ Sq).card := Finset.card_le_card hsub_hi
    _ ≤ (highXSet n m rMod).card + Sq.card := Finset.card_union_le _ _
    _ ≤ (highXSet n m rMod).card + (Nat.sqrt n + 1) :=
      Nat.add_le_add_left (card_prime_squares_le n) _

private lemma sum_validResidues_card_bounds {m n : ℕ} {f : ℕ → ℕ} {lo hi : ℝ}
    (h : ∀ a ∈ validResidues m n, lo ≤ (f a : ℝ) ∧ (f a : ℝ) ≤ hi) :
    (psiW m n : ℝ) * lo ≤ ((∑ a ∈ validResidues m n, f a : ℕ) : ℝ) ∧
    ((∑ a ∈ validResidues m n, f a : ℕ) : ℝ) ≤ (psiW m n : ℝ) * hi := by
  rw [Nat.cast_sum]
  constructor
  · calc
      (psiW m n : ℝ) * lo = ∑ _a ∈ validResidues m n, lo := by
        rw [Finset.sum_const, nsmul_eq_mul, psiW]
      _ ≤ ∑ a ∈ validResidues m n, (f a : ℝ) :=
        Finset.sum_le_sum fun a ha => (h a ha).1
  · calc
      ∑ a ∈ validResidues m n, (f a : ℝ) ≤ ∑ _a ∈ validResidues m n, hi :=
        Finset.sum_le_sum fun a ha => (h a ha).2
      _ = (psiW m n : ℝ) * hi := by
        rw [Finset.sum_const, nsmul_eq_mul, psiW]

private lemma pBar_mul_psiW_mul_Mfib_eq {k h : ℕ} (hk : 11 ≤ k) :
    ((W k : ℝ) / (((W k).totient : ℝ) * L k)) *
      ((psiW (W k) (center k h) : ℝ) *
        ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ)))) =
      ((singSeries (W k) (center k h) / 4) * scale (center k h)) *
        (Real.log (center k h : ℝ) / L k) := by
  have hX_gt1 : (1 : ℝ) < (X k : ℝ) := by
    have hnat : 1 < X k := by
      unfold X
      have h2 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact_mod_cast hnat
  have hL_ne : L k ≠ 0 := (Real.log_pos hX_gt1).ne'
  have hn_gt1 : (1 : ℝ) < (center k h : ℝ) :=
    lt_of_lt_of_le hX_gt1 (by exact_mod_cast X_le_center k h)
  have hlogn_ne : Real.log (center k h : ℝ) ≠ 0 := (Real.log_pos hn_gt1).ne'
  have hphi_ne : ((W k).totient : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (W_totient_pos k)).ne'
  unfold singSeries scale
  field_simp [hphi_ne, hL_ne, hlogn_ne]

private lemma sum_p0_kappa_bounds {k h : ℕ} {T : Finset ℕ}
    (hk : 11 ≤ k) (hT : T ⊆ JW k) (hL2000 : 2000 ≤ L k)
    (hlog : L k ≤ Real.log (center k h : ℝ) ∧
      Real.log (center k h : ℝ) ≤ (1 + (1 : ℝ) / 1000) * L k)
    (hp0 : ∀ q ∈ JW k,
      ((W k : ℝ) / (((W k).totient : ℝ) * L k)) * (1 - 2 / L k) ≤
        p0 k (blkIdx k q) (q % W k) ∧
      p0 k (blkIdx k q) (q % W k) ≤
        ((W k : ℝ) / (((W k).totient : ℝ) * L k)) * (1 + 2 / L k))
    {cLo cHi : ℝ} (hcLo : 0 ≤ cLo) (hcHi : 0 ≤ cHi)
    (hcard :
      cLo * ((psiW (W k) (center k h) : ℝ) *
        ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ)))) ≤
          (T.card : ℝ) ∧
      (T.card : ℝ) ≤ cHi * ((psiW (W k) (center k h) : ℝ) *
        ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ))))) :
    ((999 / 1000 : ℝ) * cLo) * ((singSeries (W k) (center k h) / 4) * scale (center k h)) ≤
      ∑ q ∈ T, p0 k (blkIdx k q) (q % W k) ∧
    ∑ q ∈ T, p0 k (blkIdx k q) (q % W k) ≤
      ((1001 / 1000 : ℝ) * (1001 / 1000 : ℝ) * cHi) *
        ((singSeries (W k) (center k h) / 4) * scale (center k h)) := by
  set n : ℕ := center k h
  set κ : ℝ := (singSeries (W k) n / 4) * scale n
  set pBar : ℝ := (W k : ℝ) / (((W k).totient : ℝ) * L k)
  set Mfib : ℝ := (n : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (n : ℝ))
  have hLpos : 0 < L k := by linarith only [hL2000]
  have hpBar_nn : 0 ≤ pBar := by positivity
  have hκ_nn : 0 ≤ κ :=
    mul_nonneg (div_nonneg (singSeries_nonneg _ _) (by norm_num)) (scale_nonneg n)
  have h2L : 2 / L k ≤ (1 : ℝ) / 1000 := by
    rw [div_le_div_iff₀ hLpos (by norm_num)]
    linarith only [hL2000]
  have hp0T : ∀ q ∈ T,
      pBar * (999 / 1000 : ℝ) ≤ p0 k (blkIdx k q) (q % W k) ∧
      p0 k (blkIdx k q) (q % W k) ≤ pBar * (1001 / 1000 : ℝ) := by
    intro q hq
    have hb := hp0 q (hT hq)
    constructor
    · have h1 : (999 / 1000 : ℝ) ≤ 1 - 2 / L k := by linarith only [h2L]
      exact le_trans (mul_le_mul_of_nonneg_left h1 hpBar_nn) hb.1
    · have h2 : 1 + 2 / L k ≤ (1001 / 1000 : ℝ) := by linarith only [h2L]
      exact le_trans hb.2 (mul_le_mul_of_nonneg_left h2 hpBar_nn)
  have hsum := sum_p0_bounds hp0T
  have hid : pBar * ((psiW (W k) n : ℝ) * Mfib) = κ * (Real.log (n : ℝ) / L k) :=
    pBar_mul_psiW_mul_Mfib_eq (k := k) (h := h) hk
  have hratio_lo : (1 : ℝ) ≤ Real.log (n : ℝ) / L k :=
    (one_le_div hLpos).mpr hlog.1
  have hratio_hi : Real.log (n : ℝ) / L k ≤ (1001 / 1000 : ℝ) := by
    rw [div_le_iff₀ hLpos]
    linarith only [hlog.2]
  have hbase_lo : κ ≤ pBar * ((psiW (W k) n : ℝ) * Mfib) := by
    rw [hid]
    exact le_mul_of_one_le_right hκ_nn hratio_lo
  have hbase_hi : pBar * ((psiW (W k) n : ℝ) * Mfib) ≤ (1001 / 1000 : ℝ) * κ := by
    rw [hid, mul_comm ((1001 / 1000 : ℝ)) κ]
    exact mul_le_mul_of_nonneg_left hratio_hi hκ_nn
  constructor
  · calc
      ((999 / 1000 : ℝ) * cLo) * κ
          ≤ ((999 / 1000 : ℝ) * cLo) * (pBar * ((psiW (W k) n : ℝ) * Mfib)) :=
            mul_le_mul_of_nonneg_left hbase_lo (by positivity)
      _ = (pBar * (999 / 1000 : ℝ)) * (cLo * ((psiW (W k) n : ℝ) * Mfib)) := by ring
      _ ≤ (pBar * (999 / 1000 : ℝ)) * (T.card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard.1 (by positivity)
      _ ≤ ∑ q ∈ T, p0 k (blkIdx k q) (q % W k) := hsum.1
  · calc
      ∑ q ∈ T, p0 k (blkIdx k q) (q % W k)
          ≤ (pBar * (1001 / 1000 : ℝ)) * (T.card : ℝ) := hsum.2
      _ ≤ (pBar * (1001 / 1000 : ℝ)) * (cHi * ((psiW (W k) n : ℝ) * Mfib)) :=
            mul_le_mul_of_nonneg_left hcard.2 (by positivity)
      _ = ((1001 / 1000 : ℝ) * cHi) * (pBar * ((psiW (W k) n : ℝ) * Mfib)) := by ring
      _ ≤ ((1001 / 1000 : ℝ) * cHi) * ((1001 / 1000 : ℝ) * κ) :=
            mul_le_mul_of_nonneg_left hbase_hi (by positivity)
      _ = ((1001 / 1000 : ℝ) * (1001 / 1000 : ℝ) * cHi) * κ := by ring

private lemma sum_pPrime_sub_p0_kappa_le {k h : ℕ} {T : Finset ℕ}
    (hT_keep : T ⊆ keep (center k h) (JW k ∩ win (center k h)))
    (hnum : 1 ≤ numBlks k) (hL2 : 2 ≤ L k)
    (hp0 : ∀ q ∈ JW k, 0 ≤ p0 k (blkIdx k q) (q % W k) ∧
      p0 k (blkIdx k q) (q % W k) ≤
        ((W k : ℝ) / (((W k).totient : ℝ) * L k)) * (1 + 2 / L k))
    (hbon : ∀ j < numBlks k, ∀ a < W k, Nat.Coprime a (W k) →
      0 ≤ bonus k j a ∧ bonus k j a ≤ (1 / 200 : ℝ) * p0 k j a)
    (hbrun : (2 * ((W k : ℝ) / (((W k).totient : ℝ) * L k))) *
      (((keep (center k h) (JW k ∩ win (center k h))) ∩ Z0 k).card : ℝ) ≤
        (3 / 10000 : ℝ) * scale (center k h))
    {κ : ℝ} (hκ : (3 / 10 : ℝ) * scale (center k h) ≤ κ) :
    |(∑ q ∈ T, pPrime k q) - (∑ q ∈ T, p0 k (blkIdx k q) (q % W k))| ≤
      (1 / 200 : ℝ) * (∑ q ∈ T, p0 k (blkIdx k q) (q % W k)) + (1 / 1000 : ℝ) * κ := by
  have hT_JW : T ⊆ JW k :=
    hT_keep.trans ((keep_subset _ _).trans Finset.inter_subset_left)
  set Pmax : ℝ := 2 * ((W k : ℝ) / (((W k).totient : ℝ) * L k))
  have hLpos : 0 < L k := by linarith only [hL2]
  have hPmax_nn : 0 ≤ Pmax := by positivity
  have hPmax_bd : ∀ q ∈ T, 0 ≤ p0 k (blkIdx k q) (q % W k) ∧
      p0 k (blkIdx k q) (q % W k) ≤ Pmax := by
    intro q hq
    have hb := hp0 q (hT_JW hq)
    refine ⟨hb.1, le_trans hb.2 ?_⟩
    have h2L : 1 + 2 / L k ≤ 2 := by
      have hdiv : 2 / L k ≤ 1 := (div_le_one hLpos).mpr hL2
      linarith only [hdiv]
    have hpref : 0 ≤ (W k : ℝ) / (((W k).totient : ℝ) * L k) := by positivity
    calc
      ((W k : ℝ) / (((W k).totient : ℝ) * L k)) * (1 + 2 / L k)
          ≤ ((W k : ℝ) / (((W k).totient : ℝ) * L k)) * 2 :=
            mul_le_mul_of_nonneg_left h2L hpref
      _ = Pmax := by dsimp only [Pmax]; ring
  have hbon_T : ∀ q ∈ T ∩ N0 k, 0 ≤ bonus k (blkIdx k q) (q % W k) ∧
      bonus k (blkIdx k q) (q % W k) ≤ (1 / 200 : ℝ) * p0 k (blkIdx k q) (q % W k) := by
    intro q hq
    have hqJW : q ∈ JW k := hT_JW (Finset.mem_inter.mp hq).1
    exact hbon (blkIdx k q) (blkIdx_lt_numBlks hnum) (q % W k) (Nat.mod_lt q (W_pos k))
      (coprime_mod_of_mem_JW_bridge hqJW)
  have hsub := sum_pPrime_sub_p0_le hT_JW (by norm_num : (0 : ℝ) ≤ 1 / 200) hPmax_bd hbon_T
  have hcard_le : ((T ∩ Z0 k).card : ℝ) ≤
      (((keep (center k h) (JW k ∩ win (center k h))) ∩ Z0 k).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hT_keep))
  have hZ_le : Pmax * ((T ∩ Z0 k).card : ℝ) ≤ (1 / 1000 : ℝ) * κ := by
    calc
      Pmax * ((T ∩ Z0 k).card : ℝ)
          ≤ Pmax * (((keep (center k h) (JW k ∩ win (center k h))) ∩ Z0 k).card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard_le hPmax_nn
      _ ≤ (3 / 10000 : ℝ) * scale (center k h) := hbrun
      _ ≤ (1 / 1000 : ℝ) * κ := by linarith only [hκ]
  linarith only [hsub, hZ_le]

private lemma prime_sq_err_eventually :
    ∀ᶠ k : ℕ in Filter.atTop,
      (w k) ^ 3 ≤ X k ∧
      w k ≤ X k ∧
      W k ≤ X k ∧
      ∀ h ∈ Finset.range (H k + 1),
        ((Nat.sqrt (center k h) + 1 : ℕ) : ℝ) ≤
          (1 / 1000 : ℝ) *
            ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ))) := by
  filter_upwards [Filter.eventually_ge_atTop 60, W_le_L_sq,
    tendsto_L.eventually_ge_atTop 2000,
    log_pow_le_X_rpow 3 ((1 : ℝ) / 4) (by norm_num),
    log_center_ratio (1 / 1000) (by norm_num)] with k hk60 hWle hL2000 hL3_rpow hlogc
  have hLpos : 0 < L k := by linarith only [hL2000]
  have hL3 : (L k) ^ 3 ≤ (X k : ℝ) ^ ((1 : ℝ) / 4) := by
    have heq : (L k) ^ (3 : ℝ) = (L k) ^ (3 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [heq] at hL3_rpow
  have hX1 : (1 : ℝ) ≤ (X k : ℝ) := by
    unfold X
    exact_mod_cast Nat.one_le_two_pow (n := k)
  have hXpos : (0 : ℝ) < (X k : ℝ) := by linarith only [hX1]
  have hX4_le_X : (X k : ℝ) ^ ((1 : ℝ) / 4) ≤ (X k : ℝ) := by
    calc
      (X k : ℝ) ^ ((1 : ℝ) / 4) ≤ (X k : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = (X k : ℝ) := Real.rpow_one _
  have hw_le_L : (w k : ℝ) ≤ L k := by
    have hlog_nn : 0 ≤ Real.log (L k) := Real.log_nonneg (by linarith only [hL2000])
    have hfl : (w k : ℝ) ≤ Real.log (L k) := Nat.floor_le hlog_nn
    have hlog_le : Real.log (L k) ≤ L k - 1 := Real.log_le_sub_one_of_pos hLpos
    linarith only [hfl, hlog_le]
  have hw3 : (w k) ^ 3 ≤ X k := by
    have hcube : (w k : ℝ) ^ 3 ≤ (L k) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hw_le_L 3
    have hreal : (((w k) ^ 3 : ℕ) : ℝ) ≤ (X k : ℝ) := by
      push_cast
      linarith only [hcube, hL3, hX4_le_X]
    exact_mod_cast hreal
  have hwX : w k ≤ X k := by
    have hle : w k ≤ (w k) ^ 3 := by
      rcases Nat.eq_zero_or_pos (w k) with h0 | hpos
      · rw [h0]; simp
      · exact Nat.le_self_pow (by norm_num) _
    exact le_trans hle hw3
  have hWX : W k ≤ X k := by
    have hL23 : (L k) ^ 2 ≤ (L k) ^ 3 := by nlinarith only [hL2000]
    have hreal : (W k : ℝ) ≤ (X k : ℝ) := by linarith only [hWle, hL23, hL3, hX4_le_X]
    exact_mod_cast hreal
  have h16000_le : (16000 : ℝ) ≤ (X k : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpow_nat : 16000 ^ 4 ≤ X k := by
      unfold X
      have h1 : 16000 ^ 4 ≤ 2 ^ 60 := by norm_num
      have h2 : 2 ^ 60 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk60
      exact le_trans h1 h2
    have hpow_real : (16000 : ℝ) ^ (4 : ℕ) ≤ (X k : ℝ) := by exact_mod_cast hpow_nat
    have h := Real.rpow_le_rpow (by positivity) hpow_real (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hsimpl : ((16000 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = 16000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith only [h, hsimpl]
  refine ⟨hw3, hwX, hWX, fun h hh => ?_⟩
  set n : ℕ := center k h
  have hX_le_n : X k ≤ n := X_le_center k h
  have hX_le_nR : (X k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hX_le_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hXpos hX_le_nR
  have hsqrt_ge1 : 1 ≤ Nat.sqrt n := by
    refine Nat.le_sqrt.mpr ?_
    have : 1 ≤ X k := by exact_mod_cast hX1
    omega
  have hsqrt_le : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hnat : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n := by omega
    have hcast : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by exact_mod_cast hnat
    have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have h2 : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith only [h2, sq (Nat.sqrt n : ℝ)]
    linarith only [hcast, hsq]
  have h16000L3 : 16000 * (L k) ^ 3 ≤ Real.sqrt (n : ℝ) := by
    have hprod : 16000 * (L k) ^ 3 ≤
        (X k : ℝ) ^ ((1 : ℝ) / 4) * (X k : ℝ) ^ ((1 : ℝ) / 4) :=
      mul_le_mul h16000_le hL3 (by positivity) (by positivity)
    have hrpow : (X k : ℝ) ^ ((1 : ℝ) / 4) * (X k : ℝ) ^ ((1 : ℝ) / 4) =
        Real.sqrt (X k : ℝ) := by
      rw [← Real.rpow_add hXpos, Real.sqrt_eq_rpow]
      norm_num
    have hsqrt_mono : Real.sqrt (X k : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hX_le_nR
    linarith only [hprod, hrpow, hsqrt_mono]
  have hlogn_bounds := hlogc h hh
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hLpos hlogn_bounds.1
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * L k := by linarith only [hlogn_bounds.2, hLpos]
  have hphi_pos : (0 : ℝ) < ((W k).totient : ℝ) := Nat.cast_pos.mpr (W_totient_pos k)
  have hphi_le : ((W k).totient : ℝ) ≤ (L k) ^ 2 :=
    le_trans (Nat.cast_le.mpr (Nat.totient_le (W k))) hWle
  have hden_le : 4 * ((W k).totient : ℝ) * Real.log (n : ℝ) ≤ 8 * (L k) ^ 3 := by
    have hmul : ((W k).totient : ℝ) * Real.log (n : ℝ) ≤ (L k) ^ 2 * (2 * L k) :=
      mul_le_mul hphi_le hlogn_le hlogn_pos.le (by positivity)
    linarith only [hmul]
  have hden_pos : 0 < 4 * ((W k).totient : ℝ) * Real.log (n : ℝ) := by positivity
  have hdiv_ge :
      (1 / 1000 : ℝ) * ((n : ℝ) / (8 * (L k) ^ 3)) ≤
        (1 / 1000 : ℝ) * ((n : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (n : ℝ))) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le hden_pos hden_le)
      (by norm_num)
  have hstep : 2 * Real.sqrt (n : ℝ) ≤ (1 / 1000 : ℝ) * ((n : ℝ) / (8 * (L k) ^ 3)) := by
    have hrew : (1 / 1000 : ℝ) * ((n : ℝ) / (8 * (L k) ^ 3)) =
        (n : ℝ) / (8000 * (L k) ^ 3) := by ring
    rw [hrew, le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hmul : (16000 * (L k) ^ 3) * Real.sqrt (n : ℝ) ≤
        Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right h16000L3 (Real.sqrt_nonneg _)
    linarith only [hmul, hsq]
  linarith only [hsqrt_le, hstep, hdiv_ge]

private lemma primeAP_at_centers_eventually :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ h ∈ Finset.range (H k + 1), ∀ r < W k, Nat.Coprime r (W k) →
        |(((Finset.Ico ((center k h + 3) / 4) (center k h / 2)).filter fun x =>
            Nat.Prime x ∧ x % W k = r).card : ℝ) -
          (center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ))| ≤
          ((1 : ℝ) / 100) *
            ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ))) := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
    (prime_count_quarter_half_AP ((1 : ℝ) / 100) (by norm_num) 2 (by norm_num))
  filter_upwards [Filter.eventually_ge_atTop (max N0 11), W_le_L_sq,
    tendsto_L.eventually_ge_atTop 1, log_center_ratio (1 / 1000) (by norm_num)] with
    k hk hWle hL1 hlogc h hh r hr hcop
  set n : ℕ := center k h
  have hkN0 : N0 ≤ k := le_trans (le_max_left _ _) hk
  have hk11 : 11 ≤ k := le_trans (le_max_right _ _) hk
  have hn_ge : N0 ≤ n := by
    have hk_le_X : k ≤ X k := le_of_lt (Nat.lt_two_pow_self (n := k))
    exact le_trans hkN0 (le_trans hk_le_X (X_le_center k h))
  have hlog_ge : L k ≤ Real.log (n : ℝ) := (hlogc h hh).1
  have hW_rpow : (W k : ℝ) ≤ (Real.log (n : ℝ)) ^ (2 : ℝ) := by
    have hsq : (L k) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hL1]) hlog_ge 2
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans hWle hsq
  have hspec := hN0 N0 le_rfl n (W k) r hn_ge (center_even (by omega)) (W_pos k) hW_rpow hr hcop
  simpa only [mul_div_assoc] using hspec

private lemma E0_bounds_all_centers {k h : ℕ}
    (hk : 11 ≤ k) (h2W : 2 ∣ W k)
    (hw3 : (w k) ^ 3 ≤ X k) (hwX : w k ≤ X k) (hWX : W k ≤ X k)
    (hL2000 : 2000 ≤ L k) (hh : h ∈ Finset.range (H k + 1))
    (hlog : L k ≤ Real.log (center k h : ℝ) ∧
      Real.log (center k h : ℝ) ≤ (1 + (1 : ℝ) / 1000) * L k)
    (hp0 : ∀ q ∈ JW k,
      ((W k : ℝ) / (((W k).totient : ℝ) * L k)) * (1 - 2 / L k) ≤
        p0 k (blkIdx k q) (q % W k) ∧
      p0 k (blkIdx k q) (q % W k) ≤
        ((W k : ℝ) / (((W k).totient : ℝ) * L k)) * (1 + 2 / L k))
    (hsq_err : ((Nat.sqrt (center k h) + 1 : ℕ) : ℝ) ≤
      (1 / 1000 : ℝ) *
        ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ))))
    (hP_ap : ∀ r < W k, Nat.Coprime r (W k) →
      |(((Finset.Ico ((center k h + 3) / 4) (center k h / 2)).filter fun x =>
          Nat.Prime x ∧ x % W k = r).card : ℝ) -
        (center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ))| ≤
        ((1 : ℝ) / 100) *
          ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ))))
    (hHit_h : ∀ r < W k, Nat.Coprime r (W k) →
      |((hitXSet (center k h) (W k) r).card : ℝ) -
          Real.log (4 / 3) *
            ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ)))| ≤
        ((1 : ℝ) / 100) *
          ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ))))
    (hHigh_h : ∀ r < W k, Nat.Coprime r (W k) →
      |((highXSet (center k h) (W k) r).card : ℝ) -
          Real.log (3 / 2) *
            ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ)))| ≤
        ((1 : ℝ) / 100) *
          ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ)))) :
    ((98 / 100 : ℝ) * ((singSeries (W k) (center k h) / 4) * scale (center k h)) ≤
        ∑ q ∈ Pset (center k h) (JW k ∩ win (center k h)), p0 k (blkIdx k q) (q % W k) ∧
      ∑ q ∈ Pset (center k h) (JW k ∩ win (center k h)), p0 k (blkIdx k q) (q % W k) ≤
        (102 / 100 : ℝ) * ((singSeries (W k) (center k h) / 4) * scale (center k h))) ∧
    ((269 / 1000 : ℝ) * ((singSeries (W k) (center k h) / 4) * scale (center k h)) ≤
        ∑ q ∈ Aset (center k h) (JW k ∩ win (center k h)), p0 k (blkIdx k q) (q % W k) ∧
      ∑ q ∈ Aset (center k h) (JW k ∩ win (center k h)), p0 k (blkIdx k q) (q % W k) ≤
        (302 / 1000 : ℝ) * ((singSeries (W k) (center k h) / 4) * scale (center k h))) ∧
    ((389 / 1000 : ℝ) * ((singSeries (W k) (center k h) / 4) * scale (center k h)) ≤
        ∑ q ∈ Bset (center k h) (JW k ∩ win (center k h)), p0 k (blkIdx k q) (q % W k) ∧
      ∑ q ∈ Bset (center k h) (JW k ∩ win (center k h)), p0 k (blkIdx k q) (q % W k) ≤
        (425 / 1000 : ℝ) * ((singSeries (W k) (center k h) / 4) * scale (center k h))) ∧
    ((658 / 1000 : ℝ) * ((singSeries (W k) (center k h) / 4) * scale (center k h)) ≤
        ∑ q ∈ Dset (center k h) (JW k ∩ win (center k h)), p0 k (blkIdx k q) (q % W k) ∧
      ∑ q ∈ Dset (center k h) (JW k ∩ win (center k h)), p0 k (blkIdx k q) (q % W k) ≤
        (727 / 1000 : ℝ) * ((singSeries (W k) (center k h) / 4) * scale (center k h))) := by
  set n : ℕ := center k h
  set κ : ℝ := (singSeries (W k) n / 4) * scale n
  have hh_le : h ≤ H k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  have hWpos : 0 < W k := W_pos k
  have hWn : W k ≤ n := le_trans hWX (X_le_center k h)
  have heven : Even n := center_even (by omega)
  have hn1024 : 1024 ≤ n := by
    have hX1024 : 1024 ≤ X k := by
      unfold X
      have h10 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      norm_num at h10 ⊢
      omega
    exact le_trans hX1024 (X_le_center k h)
  set Mfib : ℝ := (n : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (n : ℝ))
  have hMfib_nn : 0 ≤ Mfib := by
    have hLpos : 0 < L k := by linarith only [hL2000]
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hLpos hlog.1
    positivity
  have hκ_nn : 0 ≤ κ :=
    mul_nonneg (div_nonneg (singSeries_nonneg _ _) (by norm_num)) (scale_nonneg n)
  have hvalid_r : ∀ a ∈ validResidues (W k) n,
      a < W k ∧ (n + W k - a) % W k < W k ∧ Nat.Coprime ((n + W k - a) % W k) (W k) := by
    intro a ha
    have hmem := Finset.mem_filter.mp ha
    have halt : a < W k := Finset.mem_range.mp hmem.1
    have hcop_r : Nat.Coprime ((n + W k - a) % W k) (W k) := by
      simpa only [Nat.mod_eq_of_lt halt] using hmem.2.2
    exact ⟨halt, Nat.mod_lt _ hWpos, hcop_r⟩
  have hP_card :
      (99 / 100 : ℝ) * ((psiW (W k) n : ℝ) * Mfib) ≤ ((Pset n (JW k ∩ win n)).card : ℝ) ∧
      ((Pset n (JW k ∩ win n)).card : ℝ) ≤ (101 / 100 : ℝ) * ((psiW (W k) n : ℝ) * Mfib) := by
    have hsum_eq : (Pset n (JW k ∩ win n)).card =
        ∑ a ∈ validResidues (W k) n,
          (((keep n (win n)).filter fun q => Nat.Prime (n - q)).filter fun q =>
            q % W k = a).card :=
      card_keep_JW_win_filter_eq_sum_win hk h2W hWpos hw3 hwX hWn hh_le (fun q => Nat.Prime (n - q))
    rw [hsum_eq]
    have hfib := sum_validResidues_card_bounds (m := W k) (n := n)
      (f := fun a => (((keep n (win n)).filter fun q => Nat.Prime (n - q)).filter fun q =>
        q % W k = a).card)
      (lo := (99 / 100 : ℝ) * Mfib) (hi := (101 / 100 : ℝ) * Mfib) fun a ha => by
        obtain ⟨halt, hrlt, hrcop⟩ := hvalid_r a ha
        rw [Pset_fiber_card_eq hn1024 heven hWpos halt hWn]
        have hbd := abs_sub_le_iff.mp (hP_ap ((n + W k - a) % W k) hrlt hrcop)
        constructor <;> linarith only [hbd.1, hbd.2]
    constructor <;> linarith only [hfib.1, hfib.2]
  have hA_card :
      (27 / 100 : ℝ) * ((psiW (W k) n : ℝ) * Mfib) ≤ ((Aset n (JW k ∩ win n)).card : ℝ) ∧
      ((Aset n (JW k ∩ win n)).card : ℝ) ≤ (30 / 100 : ℝ) * ((psiW (W k) n : ℝ) * Mfib) := by
    have hsum_eq : (Aset n (JW k ∩ win n)).card =
        ∑ a ∈ validResidues (W k) n,
          (((keep n (win n)).filter (hit n)).filter fun q => q % W k = a).card :=
      card_keep_JW_win_filter_eq_sum_win hk h2W hWpos hw3 hwX hWn hh_le (hit n)
    rw [hsum_eq]
    have hfib := sum_validResidues_card_bounds (m := W k) (n := n)
      (f := fun a => (((keep n (win n)).filter (hit n)).filter fun q => q % W k = a).card)
      (lo := (27 / 100 : ℝ) * Mfib) (hi := (30 / 100 : ℝ) * Mfib) fun a ha => by
        obtain ⟨halt, hrlt, hrcop⟩ := hvalid_r a ha
        rw [Aset_fiber_card_eq hn1024 heven hWpos halt hWn]
        have hbd := abs_sub_le_iff.mp (hHit_h ((n + W k - a) % W k) hrlt hrcop)
        have hlo_c : (28 / 100 : ℝ) * Mfib ≤ Real.log (4 / 3) * Mfib :=
          mul_le_mul_of_nonneg_right log_four_thirds_gt.le hMfib_nn
        have hhi_c : Real.log (4 / 3) * Mfib ≤ (29 / 100 : ℝ) * Mfib :=
          mul_le_mul_of_nonneg_right log_four_thirds_lt.le hMfib_nn
        constructor <;> linarith only [hbd.1, hbd.2, hlo_c, hhi_c]
    constructor <;> linarith only [hfib.1, hfib.2]
  have hB_card :
      (39 / 100 : ℝ) * ((psiW (W k) n : ℝ) * Mfib) ≤ ((Bset n (JW k ∩ win n)).card : ℝ) ∧
      ((Bset n (JW k ∩ win n)).card : ℝ) ≤ (421 / 1000 : ℝ) * ((psiW (W k) n : ℝ) * Mfib) := by
    have hB_eq : Bset n (JW k ∩ win n) =
        (keep n (JW k ∩ win n)).filter fun q => ¬ Nat.Prime (n - q) ∧ ¬ hit n q := by
      unfold Bset Dset
      rw [Finset.filter_filter]
    have hsum_eq : (Bset n (JW k ∩ win n)).card =
        ∑ a ∈ validResidues (W k) n,
          (((keep n (win n)).filter fun q => ¬ Nat.Prime (n - q) ∧ ¬ hit n q).filter fun q =>
            q % W k = a).card := by
      rw [hB_eq]
      exact card_keep_JW_win_filter_eq_sum_win hk h2W hWpos hw3 hwX hWn hh_le
        (fun q => ¬ Nat.Prime (n - q) ∧ ¬ hit n q)
    rw [hsum_eq]
    have hfib := sum_validResidues_card_bounds (m := W k) (n := n)
      (f := fun a =>
        (((keep n (win n)).filter fun q => ¬ Nat.Prime (n - q) ∧ ¬ hit n q).filter fun q =>
          q % W k = a).card)
      (lo := (39 / 100 : ℝ) * Mfib) (hi := (421 / 1000 : ℝ) * Mfib) fun a ha => by
        obtain ⟨halt, hrlt, hrcop⟩ := hvalid_r a ha
        have hbf := Bset_fiber_card_bounds hn1024 heven hWpos halt hWn
        have hbf_lo : ((highXSet n (W k) ((n + W k - a) % W k)).card : ℝ) ≤
            ((((keep n (win n)).filter fun q => ¬ Nat.Prime (n - q) ∧ ¬ hit n q).filter fun q =>
              q % W k = a).card : ℝ) := by exact_mod_cast hbf.1
        have hbf_hi : ((((keep n (win n)).filter fun q =>
              ¬ Nat.Prime (n - q) ∧ ¬ hit n q).filter fun q => q % W k = a).card : ℝ) ≤
            ((highXSet n (W k) ((n + W k - a) % W k)).card : ℝ) +
              ((Nat.sqrt n + 1 : ℕ) : ℝ) := by exact_mod_cast hbf.2
        have hbd := abs_sub_le_iff.mp (hHigh_h ((n + W k - a) % W k) hrlt hrcop)
        have hlo_c : (40 / 100 : ℝ) * Mfib ≤ Real.log (3 / 2) * Mfib :=
          mul_le_mul_of_nonneg_right log_three_halves_gt.le hMfib_nn
        have hhi_c : Real.log (3 / 2) * Mfib ≤ (41 / 100 : ℝ) * Mfib :=
          mul_le_mul_of_nonneg_right log_three_halves_lt.le hMfib_nn
        constructor <;> linarith only [hbf_lo, hbf_hi, hbd.1, hbd.2, hlo_c, hhi_c, hsq_err]
    constructor <;> linarith only [hfib.1, hfib.2]
  have hP_sub : Pset n (JW k ∩ win n) ⊆ JW k := (Pset_subset n _).trans Finset.inter_subset_left
  have hA_sub : Aset n (JW k ∩ win n) ⊆ JW k := (Aset_subset n _).trans Finset.inter_subset_left
  have hB_sub : Bset n (JW k ∩ win n) ⊆ JW k := (Bset_subset n _).trans Finset.inter_subset_left
  have hP_E0 : ((999 / 1000 : ℝ) * (99 / 100)) * κ ≤
      ∑ q ∈ Pset n (JW k ∩ win n), p0 k (blkIdx k q) (q % W k) ∧
      ∑ q ∈ Pset n (JW k ∩ win n), p0 k (blkIdx k q) (q % W k) ≤
      ((1001 / 1000 : ℝ) * (1001 / 1000) * (101 / 100)) * κ :=
    sum_p0_kappa_bounds hk hP_sub hL2000 hlog hp0 (by norm_num) (by norm_num) hP_card
  have hA_E0 : ((999 / 1000 : ℝ) * (27 / 100)) * κ ≤
      ∑ q ∈ Aset n (JW k ∩ win n), p0 k (blkIdx k q) (q % W k) ∧
      ∑ q ∈ Aset n (JW k ∩ win n), p0 k (blkIdx k q) (q % W k) ≤
      ((1001 / 1000 : ℝ) * (1001 / 1000) * (30 / 100)) * κ :=
    sum_p0_kappa_bounds hk hA_sub hL2000 hlog hp0 (by norm_num) (by norm_num) hA_card
  have hB_E0 : ((999 / 1000 : ℝ) * (39 / 100)) * κ ≤
      ∑ q ∈ Bset n (JW k ∩ win n), p0 k (blkIdx k q) (q % W k) ∧
      ∑ q ∈ Bset n (JW k ∩ win n), p0 k (blkIdx k q) (q % W k) ≤
      ((1001 / 1000 : ℝ) * (1001 / 1000) * (421 / 1000)) * κ :=
    sum_p0_kappa_bounds hk hB_sub hL2000 hlog hp0 (by norm_num) (by norm_num) hB_card
  have hAD : Aset n (JW k ∩ win n) ⊆ Dset n (JW k ∩ win n) :=
    Aset_subset_Dset (by omega) Finset.inter_subset_right
  have hD_sum : ∑ q ∈ Dset n (JW k ∩ win n), p0 k (blkIdx k q) (q % W k) =
      (∑ q ∈ Aset n (JW k ∩ win n), p0 k (blkIdx k q) (q % W k)) +
        (∑ q ∈ Bset n (JW k ∩ win n), p0 k (blkIdx k q) (q % W k)) := by
    rw [← Aset_union_Bset_of_subset hAD, Finset.sum_union (disjoint_Aset_Bset n _)]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith only [hP_E0.1, hκ_nn]
  · linarith only [hP_E0.2, hκ_nn]
  · linarith only [hA_E0.1, hκ_nn]
  · linarith only [hA_E0.2, hκ_nn]
  · linarith only [hB_E0.1, hκ_nn]
  · linarith only [hB_E0.2, hκ_nn]
  · rw [hD_sum]; linarith only [hA_E0.1, hB_E0.1, hκ_nn]
  · rw [hD_sum]; linarith only [hA_E0.2, hB_E0.2, hκ_nn]

private lemma expectations_h0_case {k : ℕ} {Q : Finset ℕ}
    (hk : 11 ≤ k) (h2W : 2 ∣ W k) (hQ : Q ⊆ JW k) (hZ : Disjoint Q (Z0 k))
    (hB_E0_lo : (389 / 1000 : ℝ) * ((singSeries (W k) (X k) / 4) * scale (X k)) ≤
      ∑ q ∈ Bset (X k) (JW k ∩ win (X k)), p0 k (blkIdx k q) (q % W k))
    (hdev : |((Q ∩ B0 k).card : ℝ) - ∑ q ∈ B0 k, pPrime k q| ≤ ((1 : ℝ) / 1000) * scale (X k)) :
    let S := Q ∩ win (X k)
    ((1 : ℝ) / 50) * scale (X k) ≤ r (X k) S ∧
    ((1 : ℝ) / 50) * scale (X k) ≤ margin (X k) S ∧
    gap (X k) S ≤ -(((1 : ℝ) / 50) * scale (X k)) := by
  set κ0 : ℝ := (singSeries (W k) (X k) / 4) * scale (X k)
  have hc0 : center k 0 = X k := by unfold center; simp
  have hκ0_ge : (3 / 10 : ℝ) * scale (X k) ≤ κ0 := by
    have hs : (6 / 5 : ℝ) ≤ singSeries (W k) (X k) := by
      rw [← hc0]
      exact singSeries_ge (W_pos k) h2W (center_even (by omega))
    have hsc : 0 ≤ scale (X k) := scale_nonneg (X k)
    dsimp only [κ0]
    nlinarith only [hs, hsc]
  have hκ0_nn : 0 ≤ κ0 := le_trans (mul_nonneg (by norm_num) (scale_nonneg (X k))) hκ0_ge
  have hB0_lo : (36 / 100 : ℝ) * κ0 ≤ ∑ q ∈ B0 k, pPrime k q := by
    rw [sum_pPrime_B0_eq k, ← Bset_X_eq_B0 k]
    linarith only [hB_E0_lo, hκ0_nn]
  have hδ0 : ((1 : ℝ) / 1000) * scale (X k) ≤ (1 / 20 : ℝ) * scale (X k) := by
    have hsc : 0 ≤ scale (X k) := scale_nonneg (X k)
    linarith only [hsc]
  exact h0_all_three_one_fiftieth hQ hZ hκ0_ge hB0_lo hδ0 hdev

private lemma expectations_h_pos_case {k h : ℕ} {Q : Finset ℕ}
    (hk : 11 ≤ k) (h2W : 2 ∣ W k) (hnum1 : 1 ≤ numBlks k) (hL2 : 2 ≤ L k)
    (hQ : Q ⊆ JW k)
    (hp0_nn_hi : ∀ q ∈ JW k,
      0 ≤ p0 k (blkIdx k q) (q % W k) ∧
      p0 k (blkIdx k q) (q % W k) ≤
        ((W k : ℝ) / (((W k).totient : ℝ) * L k)) * (1 + 2 / L k))
    (hbon_k : ∀ j < numBlks k, ∀ a < W k, Nat.Coprime a (W k) →
      0 ≤ bonus k j a ∧ bonus k j a ≤ (1 / 200 : ℝ) * p0 k j a)
    (hbrun_h : (2 * ((W k : ℝ) / (((W k).totient : ℝ) * L k))) *
      (((keep (center k h) (JW k ∩ win (center k h))) ∩ Z0 k).card : ℝ) ≤
        (3 / 10000 : ℝ) * scale (center k h))
    (hsc_ratio : (1 - (1 : ℝ) / 5) * scale (X k) ≤ scale (center k h))
    (hE0_P : (98 / 100 : ℝ) * ((singSeries (W k) (center k h) / 4) * scale (center k h)) ≤
        ∑ q ∈ Pset (center k h) (JW k ∩ win (center k h)), p0 k (blkIdx k q) (q % W k) ∧
      ∑ q ∈ Pset (center k h) (JW k ∩ win (center k h)), p0 k (blkIdx k q) (q % W k) ≤
        (102 / 100 : ℝ) * ((singSeries (W k) (center k h) / 4) * scale (center k h)))
    (hE0_A : (269 / 1000 : ℝ) * ((singSeries (W k) (center k h) / 4) * scale (center k h)) ≤
        ∑ q ∈ Aset (center k h) (JW k ∩ win (center k h)), p0 k (blkIdx k q) (q % W k) ∧
      ∑ q ∈ Aset (center k h) (JW k ∩ win (center k h)), p0 k (blkIdx k q) (q % W k) ≤
        (302 / 1000 : ℝ) * ((singSeries (W k) (center k h) / 4) * scale (center k h)))
    (hE0_D : (658 / 1000 : ℝ) * ((singSeries (W k) (center k h) / 4) * scale (center k h)) ≤
        ∑ q ∈ Dset (center k h) (JW k ∩ win (center k h)), p0 k (blkIdx k q) (q % W k) ∧
      ∑ q ∈ Dset (center k h) (JW k ∩ win (center k h)), p0 k (blkIdx k q) (q % W k) ≤
        (727 / 1000 : ℝ) * ((singSeries (W k) (center k h) / 4) * scale (center k h)))
    (hdevP : |((Q ∩ Pset (center k h) (JW k ∩ win (center k h))).card : ℝ) -
        ∑ q ∈ Pset (center k h) (JW k ∩ win (center k h)), pPrime k q| ≤
      ((1 : ℝ) / 1000) * scale (X k))
    (hdevA : |((Q ∩ Aset (center k h) (JW k ∩ win (center k h))).card : ℝ) -
        ∑ q ∈ Aset (center k h) (JW k ∩ win (center k h)), pPrime k q| ≤
      ((1 : ℝ) / 1000) * scale (X k))
    (hdevD : |((Q ∩ Dset (center k h) (JW k ∩ win (center k h))).card : ℝ) -
        ∑ q ∈ Dset (center k h) (JW k ∩ win (center k h)), pPrime k q| ≤
      ((1 : ℝ) / 1000) * scale (X k)) :
    let n := center k h
    let S := Q ∩ win n
    ((1 : ℝ) / 50) * scale n ≤ r n S ∧
    ((1 : ℝ) / 50) * scale n ≤ margin n S ∧
    ((1 : ℝ) / 50) * scale n ≤ gap n S := by
  set n : ℕ := center k h
  set κ : ℝ := (singSeries (W k) n / 4) * scale n
  have hκ_ge : (3 / 10 : ℝ) * scale n ≤ κ := by
    have hs : (6 / 5 : ℝ) ≤ singSeries (W k) n :=
      singSeries_ge (W_pos k) h2W (center_even (by omega))
    have hsc : 0 ≤ scale n := scale_nonneg n
    dsimp only [κ]
    nlinarith only [hs, hsc]
  have hκ_nn : 0 ≤ κ := le_trans (mul_nonneg (by norm_num) (scale_nonneg n)) hκ_ge
  have hP_diff := abs_sub_le_iff.mp (sum_pPrime_sub_p0_kappa_le
    (Pset_subset_keep n (JW k ∩ win n)) hnum1 hL2 hp0_nn_hi hbon_k hbrun_h hκ_ge)
  have hA_diff := abs_sub_le_iff.mp (sum_pPrime_sub_p0_kappa_le
    (Aset_subset_keep n (JW k ∩ win n)) hnum1 hL2 hp0_nn_hi hbon_k hbrun_h hκ_ge)
  have hD_diff := abs_sub_le_iff.mp (sum_pPrime_sub_p0_kappa_le
    (Dset_subset_keep n (JW k ∩ win n)) hnum1 hL2 hp0_nn_hi hbon_k hbrun_h hκ_ge)
  have hμP : (9 / 10 : ℝ) * κ ≤ ∑ q ∈ Pset n (JW k ∩ win n), pPrime k q := by
    linarith only [hE0_P.1, hE0_P.2, hP_diff.2, hκ_nn]
  have hμAlo : (26 / 100 : ℝ) * κ ≤ ∑ q ∈ Aset n (JW k ∩ win n), pPrime k q := by
    linarith only [hE0_A.1, hE0_A.2, hA_diff.2, hκ_nn]
  have hμAhi : ∑ q ∈ Aset n (JW k ∩ win n), pPrime k q ≤ (32 / 100 : ℝ) * κ := by
    linarith only [hE0_A.2, hA_diff.1, hκ_nn]
  have hμDlo : (64 / 100 : ℝ) * κ ≤ ∑ q ∈ Dset n (JW k ∩ win n), pPrime k q := by
    linarith only [hE0_D.1, hE0_D.2, hD_diff.2, hκ_nn]
  have hμDhi : ∑ q ∈ Dset n (JW k ∩ win n), pPrime k q ≤ (75 / 100 : ℝ) * κ := by
    linarith only [hE0_D.2, hD_diff.1, hκ_nn]
  have hδ : 40 * (((1 : ℝ) / 1000) * scale (X k)) ≤ (1 / 20 : ℝ) * scale n := by
    linarith only [hsc_ratio]
  have hdevP' : |((Pset n (Q ∩ win n)).card : ℝ) - ∑ q ∈ Pset n (JW k ∩ win n), pPrime k q| ≤
      ((1 : ℝ) / 1000) * scale (X k) := by
    rw [Pset_inter_win_of_subset hQ]
    exact hdevP
  have hdevA' : |((Aset n (Q ∩ win n)).card : ℝ) - ∑ q ∈ Aset n (JW k ∩ win n), pPrime k q| ≤
      ((1 : ℝ) / 1000) * scale (X k) := by
    rw [Aset_inter_win_of_subset hQ]
    exact hdevA
  have hdevD' : |((Dset n (Q ∩ win n)).card : ℝ) - ∑ q ∈ Dset n (JW k ∩ win n), pPrime k q| ≤
      ((1 : ℝ) / 1000) * scale (X k) := by
    rw [Dset_inter_win_of_subset hQ]
    exact hdevD
  exact margin_transfer_one_fiftieth hκ_ge hδ hμP hμAlo hμAhi hμDlo hμDhi
    hdevP' hdevA' hdevD'

theorem expectations_all_eventually
    (hHit : ∀ᶠ k : ℕ in Filter.atTop,
      ∀ h ∈ Finset.range (H k + 1), ∀ r < W k, Nat.Coprime r (W k) →
        |((hitXSet (center k h) (W k) r).card : ℝ) -
            Real.log (4 / 3) * ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ)))| ≤
          ((1 : ℝ) / 100) * ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ))))
    (hHigh : ∀ᶠ k : ℕ in Filter.atTop,
      ∀ h ∈ Finset.range (H k + 1), ∀ r < W k, Nat.Coprime r (W k) →
        |((highXSet (center k h) (W k) r).card : ℝ) -
            Real.log (3 / 2) * ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ)))| ≤
          ((1 : ℝ) / 100) * ((center k h : ℝ) / (4 * ((W k).totient : ℝ) * Real.log (center k h : ℝ)))) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (∀ Q : Finset ℕ, Q ⊆ JW k → Disjoint Q (Z0 k) →
        |((Q ∩ B0 k).card : ℝ) - ∑ q ∈ B0 k, pPrime k q| ≤ ((1 : ℝ) / 1000) * scale (X k) →
        let S := Q ∩ win (X k)
        ((1 : ℝ) / 50) * scale (X k) ≤ r (X k) S ∧
        ((1 : ℝ) / 50) * scale (X k) ≤ margin (X k) S ∧
        gap (X k) S ≤ -(((1 : ℝ) / 50) * scale (X k))) ∧
      (∀ h ∈ Finset.Icc 1 (H k),
        let n := center k h
        let P_all := Pset n (JW k ∩ win n)
        let A_all := Aset n (JW k ∩ win n)
        let D_all := Dset n (JW k ∩ win n)
        ∀ Q : Finset ℕ, Q ⊆ JW k →
          |((Q ∩ P_all).card : ℝ) - ∑ q ∈ P_all, pPrime k q| ≤ ((1 : ℝ) / 1000) * scale (X k) →
          |((Q ∩ A_all).card : ℝ) - ∑ q ∈ A_all, pPrime k q| ≤ ((1 : ℝ) / 1000) * scale (X k) →
          |((Q ∩ D_all).card : ℝ) - ∑ q ∈ D_all, pPrime k q| ≤ ((1 : ℝ) / 1000) * scale (X k) →
          let S := Q ∩ win n
          ((1 : ℝ) / 50) * scale n ≤ r n S ∧
          ((1 : ℝ) / 50) * scale n ≤ margin n S ∧
          ((1 : ℝ) / 50) * scale n ≤ gap n S) := by
  filter_upwards [hHit, hHigh, eventually_params, two_dvd_W,
    tendsto_L.eventually_ge_atTop 2000, prime_sq_err_eventually,
    primeAP_at_centers_eventually, log_center_ratio (1 / 1000) (by norm_num),
    scale_center_ratio (1 / 5) (by norm_num), p0_uniform_bounds,
    rebalance_eventually (1 / 200) (by norm_num),
    brun_Z0_weighted_eventually (3 / 10000) (by norm_num)] with
    k hHit_k hHigh_k hpar h2W hL2000 hsq_k hAP_k hlogc hscalec hp0_k hreb_k hbrun_k
  rcases hpar with ⟨hk11, _, _, hnum2, _, _, _, _⟩
  rcases hsq_k with ⟨hw3, hwX, hWX, hsq_err⟩
  have hp0_two : ∀ q ∈ JW k,
      ((W k : ℝ) / (((W k).totient : ℝ) * L k)) * (1 - 2 / L k) ≤
        p0 k (blkIdx k q) (q % W k) ∧
      p0 k (blkIdx k q) (q % W k) ≤
        ((W k : ℝ) / (((W k).totient : ℝ) * L k)) * (1 + 2 / L k) :=
    fun q hq => ⟨(hp0_k q hq).2.1, (hp0_k q hq).2.2⟩
  have hp0_nn_hi : ∀ q ∈ JW k,
      0 ≤ p0 k (blkIdx k q) (q % W k) ∧
      p0 k (blkIdx k q) (q % W k) ≤
        ((W k : ℝ) / (((W k).totient : ℝ) * L k)) * (1 + 2 / L k) :=
    fun q hq => ⟨(hp0_k q hq).1, (hp0_k q hq).2.2⟩
  have hbon_k : ∀ j < numBlks k, ∀ a < W k, Nat.Coprime a (W k) →
      0 ≤ bonus k j a ∧ bonus k j a ≤ (1 / 200 : ℝ) * p0 k j a :=
    fun j hj a ha hcop => ⟨(hreb_k.2 j hj a ha hcop).2.1, (hreb_k.2 j hj a ha hcop).2.2.1⟩
  constructor
  · intro Q hQ hZ hdev
    have h0_mem : 0 ∈ Finset.range (H k + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hc0 : center k 0 = X k := by unfold center; simp
    have hE0 := E0_bounds_all_centers hk11 h2W hw3 hwX hWX hL2000 h0_mem
      (hlogc 0 h0_mem) hp0_two (hsq_err 0 h0_mem) (hAP_k 0 h0_mem)
      (hHit_k 0 h0_mem) (hHigh_k 0 h0_mem)
    have hB_E0_lo : (389 / 1000 : ℝ) * ((singSeries (W k) (X k) / 4) * scale (X k)) ≤
        ∑ q ∈ Bset (X k) (JW k ∩ win (X k)), p0 k (blkIdx k q) (q % W k) := by
      simpa only [hc0] using hE0.2.2.1.1
    exact expectations_h0_case hk11 h2W hQ hZ hB_E0_lo hdev
  · intro h hh
    have hh_range : h ∈ Finset.range (H k + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hh).2)
    intro n P_all A_all D_all Q hQ hdevP hdevA hdevD
    have hE0 := E0_bounds_all_centers hk11 h2W hw3 hwX hWX hL2000 hh_range
      (hlogc h hh_range) hp0_two (hsq_err h hh_range) (hAP_k h hh_range)
      (hHit_k h hh_range) (hHigh_k h hh_range)
    exact expectations_h_pos_case hk11 h2W (by omega) (by linarith only [hL2000]) hQ
      hp0_nn_hi hbon_k (hbrun_k h hh) (hscalec h hh_range).1
      hE0.1 hE0.2.1 hE0.2.2.2 hdevP hdevA hdevD

end Fb09
