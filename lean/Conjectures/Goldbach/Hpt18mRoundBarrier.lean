import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hpt18mRoundBarrierAux

private lemma bernoulli_rat (n : ℕ) (t : ℚ) (ht : -1 ≤ t) :
    1 + (n : ℚ) * t ≤ (1 + t) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1t : 0 ≤ 1 + t := by linarith
    have hmul : (1 + (k : ℚ) * t) * (1 + t) ≤ (1 + t) ^ k * (1 + t) :=
      mul_le_mul_of_nonneg_right ih h1t
    have hsq : 0 ≤ (k : ℚ) * (t * t) := mul_nonneg (Nat.cast_nonneg k) (mul_self_nonneg t)
    have hpow : (1 + t) ^ (k + 1) = (1 + t) ^ k * (1 + t) := pow_succ (1 + t) k
    rw [hpow]
    push_cast
    nlinarith

private lemma nat_am_gm_step (r S x : ℕ) (hr : 0 < r) :
    (r + 1) ^ (r + 1) * S ^ r * x ≤ r ^ r * (S + x) ^ (r + 1) := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp [Nat.zero_pow hr]
  · have hS_pos : (0 : ℚ) < S := Nat.cast_pos.mpr hS
    have hr_pos : (0 : ℚ) < r := Nat.cast_pos.mpr hr
    have hr1_pos : (0 : ℚ) < (r : ℚ) + 1 := by linarith
    have hden_pos : (0 : ℚ) < ((r : ℚ) + 1) * S := mul_pos hr1_pos hS_pos
    have hden_ne : ((r : ℚ) + 1) * (S : ℚ) ≠ 0 := ne_of_gt hden_pos
    let t : ℚ := ((r : ℚ) * x - S) / (((r : ℚ) + 1) * S)
    have h1t_eq : 1 + t = (r : ℚ) * (S + x) / (((r : ℚ) + 1) * S) := by
      dsimp only [t]
      rw [one_add_div hden_ne]
      ring
    have h1t_nonneg : 0 ≤ 1 + t := by
      rw [h1t_eq]
      exact div_nonneg (mul_nonneg (le_of_lt hr_pos) (by positivity)) (le_of_lt hden_pos)
    have ht_ge : -1 ≤ t := by linarith
    have hbern := bernoulli_rat (r + 1) t ht_ge
    have hlhs_eq : 1 + ((r + 1 : ℕ) : ℚ) * t = (r : ℚ) * x / S := by
      dsimp only [t]
      push_cast
      have hS_ne : (S : ℚ) ≠ 0 := ne_of_gt hS_pos
      have hr1_ne : (r : ℚ) + 1 ≠ 0 := ne_of_gt hr1_pos
      field_simp [hS_ne, hr1_ne]
      ring
    rw [hlhs_eq, h1t_eq, div_pow] at hbern
    have hpow_pos : (0 : ℚ) < (((r : ℚ) + 1) * S) ^ (r + 1) := pow_pos hden_pos (r + 1)
    have hmul : ((r : ℚ) * x / S) * (((r : ℚ) + 1) * S) ^ (r + 1) ≤
        ((r : ℚ) * (S + x)) ^ (r + 1) := by
      have h1 := mul_le_mul_of_nonneg_right hbern (le_of_lt hpow_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hpow_pos)] at h1
    have hlhs_simp : ((r : ℚ) * x / S) * (((r : ℚ) + 1) * S) ^ (r + 1) =
        (r : ℚ) * (((r : ℚ) + 1) ^ (r + 1) * (S : ℚ) ^ r * x) := by
      have hS_ne : (S : ℚ) ≠ 0 := ne_of_gt hS_pos
      rw [mul_pow, pow_succ (S : ℚ) r]
      field_simp [hS_ne]
    have hrhs_simp : ((r : ℚ) * (S + x)) ^ (r + 1) =
        (r : ℚ) * ((r : ℚ) ^ r * (S + x) ^ (r + 1)) := by
      rw [mul_pow, pow_succ' (r : ℚ) r]
      ring
    rw [hlhs_simp, hrhs_simp] at hmul
    have hq : ((r : ℚ) + 1) ^ (r + 1) * (S : ℚ) ^ r * x ≤ (r : ℚ) ^ r * (S + x) ^ (r + 1) :=
      le_of_mul_le_mul_left hmul hr_pos
    exact_mod_cast hq

private lemma nat_am_gm (r : ℕ) (a : ℕ → ℕ) :
    r ^ r * ∏ i ∈ Finset.range r, a i ≤ (∑ i ∈ Finset.range r, a i) ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · let S := ∑ i ∈ Finset.range k, a i
      let P := ∏ i ∈ Finset.range k, a i
      have h1 : k ^ k * ((k + 1) ^ (k + 1) * (P * a k)) ≤ k ^ k * (S + a k) ^ (k + 1) := by
        calc
          k ^ k * ((k + 1) ^ (k + 1) * (P * a k))
              = (k + 1) ^ (k + 1) * (k ^ k * P) * a k := by ring
          _ ≤ (k + 1) ^ (k + 1) * S ^ k * a k :=
              Nat.mul_le_mul_right (a k) (Nat.mul_le_mul_left ((k + 1) ^ (k + 1)) ih)
          _ ≤ k ^ k * (S + a k) ^ (k + 1) := nat_am_gm_step k S (a k) hk
      exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hk)

private lemma exists_gap_aux (q : ℕ) :
    ∀ (a c : ℕ), a ≤ c → ∀ (S : Finset ℕ),
      (S.filter (fun x => a ≤ x ∧ x < c)).card = q →
      ∃ a' c', a ≤ a' ∧ a' ≤ c' ∧ c' ≤ c ∧
        (∀ x ∈ S, ¬ (a' ≤ x ∧ x < c')) ∧
        (c - a) + 1 ≤ (q + 1) * ((c' - a') + 1) := by
  induction q with
  | zero =>
    intro a c hac S hcard
    refine ⟨a, c, le_rfl, hac, le_rfl, ?_, by simp⟩
    intro x hx hax
    have hmem : x ∈ S.filter (fun x => a ≤ x ∧ x < c) := Finset.mem_filter.mpr ⟨hx, hax⟩
    have hpos : 0 < (S.filter (fun x => a ≤ x ∧ x < c)).card := Finset.card_pos.mpr ⟨x, hmem⟩
    omega
  | succ q ih =>
    intro a c hac S hcard
    let F := S.filter (fun x => a ≤ x ∧ x < c)
    have hFcard : F.card = q + 1 := hcard
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    let m := F.min' hne
    have hm_mem : m ∈ F := Finset.min'_mem F hne
    have hm_S : m ∈ S := (Finset.mem_filter.mp hm_mem).1
    have hma : a ≤ m := (Finset.mem_filter.mp hm_mem).2.1
    have hmc : m < c := (Finset.mem_filter.mp hm_mem).2.2
    have hleft_disj : ∀ x ∈ S, ¬ (a ≤ x ∧ x < m) := by
      intro x hx ⟨hax, hxm⟩
      have hxF : x ∈ F := Finset.mem_filter.mpr ⟨hx, hax, lt_trans hxm hmc⟩
      have hle : m ≤ x := Finset.min'_le F x hxF
      omega
    have hright_eq : S.filter (fun x => m + 1 ≤ x ∧ x < c) = F.erase m := by
      ext x
      simp only [F, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxS, hmx, hxc⟩
        exact ⟨by omega, hxS, by omega, hxc⟩
      · rintro ⟨hne_m, hxS, hax, hxc⟩
        have hxF : x ∈ F := Finset.mem_filter.mpr ⟨hxS, hax, hxc⟩
        have hle : m ≤ x := Finset.min'_le F x hxF
        exact ⟨hxS, by omega, hxc⟩
    have hright_card : (S.filter (fun x => m + 1 ≤ x ∧ x < c)).card = q := by
      rw [hright_eq, Finset.card_erase_of_mem hm_mem]
      omega
    rcases ih (m + 1) c (by omega) S hright_card with
      ⟨a₂, c₂, ha₂m, ha₂c₂, hc₂c, hright_disj, hbound⟩
    have hsplit : (c - a) + 1 = (m - a + 1) + ((c - (m + 1)) + 1) := by omega
    by_cases hcmp : c₂ - a₂ ≤ m - a
    · refine ⟨a, m, le_rfl, hma, le_of_lt hmc, hleft_disj, ?_⟩
      have h1 : (q + 1) * ((c₂ - a₂) + 1) ≤ (q + 1) * ((m - a) + 1) :=
        Nat.mul_le_mul_left (q + 1) (by omega)
      nlinarith
    · refine ⟨a₂, c₂, by omega, ha₂c₂, hc₂c, hright_disj, ?_⟩
      nlinarith

private lemma exists_gap (a c : ℕ) (hac : a ≤ c) (S : Finset ℕ) :
    ∃ a' c', a ≤ a' ∧ a' ≤ c' ∧ c' ≤ c ∧
      (∀ x ∈ S, ¬ (a' ≤ x ∧ x < c')) ∧
      (c - a) + 1 ≤ ((S.filter (fun x => a ≤ x ∧ x < c)).card + 1) * ((c' - a') + 1) :=
  exists_gap_aux _ a c hac S rfl

private def canon (D M : ℕ) (t : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x < D * M then
    if x < t (x / M) then D - x / M else D - x / M - 1
  else 0

private lemma canon_valid (D M : ℕ) (t : ℕ → ℕ) :
    Antitone (canon D M t) ∧ canon D M t 0 ≤ D := by
  constructor
  · intro x y hxy
    dsimp only [canon]
    by_cases hy : y < D * M
    · have hx : x < D * M := lt_of_le_of_lt hxy hy
      simp only [hx, hy, ↓reduceIte]
      have hdiv : x / M ≤ y / M := Nat.div_le_div_right hxy
      rcases eq_or_lt_of_le hdiv with heq | hlt
      · rw [heq]
        split_ifs with h1 h2 h2 <;> omega
      · split_ifs <;> omega
    · simp only [hy, ↓reduceIte]
      exact Nat.zero_le _
  · dsimp only [canon]
    simp only [Nat.zero_div]
    split_ifs <;> omega

private lemma canon_eq_hi {D M : ℕ} {t : ℕ → ℕ} {k x : ℕ}
    (hk : k < D) (hxlo : k * M ≤ x) (hxhi : x < (k + 1) * M) (hxt : x < t k) :
    canon D M t x = D - k := by
  have hxdiv : x / M = k := by
    apply Nat.div_eq_of_lt_le
    · exact hxlo
    · simpa [Nat.succ_mul] using hxhi
  have hxn : x < D * M := by
    have : (k + 1) * M ≤ D * M := Nat.mul_le_mul_right M (by omega)
    omega
  dsimp only [canon]
  simp only [hxn, hxdiv, hxt, ↓reduceIte]

private lemma canon_eq_lo {D M : ℕ} {t : ℕ → ℕ} {k x : ℕ}
    (hk : k < D) (hxlo : k * M ≤ x) (hxhi : x < (k + 1) * M) (hxt : t k ≤ x) :
    canon D M t x = D - k - 1 := by
  have hxdiv : x / M = k := by
    apply Nat.div_eq_of_lt_le
    · exact hxlo
    · simpa [Nat.succ_mul] using hxhi
  have hxn : x < D * M := by
    have : (k + 1) * M ≤ D * M := Nat.mul_le_mul_right M (by omega)
    omega
  have hnot : ¬ (x < t k) := by omega
  dsimp only [canon]
  simp only [hxn, hxdiv, hnot, ↓reduceIte]

private noncomputable def nextInterval (a c : ℕ) (S : Finset ℕ) : ℕ × ℕ := by
  classical
  exact if h : a ≤ c then
    let ex := exists_gap a c h S
    (Classical.choose ex, Classical.choose (Classical.choose_spec ex))
  else (a, c)

private lemma nextInterval_spec {a c : ℕ} (hac : a ≤ c) (S : Finset ℕ) :
    a ≤ (nextInterval a c S).1 ∧
    (nextInterval a c S).1 ≤ (nextInterval a c S).2 ∧
    (nextInterval a c S).2 ≤ c ∧
    (∀ x ∈ S, ¬ ((nextInterval a c S).1 ≤ x ∧ x < (nextInterval a c S).2)) ∧
    (c - a) + 1 ≤
      ((S.filter (fun x => a ≤ x ∧ x < c)).card + 1) *
        (((nextInterval a c S).2 - (nextInterval a c S).1) + 1) := by
  classical
  dsimp only [nextInterval]
  simp only [hac, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec (exists_gap a c hac S))

private noncomputable def states (D M : ℕ) (Q : ℕ → (ℕ → ℕ) → Finset ℕ) :
    ℕ → (ℕ → ℕ) × (ℕ → ℕ)
  | 0 => (fun k => k * M, fun k => (k + 1) * M)
  | j + 1 =>
    let prev := states D M Q j
    let S := Q j (canon D M prev.1)
    (fun k => (nextInterval (prev.1 k) (prev.2 k) S).1,
     fun k => (nextInterval (prev.1 k) (prev.2 k) S).2)

private lemma round_barrier_proof : (by
    classical
    exact
      ∀ (D b r : ℕ), 0 < D → 0 < b → 0 < r →
        let n := D * b^r
        let valid := fun f : ℕ → ℕ => Antitone f ∧ f 0 ≤ D
        ∀ Q : ℕ → (ℕ → ℕ) → Finset ℕ,
          (∀ j < r, ∀ f, valid f → Q j f ⊆ Finset.range n) →
          (∀ j < r, ∀ f g, valid f → valid g →
            (∀ i < j, ∀ x ∈ Q i f, f x = g x) → Q j f = Q j g) →
          (∀ f g, valid f → valid g → (∀ i < r, ∀ x ∈ Q i f, f x = g x) →
            ∀ x < n, f x = g x) →
          ∃ f, valid f ∧ D*r*(b-1) ≤ ∑ i ∈ Finset.range r, (Q i f).card) := by
  classical
  intro D b r hD hb hr n valid Q hQ_sub hQ_det hQ_id
  let M := b ^ r
  have hM : 0 < M := Nat.pow_pos hb
  have hn_eq : n = D * M := rfl
  let lo : ℕ → ℕ → ℕ := fun j => (states D M Q j).1
  let hi : ℕ → ℕ → ℕ := fun j => (states D M Q j).2
  let f : ℕ → ℕ → ℕ := fun j => canon D M (lo j)
  let S : ℕ → Finset ℕ := fun j => Q j (f j)
  have hvalid_f : ∀ j, valid (f j) := fun j => canon_valid D M (lo j)
  have hinv : ∀ j k, k * M ≤ lo j k ∧ lo j k ≤ hi j k ∧ hi j k ≤ (k + 1) * M := by
    intro j
    induction j with
    | zero =>
      intro k
      dsimp only [lo, hi, states]
      exact ⟨le_rfl, by nlinarith, le_rfl⟩
    | succ j ih =>
      intro k
      rcases ih k with ⟨h1, h2, h3⟩
      have hspec := nextInterval_spec h2 (S j)
      dsimp only [lo, hi, states]
      exact ⟨le_trans h1 hspec.1, hspec.2.1, le_trans hspec.2.2.1 h3⟩
  have hstep_spec : ∀ j k,
      lo j k ≤ lo (j + 1) k ∧
      lo (j + 1) k ≤ hi (j + 1) k ∧
      hi (j + 1) k ≤ hi j k ∧
      (∀ x ∈ S j, ¬ (lo (j + 1) k ≤ x ∧ x < hi (j + 1) k)) ∧
      (hi j k - lo j k) + 1 ≤
        (((S j).filter (fun x => lo j k ≤ x ∧ x < hi j k)).card + 1) *
          ((hi (j + 1) k - lo (j + 1) k) + 1) := by
    intro j k
    have h2 := (hinv j k).2.1
    exact nextInterval_spec h2 (S j)
  have hmono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → ∀ k, lo j₁ k ≤ lo j₂ k ∧ hi j₂ k ≤ hi j₁ k := by
    intro j₁ j₂ hle k
    induction hle with
    | refl => exact ⟨le_rfl, le_rfl⟩
    | @step m _ ih =>
      have hs := hstep_spec m k
      exact ⟨le_trans ih.1 hs.1, le_trans hs.2.2.1 ih.2⟩
  let Compat : ℕ → (ℕ → ℕ) → Prop := fun j g =>
    valid g ∧
    (∀ k < D, ∀ x, k * M ≤ x → x < lo j k → g x = D - k) ∧
    (∀ k < D, ∀ x, hi j k ≤ x → x < (k + 1) * M → g x = D - k - 1)
  have hCompat_mono : ∀ {j₁ j₂ : ℕ} {g : ℕ → ℕ}, j₁ ≤ j₂ → Compat j₂ g → Compat j₁ g := by
    intro j₁ j₂ g hle ⟨hv, hlo, hhi⟩
    refine ⟨hv, ?_, ?_⟩
    · intro k hk x hx1 hx2
      exact hlo k hk x hx1 (lt_of_lt_of_le hx2 (hmono hle k).1)
    · intro k hk x hx1 hx2
      exact hhi k hk x (le_trans (hmono hle k).2 hx1) hx2
  have hCompat_lo : ∀ j, Compat j (canon D M (lo j)) := by
    intro j
    refine ⟨canon_valid D M (lo j), ?_, ?_⟩
    · intro k hk x hx1 hx2
      exact canon_eq_hi hk hx1 (lt_of_lt_of_le hx2 (le_trans (hinv j k).2.1 (hinv j k).2.2)) hx2
    · intro k hk x hx1 hx2
      exact canon_eq_lo hk (le_trans (hinv j k).1 (le_trans (hinv j k).2.1 hx1)) hx2
        (le_trans (hinv j k).2.1 hx1)
  have hCompat_hi : ∀ j, Compat j (canon D M (hi j)) := by
    intro j
    refine ⟨canon_valid D M (hi j), ?_, ?_⟩
    · intro k hk x hx1 hx2
      have hxhi : x < hi j k := lt_of_lt_of_le hx2 (hinv j k).2.1
      exact canon_eq_hi hk hx1 (lt_of_lt_of_le hxhi (hinv j k).2.2) hxhi
    · intro k hk x hx1 hx2
      exact canon_eq_lo hk (le_trans (hinv j k).1 (le_trans (hinv j k).2.1 hx1)) hx2 hx1
  have hagree : ∀ i < r, ∀ g₁ g₂, Compat (i + 1) g₁ → Compat (i + 1) g₂ →
      ∀ x ∈ S i, g₁ x = g₂ x := by
    intro i hi_lt g₁ g₂ hg₁ hg₂ x hxS
    have hxn : x < D * M := Finset.mem_range.mp (hQ_sub i hi_lt (f i) (hvalid_f i) hxS)
    let k := x / M
    have hkD : k < D := (Nat.div_lt_iff_lt_mul hM).mpr hxn
    have hxk1 : k * M ≤ x := Nat.div_mul_le_self x M
    have hxk2 : x < (k + 1) * M := by
      have hlt : x < M * (k + 1) := Nat.lt_mul_div_succ x hM
      simpa [Nat.mul_comm] using hlt
    have hnot : ¬ (lo (i + 1) k ≤ x ∧ x < hi (i + 1) k) := (hstep_spec i k).2.2.2.1 x hxS
    by_cases hlt_lo : x < lo (i + 1) k
    · rw [hg₁.2.1 k hkD x hxk1 hlt_lo, hg₂.2.1 k hkD x hxk1 hlt_lo]
    · have hge_hi : hi (i + 1) k ≤ x := by omega
      rw [hg₁.2.2 k hkD x hge_hi hxk2, hg₂.2.2 k hkD x hge_hi hxk2]
  have hQ_eq_S : ∀ i < r, ∀ g, Compat i g → Q i g = S i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi_lt g hg
      apply hQ_det i hi_lt g (f i) hg.1 (hvalid_f i)
      intro i' hi' x hxQ
      have hQi' : Q i' g = S i' := ih i' hi' (lt_trans hi' hi_lt) g (hCompat_mono (le_of_lt hi') hg)
      rw [hQi'] at hxQ
      exact hagree i' (lt_trans hi' hi_lt) g (f i)
        (hCompat_mono (Nat.succ_le_of_lt hi') hg)
        (hCompat_mono (Nat.succ_le_of_lt hi') (hCompat_lo i))
        x hxQ
  -- Final function f_final := f r, compare against g_final := canon D M (hi r)
  let f_final := f r
  let g_final := canon D M (hi r)
  have hQ_final : ∀ i < r, Q i f_final = S i := fun i hi_lt =>
    hQ_eq_S i hi_lt f_final (hCompat_mono (le_of_lt hi_lt) (hCompat_lo r))
  have hfg_eq : ∀ x < n, f_final x = g_final x := by
    apply hQ_id f_final g_final (hvalid_f r) (canon_valid D M (hi r))
    intro i hi_lt x hxQ
    rw [hQ_final i hi_lt] at hxQ
    exact hagree i hi_lt f_final g_final
      (hCompat_mono (Nat.succ_le_of_lt hi_lt) (hCompat_lo r))
      (hCompat_mono (Nat.succ_le_of_lt hi_lt) (hCompat_hi r))
      x hxQ
  have hzero_len : ∀ k < D, hi r k = lo r k := by
    intro k hkD
    have hle := (hinv r k).2.1
    by_contra hne
    have hlt : lo r k < hi r k := lt_of_le_of_ne hle (Ne.symm hne)
    let x0 := lo r k
    have hx0_lo : k * M ≤ x0 := (hinv r k).1
    have hx0_hi : x0 < (k + 1) * M := lt_of_lt_of_le hlt (hinv r k).2.2
    have hx0_n : x0 < n := by
      have : (k + 1) * M ≤ D * M := Nat.mul_le_mul_right M (by omega)
      omega
    have hf0 : f_final x0 = D - k - 1 := canon_eq_lo hkD hx0_lo hx0_hi le_rfl
    have hg0 : g_final x0 = D - k := canon_eq_hi hkD hx0_lo hx0_hi hlt
    have heq0 := hfg_eq x0 hx0_n
    omega
  -- Per-block query counts and telescope
  let B : ℕ → ℕ → Finset ℕ := fun j k => (S j).filter (fun x => lo j k ≤ x ∧ x < hi j k)
  let q : ℕ → ℕ → ℕ := fun j k => (B j k).card
  have htelescope : ∀ k < D, ∀ j,
      (hi 0 k - lo 0 k) + 1 ≤
        (∏ i ∈ Finset.range j, (q i k + 1)) * ((hi j k - lo j k) + 1) := by
    intro k _ j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ]
      have hs := (hstep_spec j k).2.2.2.2
      calc
        (hi 0 k - lo 0 k) + 1
            ≤ (∏ i ∈ Finset.range j, (q i k + 1)) * ((hi j k - lo j k) + 1) := ih
        _ ≤ (∏ i ∈ Finset.range j, (q i k + 1)) *
              ((q j k + 1) * ((hi (j + 1) k - lo (j + 1) k) + 1)) :=
            Nat.mul_le_mul_left _ hs
        _ = (∏ i ∈ Finset.range j, (q i k + 1)) * (q j k + 1) *
              ((hi (j + 1) k - lo (j + 1) k) + 1) := by ring
  have hblock_bound : ∀ k < D, r * (b - 1) ≤ ∑ i ∈ Finset.range r, q i k := by
    intro k hkD
    have htel := htelescope k hkD r
    have h0len : hi 0 k - lo 0 k = b ^ r := by
      dsimp only [lo, hi, states, M]
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
    have hrlen : hi r k - lo r k = 0 := by
      rw [hzero_len k hkD, Nat.sub_self]
    rw [h0len, hrlen, zero_add, mul_one] at htel
    have hbr_le : b ^ r ≤ ∏ i ∈ Finset.range r, (q i k + 1) := by omega
    have hamgm := nat_am_gm r (fun i => q i k + 1)
    have hpow_le : (r * b) ^ r ≤ (∑ i ∈ Finset.range r, (q i k + 1)) ^ r := by
      calc
        (r * b) ^ r = r ^ r * b ^ r := Nat.mul_pow r b r
        _ ≤ r ^ r * ∏ i ∈ Finset.range r, (q i k + 1) := Nat.mul_le_mul_left _ hbr_le
        _ ≤ (∑ i ∈ Finset.range r, (q i k + 1)) ^ r := hamgm
    have hlin : r * b ≤ ∑ i ∈ Finset.range r, (q i k + 1) := by
      by_contra hlt
      push Not at hlt
      have hpow_lt : (∑ i ∈ Finset.range r, (q i k + 1)) ^ r < (r * b) ^ r :=
        Nat.pow_lt_pow_left hlt (Nat.ne_of_gt hr)
      omega
    have hsum_add : ∑ i ∈ Finset.range r, (q i k + 1) = (∑ i ∈ Finset.range r, q i k) + r := by
      simp [Finset.sum_add_distrib]
    have hrb : r * b = r * (b - 1) + r := by
      cases b with
      | zero => omega
      | succ b' =>
        simp only [Nat.add_sub_cancel]
        ring
    omega
  have hround_sum : ∀ i < r, ∑ k ∈ Finset.range D, q i k ≤ (S i).card := by
    intro i _
    have hdisj : Set.PairwiseDisjoint (Finset.range D : Set ℕ) (fun k => B i k) := by
      intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      have hi1 := hinv i k₁
      have hi2 := hinv i k₂
      have hdiv1 : x / M = k₁ := Nat.div_eq_of_lt_le (le_trans hi1.1 h1.1)
        (by simpa [Nat.succ_mul] using lt_of_lt_of_le h1.2 hi1.2.2)
      have hdiv2 : x / M = k₂ := Nat.div_eq_of_lt_le (le_trans hi2.1 h2.1)
        (by simpa [Nat.succ_mul] using lt_of_lt_of_le h2.2 hi2.2.2)
      exact hne (hdiv1.symm.trans hdiv2)
    have hcard_biUnion : ((Finset.range D).biUnion (B i)).card = ∑ k ∈ Finset.range D, q i k :=
      Finset.card_biUnion hdisj
    have hsub : (Finset.range D).biUnion (B i) ⊆ S i := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨k, _, hxk⟩
      exact (Finset.mem_filter.mp hxk).1
    rw [← hcard_biUnion]
    exact Finset.card_le_card hsub
  refine ⟨f_final, hvalid_f r, ?_⟩
  have h1 : D * r * (b - 1) ≤ ∑ k ∈ Finset.range D, ∑ i ∈ Finset.range r, q i k := by
    have hconst : ∑ _k ∈ Finset.range D, r * (b - 1) = D * (r * (b - 1)) := by
      simp
    calc
      D * r * (b - 1) = D * (r * (b - 1)) := by ring
      _ = ∑ _k ∈ Finset.range D, r * (b - 1) := hconst.symm
      _ ≤ ∑ k ∈ Finset.range D, ∑ i ∈ Finset.range r, q i k :=
          Finset.sum_le_sum fun k hk => hblock_bound k (Finset.mem_range.mp hk)
  have h2 : ∑ k ∈ Finset.range D, ∑ i ∈ Finset.range r, q i k =
      ∑ i ∈ Finset.range r, ∑ k ∈ Finset.range D, q i k := by
    have hcomm : ∀ m : ℕ, ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range r, q i k =
        ∑ i ∈ Finset.range r, ∑ k ∈ Finset.range m, q i k := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih]
    exact hcomm D
  have h3 : ∑ i ∈ Finset.range r, ∑ k ∈ Finset.range D, q i k ≤
      ∑ i ∈ Finset.range r, (Q i f_final).card := by
    apply Finset.sum_le_sum
    intro i hi
    have hi_lt : i < r := Finset.mem_range.mp hi
    rw [hQ_final i hi_lt]
    exact hround_sum i hi_lt
  exact le_trans h1 (by rw [h2]; exact h3)

end Hpt18mRoundBarrierAux

theorem Conjectures.Goldbach.Hpt18mRoundBarrier : (by
  classical
  exact
    ∀ (D b r : ℕ), 0 < D → 0 < b → 0 < r →
      let n := D * b^r
      let valid := fun f : ℕ → ℕ => Antitone f ∧ f 0 ≤ D
      ∀ Q : ℕ → (ℕ → ℕ) → Finset ℕ,
        (∀ j < r, ∀ f, valid f → Q j f ⊆ Finset.range n) →
        (∀ j < r, ∀ f g, valid f → valid g →
          (∀ i < j, ∀ x ∈ Q i f, f x = g x) → Q j f = Q j g) →
        (∀ f g, valid f → valid g → (∀ i < r, ∀ x ∈ Q i f, f x = g x) →
          ∀ x < n, f x = g x) →
        ∃ f, valid f ∧ D*r*(b-1) ≤ ∑ i ∈ Finset.range r, (Q i f).card) :=
  Hpt18mRoundBarrierAux.round_barrier_proof
