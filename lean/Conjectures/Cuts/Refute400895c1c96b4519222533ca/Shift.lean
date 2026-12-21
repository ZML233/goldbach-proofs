import Conjectures.Cuts.Refute400895c1c96b4519222533ca.SelectInput

/- Following the selection of logarithmic cells in OpenAI,
   The additive indecomposability of the primes, §§6–9.
   The center estimates and prior inequalities are the OAI.Ostmann public results. -/
namespace E432
open Filter OAI.Ostmann

def ShiftBroad (A : Set ℕ) : Prop :=
  ∀ᶠ L : ℝ in atTop,
    ∀ Y : ℝ, Real.exp ((4 / 100 : ℝ) * L) ≤ Y → Y ≤ Real.exp L →
    ∀ hi : ℕ, (hi : ℝ) = Real.exp Y →
    ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
    let Q := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
      (Real.exp ((6 / 1000 : ℝ) * L)) \ D
    ∀ P : Finset ℕ, Q ⊆ P →
    (1 / 2 : ℝ) ≤ ∑ p : P,
      if (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A 0 p) ∧
          residueDensity (tailDensityMask A 0 p) ≤ 2 / 3
      then primeSubsetPrior P Q p else 0

def ShiftCells (A B : Set ℕ) (a C : ℝ) : Prop :=
  ∃ H : ℝ, ∀ᶠ L : ℝ in atTop,
    ∀ hi : ℕ, (hi : ℝ) = Real.exp L →
    ∀ target : ℝ, H ≤ target →
    target + 64 * tailDefectBudget a C L + 2 ≤ Real.log (tailCollisionCutoff L : ℝ) →
    ∃ j : ℕ, target ≤ j ∧ (j : ℝ) ≤ target + 64 * tailDefectBudget a C L + 1 ∧
      1 / (4 * ((j : ℝ) + 1)) ≤
        ∑ p ∈ primeLogCellSet 1 0 j ((j : ℝ) + 1) \
          tailCellExceptionalPrimes A B 0 (summandTailCutoff L) hi (tailCollisionCutoff L),
          (p : ℝ)⁻¹ ∧
      (∀ p ∈ primeLogCellSet 1 0 j ((j : ℝ) + 1) \
          tailCellExceptionalPrimes A B 0 (summandTailCutoff L) hi (tailCollisionCutoff L),
        (p : ℝ) / 3 ≤ (tailSupport A 0 p).card ∧
          ((tailSupport A 0 p).card : ℝ) ≤ 2 * p / 3)

def ShiftPool (A : Set ℕ) (cutoff : ℕ) (ε : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
    ∃ Q : Finset ℕ,
      Q ⊆ primeLogCellSet 1 0 (Real.exp ((4 / 10000 : ℝ) * L))
        (Real.exp ((6 / 10000 : ℝ) * L)) \ D ∧
      L / 320000 ≤ ∑ p ∈ Q, (p : ℝ)⁻¹ ∧
      ∀ p ∈ Q, cutoff ≤ p ∧
        (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A 0 p) ∧
        residueDensity (tailDensityMask A 0 p) ≤ 2 / 3 ∧
        tailCharacterBias A 0 p ≤ ε / 2

private lemma shift_summand {A A' : Set ℕ} {hi : ℕ} (h : ∀ n ≤ hi, n ∈ A ↔ n ∈ A')
    (lo : ℕ) : summandTail A lo hi = summandTail A' lo hi := by
  classical
  ext n
  simp only [summandTail, Finset.mem_filter, Finset.mem_Ioc]
  exact and_congr_right fun hn => h n hn.2

private lemma shift_exc {A B A' B' : Set ℕ} {hi Q N' : ℕ}
    (hs : ∀ p ∈ Nat.primesLE Q, tailSupport A 0 p = tailSupport A' N' p)
    (ha : ∀ n ≤ hi, n ∈ A ↔ n ∈ A') (hb : ∀ n ≤ hi, n ∈ B ↔ n ∈ B')
    (lo : ℕ) :
    tailCellExceptionalPrimes A B 0 lo hi Q =
      tailCellExceptionalPrimes A' B' N' lo hi Q := by
  unfold tailCellExceptionalPrimes collisionExceptionalPrimes
  rw [shift_summand ha lo, shift_summand hb lo]
  apply Finset.filter_congr
  intro p hp
  simp only [hs p hp]

private lemma shift_cells_window {A B : Set ℕ} {a C : ℝ} (hc : ShiftCells A B a C) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ,
      Real.exp ((4 / 100 : ℝ) * L) ≤ Y → Y ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp Y →
      ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      ∀ (A' B' : Set ℕ) (N' : ℕ),
      (∀ p ∈ Nat.primesLE (tailCollisionCutoff Y), tailSupport A 0 p = tailSupport A' N' p) →
      (∀ n ≤ hi, n ∈ A ↔ n ∈ A') → (∀ n ≤ hi, n ∈ B ↔ n ∈ B') →
      ∀ target : ℝ, Real.exp ((1 / 100 : ℝ) * L) ≤ target →
        target ≤ Real.exp ((105 / 10000 : ℝ) * L) →
        ∃ j, SelectedSmallTailCell A' B' N' a C L Y hi D target j := by
  obtain ⟨H, hH⟩ := hc
  obtain ⟨Y₀, h₀⟩ := eventually_atTop.1 hH
  have ht : Tendsto (fun L : ℝ => Real.exp ((4 / 100 : ℝ) * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4/100))
  filter_upwards [ht.eventually (eventually_ge_atTop Y₀), eventual_tail_cell_window a C H,
    eventual_selected_cell_upper a C, selected_cell_after_finite_deletion,
    eventually_ge_atTop (0:ℝ)] with L hY₀ hw hu hd hL
  intro Y hYl hYu hi hhi D hD A' B' N' hs ha hb t ht₀ ht₁
  have ht₂ : t ≤ Real.exp ((11/1000:ℝ)*L) :=
    ht₁.trans (Real.exp_le_exp.mpr (by linarith only [hL]))
  obtain ⟨htH, htc, htE⟩ := hw Y t hYl hYu ht₀ ht₂
  obtain ⟨j, hj₁, hj₂, hm, hg⟩ :=
    h₀ Y (hY₀.trans hYl) hi hhi t htH htc
  have hj₃ : (j : ℝ) + 1 ≤ Real.exp ((11 / 1000 : ℝ) * L) := by
    linarith only [hj₂, hu Y t ((Real.exp_pos _).trans_le hYl) hYu ht₁]
  have hj₀ : Real.exp ((39 / 10000 : ℝ) * L) ≤ (j : ℝ) :=
    le_trans (Real.exp_le_exp.mpr (by linarith only [hL])) (ht₀.trans hj₁)
  let Q := primeLogCellSet 1 0 (j:ℝ) (j+1) \
    tailCellExceptionalPrimes A B 0 (summandTailCutoff Y) hi (tailCollisionCutoff Y)
  have hQ : Q ⊆ primeLogCellSet 1 0 (j:ℝ) (j+1) := Finset.sdiff_subset
  obtain ⟨hl, hp, hi'⟩ := hd j Q D hj₀ (hj₂.trans htE) hQ hm hD
  refine ⟨j, hj₁, hj₂, hj₃, ?_⟩
  have heq : selectedTailCellPrimes A' B' N' Y hi D j = Q \ D := by
    unfold selectedTailCellPrimes Q
    rw [shift_exc hs ha hb]
  rw [heq]
  refine ⟨hl, hp, hi', ?_⟩
  intro p hmem
  have hq : p ∈ Q := (Finset.mem_sdiff.mp hmem).1
  obtain ⟨hp', _, hlp, hup⟩ := mem_primeLogCellSet_iff.mp (hQ hq)
  have hpp : 0 < (p : ℝ) := by exact_mod_cast hp'.pos
  have hcutpos : 0 < (tailCollisionCutoff Y : ℝ) := by
    by_contra! hn
    have he : (tailCollisionCutoff Y : ℝ) = 0 := le_antisymm hn (by positivity)
    rw [he, Real.log_zero] at htc
    linarith only [htc, hj₂, Nat.cast_nonneg (α := ℝ) j]
  have hcp : p ∈ Nat.primesLE (tailCollisionCutoff Y) := by
    have hlog : Real.log p ≤ Real.log (tailCollisionCutoff Y : ℝ) := by
      linarith only [hup, hj₂, htc]
    exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast (Real.log_le_log_iff hpp hcutpos).mp hlog, hp'⟩
  refine ⟨hp', (Real.lt_log_iff_exp_lt hpp).mp hlp, (Real.log_le_iff_le_exp hpp).mp hup, ?_⟩
  rw [← hs p hcp]
  exact hg p hq

private lemma shift_targets_length (J : ℝ) (u : List ℝ) :
    (movingCompensationTargets J u).length = u.length := by
  induction u with
  | nil => simp [movingCompensationTargets]
  | cons x xs ih => simp [movingCompensationTargets, ih]

private lemma shift_forall_targets {R : ℕ → ℝ → Prop} {l : List ℝ}
    (h : ∀ w ∈ l, ∃ j, R j w) : ∃ cs : List ℕ, List.Forall₂ R cs l := by
  induction l with
  | nil => exact ⟨[], .nil⟩
  | cons w l ih =>
    obtain ⟨j, hj⟩ := h w List.mem_cons_self
    obtain ⟨cs, hcs⟩ := ih fun u hu => h u (List.mem_cons_of_mem w hu)
    exact ⟨j :: cs, .cons hj hcs⟩

private lemma shift_cells_select {A B : Set ℕ} {a C : ℝ} (hc : ShiftCells A B a C)
    (k : ℕ) (hk : 2 ≤ k) (Bs BD Bz : ℝ) (hBs : 0 ≤ Bs) (hBD : 0 ≤ BD) (hBz : 0 ≤ Bz) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp ((4 / 100 : ℝ) * L) ≤ Y → Y ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp Y →
      ∀ lo G : ℝ,
      2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ Y →
      Y ≤ 2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) + 1 →
      lo - 2 ≤ G → G ≤ lo - 2 + 12 * Real.exp ((1 / 100 : ℝ) * L) →
      ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      ∀ (A' B' : Set ℕ) (N' : ℕ),
      (∀ p ∈ Nat.primesLE (tailCollisionCutoff Y), tailSupport A 0 p = tailSupport A' N' p) →
      (∀ n ≤ hi, n ∈ A ↔ n ∈ A') → (∀ n ≤ hi, n ∈ B ↔ n ∈ B') →
      ∀ cb cd : ℤ,
      cb ∈ Finset.Icc (0 : ℤ)
        ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 1000 : ℝ) * L)⌉₊ →
      cd ∈ Finset.Icc (0 : ℤ)
        ⌈(spectatorBulkCount k L / 2 : ℕ) * Real.exp ((6 / 10000 : ℝ) * L)⌉₊ →
      let J := movingProtectedTarget k Y G cd (movingInitialGapTotal k Bs BD Bz L)
      ∃ top : ℕ, ∃ centers : List ℕ,
        SelectedSmallTailCell A' B' N' a C L Y hi D ((J - 2 * cb) / 6) top ∧
        List.Forall₂ (fun j w => SelectedSmallTailCell A' B' N' a C L Y hi D (w / 4) j)
          centers (movingCompensationTargets J (movingCompensationGaps k BD Bz L)) ∧
        centers.length = k := by
  filter_upwards [shift_cells_window hc, eventual_initial_protected_target k hk Bs BD Bz
    hBs hBD hBz, eventual_protected_cell_target_range,
    eventual_prescribed_compensation_range k (by omega) BD Bz hBD hBz] with L hcell hj ht hr
  intro Y hY₁ hY₂ hi hhi lo G hy₁ hy₂ hg₁ hg₂ D hD A' B' N' hs ha hb cb cd hcb hcd J
  have pick := hcell Y hY₁ hY₂ hi hhi D hD A' B' N' hs ha hb
  obtain ⟨hJ₁, hJ₂, h0, h1⟩ := hj cb cd hcb hcd lo G Y hy₁ hy₂ hg₁ hg₂
  obtain ⟨htl, htu⟩ := ht J (2*cb) hJ₁ hJ₂ h0 h1
  obtain ⟨top, htop⟩ := pick _ htl htu
  have hrange := hr J hJ₁ hJ₂
  obtain ⟨cs, hcs⟩ := shift_forall_targets
    (R := fun j w => SelectedSmallTailCell A' B' N' a C L Y hi D (w/4) j)
    (l := movingCompensationTargets J (movingCompensationGaps k BD Bz L))
    (fun w hw => pick _ (hrange w hw).1 (hrange w hw).2)
  refine ⟨top, cs, htop, hcs, hcs.length_eq.trans ?_⟩
  rw [shift_targets_length, movingCompensationGaps, List.length_ofFn]


private lemma shift_bulk_lower (k : ℕ) (hk : 2 ≤ k) (L : ℝ) (hL : 1 ≤ L) :
    L ≤ (spectatorBulkCount k L : ℝ) := by
  have h : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have h' : 16 ≤ (k:ℝ)^4 :=
    (show (16 : ℝ) = 2^4 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) h 4)
  linarith only [mul_le_mul_of_nonneg_right h' (by linarith only [hL] : 0 ≤ L), hL,
    spectatorBulkCount_lower k L]

private lemma shift_prior_bound {P Q : Finset ℕ} {L : ℝ} (hL : 0 < L)
    (hQP : Q ⊆ P) (hq : L / 320000 ≤ ∑ p ∈ Q, (p : ℝ)⁻¹) :
    (∑ p : P, primeSubsetPrior P Q p) = 1 ∧
      ∀ p : P, (p : ℝ) * primeSubsetPrior P Q p ≤ (L / 320000)⁻¹ := by
  have hpos : 0 < L / 320000 := by positivity
  refine ⟨primeSubsetPrior_mass P Q hQP (hpos.trans_le hq).ne', ?_⟩
  intro p
  exact (prime_mul_primeSubsetPrior_le P Q p).trans (inv_anti₀ hpos hq)

private lemma shift_good_prior {P Q : Finset ℕ} {A : Set ℕ} {N : ℕ}
    (hmass : (∑ p : P, primeSubsetPrior P Q p) = 1)
    (hgood : ∀ p ∈ Q, (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
      residueDensity (tailDensityMask A N p) ≤ 2 / 3) :
    (1 / 2 : ℝ) ≤ ∑ p : P, if (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
      residueDensity (tailDensityMask A N p) ≤ 2 / 3 then primeSubsetPrior P Q p else 0 := by
  refine le_trans (by norm_num : (1 / 2 : ℝ) ≤ 1) (le_of_eq ?_)
  refine hmass.symm.trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : primeSubsetPrior P Q p = 0
  · simp only [hp, ite_self]
  · exact (ite_eq_left (hgood p (primeSubsetPrior_support P Q p hp))).symm

private lemma shift_prior_center {P Q : Finset ℕ} {L α β : ℝ} {A : Set ℕ} {N m : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hm : L ≤ (m : ℝ)) (hL : 1 ≤ L)
    (hβ : β ≤ 1)
    (hQ : Q ⊆ primeLogCellSet 1 0 (Real.exp (α * L)) (Real.exp (β * L)))
    (hgood : (1 / 2 : ℝ) ≤ ∑ p : P, if (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
      residueDensity (tailDensityMask A N p) ≤ 2 / 3 then primeSubsetPrior P Q p else 0) :
    ∃ c ∈ Finset.Icc (0 : ℤ) ⌈(m / 2 : ℕ) * Real.exp (β * L)⌉₊,
      Real.exp (-(Real.log 2 + 2) * m) ≤
        ∑ x ∈ balancedTupleSet (m / 2) (fun _ (p : P) =>
          (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
          residueDensity (tailDensityMask A N p) ≤ 2 / 3),
          productPrior (fun _ => primeSubsetPrior P Q) x *
            initialLogSumWeight (fun p : P => (p : ℕ)) c x := by
  have hm₁ : 1 ≤ m := by exact_mod_cast hL.trans hm
  have hm₂ : β * L ≤ m := (mul_le_of_le_one_left (by linarith only [hL]) hβ).trans hm
  refine exists_supported_prime_log_sum_center P hP (m / 2) m (β * L)
    (fun _ => primeSubsetPrior P Q) (fun _ (p : P) =>
      (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
      residueDensity (tailDensityMask A N p) ≤ 2 / 3)
    hm₁ (Nat.div_le_self _ _) hm₂ ?_ ?_
  · intro _ p hp
    exact (mem_primeLogCellSet_iff.mp (hQ (primeSubsetPrior_support P Q p hp))).2.2.2
  · intro _
    refine hgood.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A N p) ∧
      residueDensity (tailDensityMask A N p) ≤ 2 / 3
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]

private lemma shift_bias_eq {A A' : Set ℕ} {N' p : ℕ}
    (hs : tailSupport A 0 p = tailSupport A' N' p) :
    tailCharacterBias A 0 p = tailCharacterBias A' N' p := by
  simp only [tailCharacterBias, higherCharacterBias,
    translatedResidueCharacterMean, hs]

theorem shift_nonGiantWitness {A B : Set ℕ} {a C : ℝ} (hM : MertensEstimate C)
    (hB : ShiftBroad A) (hc : ShiftCells A B a C)
    (k : ℕ) (hk : 2 ≤ k) (Bs BD Bz : ℝ) (hBs : 0 ≤ Bs) (hBD : 0 ≤ BD) (hBz : 0 ≤ Bz)
    (cutoff : ℕ) (ε : ℝ) (hpool : ShiftPool A cutoff ε) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ,
      Real.exp ((4 / 100 : ℝ) * L) ≤ Y → Y ≤ Real.exp L →
      ∀ hi : ℕ, (hi : ℝ) = Real.exp Y →
      ∀ (lo : ℝ) (G : ℤ),
      2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) ≤ Y →
      Y ≤ 2 * lo + 2 ^ (k + 1) * (12 * Real.exp ((1 / 100 : ℝ) * L)) + 1 →
      lo - 2 ≤ G → (G : ℝ) ≤ lo - 2 + 12 * Real.exp ((1 / 100 : ℝ) * L) →
      ∀ D : Finset ℕ, (D.card : ℝ) ≤ Real.exp L →
      ∀ (A' B' : Set ℕ) (N' : ℕ),
      (∀ p ∈ Nat.primesLE (tailCollisionCutoff Y), tailDensityMask A 0 p = tailDensityMask A' N' p) →
      (∀ p ∈ Nat.primesLE (tailCollisionCutoff Y), tailSupport A 0 p = tailSupport A' N' p) →
      (∀ n ≤ hi, n ∈ A ↔ n ∈ A') → (∀ n ≤ hi, n ∈ B ↔ n ∈ B') →
      NonGiantWitness A' B' N' a C k Bs BD Bz cutoff ε L Y hi G D := by
  unfold ShiftBroad at hB
  unfold ShiftPool at hpool
  filter_upwards [shift_cells_select hc k hk Bs BD Bz hBs hBD hBz,
    hB, hpool, whole_shell_retained_linear_mass hM 1 (by norm_num),
    eventual_initial_regular_prime_range, eventually_ge_atTop (1 : ℝ)] with
    L hselect hb₀ hpool₀ hmass₀ hr hL
  intro Y hY₁ hY₂ hi hhi lo G hy₁ hy₂ hg₁ hg₂ D hD A' B' N' hmask hs hA' hB'
  let P := Nat.primesLE (tailCollisionCutoff Y)
  let Qb := primeLogCellSet 1 0 (Real.exp ((4 / 1000 : ℝ) * L))
      (Real.exp ((6 / 1000 : ℝ) * L)) \ D
  let m := spectatorBulkCount k L
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => Nat.prime_of_mem_primesLE hp
  have hreg : initialRegularPrimeRange L ⊆ P := hr Y hY₁ hY₂
  have hbP : Qb ⊆ P :=
    (initial_broad_cell_subset L (4/1000) (6/1000) hpos.le (by norm_num) D).trans hreg
  have hmb : L / 320000 ≤ ∑ p ∈ Qb, (p : ℝ)⁻¹ := by
    have hml := hmass₀ D (by simpa only [one_mul] using hD)
    exact le_trans (by linarith only [hL] : L / 320000 ≤ L / 16000) hml
  obtain ⟨Qd, hd, hmd, hcut⟩ := hpool₀ D hD
  have hdP : Qd ⊆ P := hd.trans
    ((initial_broad_cell_subset L (4/10000) (6/10000) hpos.le (by norm_num) D).trans hreg)
  obtain ⟨hb₁, hpB⟩ := shift_prior_bound hpos hbP hmb
  obtain ⟨hd₁, hpD⟩ := shift_prior_bound hpos hdP hmd
  have hm : L ≤ (m : ℝ) := shift_bulk_lower k hk L hL
  have hgoodB : (1 / 2 : ℝ) ≤ ∑ p : P, if
        (1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A' N' p) ∧
        residueDensity (tailDensityMask A' N' p) ≤ 2 / 3
        then primeSubsetPrior P Qb p else 0 := by
    refine (hb₀ Y hY₁ hY₂ hi hhi D hD P hbP).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hmask p p.property]
  have hcut' : ∀ p ∈ Qd, cutoff ≤ p ∧
      ((1 / 3 : ℝ) ≤ residueDensity (tailDensityMask A' N' p) ∧
        residueDensity (tailDensityMask A' N' p) ≤ 2 / 3) ∧
      tailCharacterBias A' N' p ≤ ε / 2 := by
    intro p hp
    obtain ⟨hc₀, hc₁, hc₂, hc₃⟩ := hcut p hp
    have hm₀ := hmask p (hdP hp)
    rw [← hm₀, ← shift_bias_eq (hs p (hdP hp))]
    exact ⟨hc₀, ⟨hc₁, hc₂⟩, hc₃⟩
  have hgoodD := shift_good_prior hd₁ (A := A') (N := N') (fun p hp => (hcut' p hp).2.1)
  obtain ⟨cb, hcb, hwB⟩ := shift_prior_center hP hm hL (by norm_num : (6/1000:ℝ) ≤ 1)
    (α := 4/1000) (Q := Qb) Finset.sdiff_subset hgoodB
  obtain ⟨cd, hcd, hwD⟩ := shift_prior_center hP hm hL (by norm_num : (6/10000:ℝ) ≤ 1)
    (α := 4/10000) (Q := Qd) (hd.trans Finset.sdiff_subset) hgoodD
  obtain ⟨top, cs, htop, hcs, hlen⟩ :=
    hselect Y hY₁ hY₂ hi hhi lo G hy₁ hy₂ hg₁ hg₂ D hD A' B' N' hs hA' hB' cb cd hcb hcd
  refine ⟨Qd, cb, cd, top, cs, hd, hmd, hcut', hcb, hcd, htop, hcs, hlen, hb₁, hd₁,
    fun p => ⟨hpB p, hpD p⟩, ?_⟩
  exact initial_selected_cells_balanced_mass htop hcs P hreg (m / 2) (m / 2) m Qb Qd cb cd hwB hwD

end E432
