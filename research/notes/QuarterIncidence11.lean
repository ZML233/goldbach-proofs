import QuarterDyadic11

namespace QuarterFifth.Dyadic11
open Finset
noncomputable section

/-- Whole blocks at a fixed scale have indices in [lo,hi).
Keep only blocks whose sibling is not wholly contained. -/
def edge (lo hi : ℕ) : Finset ℕ :=
  (Ico lo hi).filter fun i => ¬ (lo ≤ 2*(i/2) ∧ 2*(i/2)+2 ≤ hi)

theorem edge_card (lo hi : ℕ) : (edge lo hi).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (card_le_two (a := lo) (b := hi-1))
  intro i hi'
  simp only [edge, mem_filter, mem_Ico] at hi'
  simp only [mem_insert, mem_singleton]
  omega

/-- Distinct large prime divisors suffice even when the cofactor has powers. -/
theorem parent_pool (v B h j : ℕ) (hv : 0 < v) (hb : 1 ≤ B) (cut : v < B^(h+1)) :
    (powersetCard j (v.primeFactors.filter fun p => B ≤ p)).card ≤ h.choose j := by
  let T := v.primeFactors.filter fun p => B ≤ p
  have hp : B^T.card ≤ ∏ p ∈ T, p := pow_card_le_prod T id B
    (fun _ hx => (mem_filter.mp hx).2)
  have hd : (∏ p ∈ T, p) ∣ v :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)) (Nat.prod_primeFactors_dvd v)
  have hc : T.card ≤ h := by
    by_contra! hn
    exact (not_le.mpr cut) ((Nat.pow_le_pow_right hb hn).trans (hp.trans (Nat.le_of_dvd hv hd)))
  rw [card_powersetCard]
  exact Nat.choose_le_choose j hc

variable {α : Type}
def incidence (T : ℕ → Finset α) (J : ℕ → α → Finset ℕ) (i v : ℕ) : ℂ :=
  ((T v).filter fun x => i ∈ J v x).card

theorem row_energy (I : Finset ℕ) (T : ℕ → Finset α) (J : ℕ → α → Finset ℕ)
    (v H K : ℕ) (ht : (T v).card ≤ H) (hj : ∀ x ∈ T v, (J v x).card ≤ K) :
    ∑ i ∈ I, ‖incidence T J i v‖ ^ 2 ≤ (K : ℝ) * H^2 := by
  let c := fun i => ((T v).filter fun x => i ∈ J v x).card
  have hsum : ∑ i ∈ I, c i ≤ H*K := by
    calc
      _ = ∑ i ∈ I, ∑ x ∈ T v, if i ∈ J v x then 1 else 0 := by simp [sum_boole, c]
      _ ≤ ∑ _x ∈ T v, K := by
        rw [sum_comm]
        apply sum_le_sum
        intro x hx
        rw [sum_boole, Nat.cast_id]
        exact le_trans (card_le_card (fun _ hi => (mem_filter.mp hi).2)) (hj x hx)
      _ ≤ H*K := by simpa using Nat.mul_le_mul_right K ht
  have hs : ∑ i ∈ I, (c i : ℝ) ≤ (H : ℝ)*K := by exact_mod_cast hsum
  calc
    _ ≤ ∑ i ∈ I, (H : ℝ)*c i := by
      apply sum_le_sum
      intro i _
      have hc : (c i : ℝ) ≤ H := by exact_mod_cast (card_filter_le (T v) (fun x => i ∈ J v x)).trans ht
      simp only [incidence, Complex.norm_natCast, sq]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by rw [← mul_sum]; nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg H)]

theorem incidence_energy (I : Finset ℕ) (T : ℕ → Finset α) (J : ℕ → α → Finset ℕ)
    (n k H K : ℕ) (ht : ∀ v ∈ Ico n (n+k), (T v).card ≤ H)
    (hj : ∀ v ∈ Ico n (n+k), ∀ x ∈ T v, (J v x).card ≤ K) :
    ∑ i ∈ I, energy n k (incidence T J i) ≤ (k : ℝ) * (K * (H : ℝ)^2) := by
  unfold energy
  rw [sum_comm]
  refine (sum_le_sum (fun v hv => row_energy I T J v H K (ht v hv) (hj v hv))).trans_eq ?_
  simp [Nat.card_Ico]

/-- The left factor selects at most one block per integer. -/
def leftRows (ok : ℕ → Bool) (s : ℕ) : Finset Unit := if ok s then {()} else ∅
def leftBlocks (w : ℕ) (s : ℕ) (_ : Unit) : Finset ℕ := {s/w}

abbrev Parents := ℕ → Finset (Finset ℕ)
abbrev Endpoint := ℕ → Finset ℕ → ℕ

/-- L and U describe the half-open interval of admissible integers. -/
def rightBlocks (w : ℕ) (L U : Endpoint) (v : ℕ) (p : Finset ℕ) :=
  edge ((L v p + w - 1)/w) (U v p / w)

theorem interval_scale (I : Finset ℕ) (m l n k D w B h j : ℕ)
    (ok : ℕ → Bool) (T : Parents) (L U : Endpoint)
    (hd : 0 < D) (_hw : 0 < w) (hb : 1 ≤ B) (hn : 0 < n)
    (cut : n+k ≤ B^(h+1))
    (ht : ∀ v ∈ Ico n (n+k), T v ⊆ powersetCard j (v.primeFactors.filter fun p => B ≤ p)) :
    ∑ i ∈ I, block m l n k D (incidence (leftRows ok) (leftBlocks w) i)
      (incidence T (rightBlocks w L U) i) ≤
    1 / (D : ℝ) * (Real.sqrt l + 2*D) * (Real.sqrt k + 2*D) *
      (Real.sqrt l * Real.sqrt ((k : ℝ) * (2 * (h.choose j : ℝ)^2))) := by
  have ha := incidence_energy I (leftRows ok) (leftBlocks w) m l 1 1
    (by intro s _; unfold leftRows; split <;> simp)
    (by intros; simp [leftBlocks])
  have hT : ∀ v ∈ Ico n (n+k), (T v).card ≤ h.choose j := by
    intro v hv
    obtain ⟨hl,hu⟩ := mem_Ico.mp hv
    exact (card_le_card (ht v hv)).trans (parent_pool v B h j (hn.trans_le hl) hb (hu.trans_le cut))
  have hb' := incidence_energy I T (rightBlocks w L U) n k (h.choose j) 2 hT
    (by intros; apply edge_card)
  simp only [Nat.cast_one, one_pow, mul_one, Nat.cast_ofNat] at ha hb'
  exact scale I m l n k D _ _ hd _ _ ha hb'

/-- v < B^16 in the strip s >= N^(3/50), v*s < N. -/
theorem strip_cut {v s N B : ℕ} (h : v*s < N) (hs : N^3 ≤ s^50)
    (hb : N^3 ≤ B^50) :
    v < B^16 := by
  by_contra! he
  have hn : 1 ≤ N := by omega
  have h1 : N^50 ≤ (B^16*s)^50 := by
    rw [mul_pow, ← pow_mul, mul_comm 16 50, pow_mul]
    calc
      _ ≤ N^51 := Nat.pow_le_pow_right hn (by decide)
      _ = (N^3)^16 * N^3 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hb _) hs
  exact (not_le.mpr (Nat.pow_lt_pow_left ((Nat.mul_le_mul_right s he).trans_lt h)
    (by decide : 50 ≠ 0))) h1

theorem strip_energy_constant : 2 * (Nat.choose 15 2)^2 = 22050 := by decide

#print axioms strip_cut
#print axioms interval_scale
theorem strip_scale (I : Finset ℕ) (m l k D w B N : ℕ)
    (ok : ℕ → Bool) (T : Parents) (L U : Endpoint)
    (hd : 0 < D) (hw : 0 < w) (hb : N^3 ≤ B^50) (hn : 0 < N)
    (hv : ∃ s : ℕ, k*s < N ∧ N^3 ≤ s^50)
    (ht : ∀ v ∈ Ico 1 (1+k), T v ⊆ powersetCard 2 (v.primeFactors.filter fun p => B ≤ p)) :
    ∑ i ∈ I, block m l 1 k D (incidence (leftRows ok) (leftBlocks w) i)
      (incidence T (rightBlocks w L U) i) ≤
    1 / (D : ℝ) * (Real.sqrt l + 2*D) * (Real.sqrt k + 2*D) *
      (Real.sqrt l * Real.sqrt ((k : ℝ) * 22050)) := by
  obtain ⟨s, hs, hs'⟩ := hv
  have hB : 1 ≤ B := by
    by_contra! h
    have hz : B = 0 := by omega
    rw [hz, zero_pow (by decide : 50 ≠ 0)] at hb
    exact (not_le.mpr (pow_pos hn 3)) hb
  have hc : 1+k ≤ B^(15+1) := by
    rw [add_comm]
    exact strip_cut hs hs' hb
  have h := interval_scale I m l 1 k D w B 15 2 ok T L U hd hw hB (by decide) hc ht
  rw [show Nat.choose 15 2 = 105 by decide] at h
  norm_num at h ⊢
  exact h

#print axioms strip_scale
end
end QuarterFifth.Dyadic11
