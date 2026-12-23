import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.LiftCost
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Box

section
open scoped Classical Polynomial
open Polynomial Filter

namespace FruitG1Affine.Reduction

lemma Region.bounds {q : ℕ} {u v : ℝ} (hr : Region q u v) :
    1/3 ≤ u ∧ u ≤ 3/7 ∧ u ≤ v ∧ v ≤ 7/15 := by
  obtain ⟨h1, h2, _, h3, _⟩ := hr
  exact ⟨h1, by linarith, h2, by linarith⟩

lemma Region.five {u v : ℝ} (hr : Region 625 u v) : u ≤ 2/5 := by
  have h5 : 1 ≤ 5*v-3*u := by simpa [Region] using hr.2.2.2.2
  linarith [hr.2.2.2.1]

lemma lift_length {τ θ v : ℝ} {n N m : ℕ}
    (hθ : 0 < θ) (hτ : 16*θ ≤ τ) (hn : 1 ≤ θ*n)
    (hN : 0 < N) (hNn : n ≤ 2*N) (hm : m ≤ N)
    (hv : 0 ≤ v) (hlo : -(τ/4)*(n:ℝ) ≤ (1-v)*N-m) :
    ∃ j : ℕ, (j = 0 ∨ 4*θ*n ≤ (j:ℝ)) ∧ m+j ≤ N ∧
      |1-((m+j:ℕ):ℝ)/N-v| ≤ τ := by
  let x := (1-v)*N-m
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hNnr : (n:ℝ) ≤ 2*N := by exact_mod_cast hNn
  have ht : 0 ≤ τ := by linarith
  have ht' := mul_le_mul_of_nonneg_left hNnr ht
  have ht'' := mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg n)
  have hh (j : ℕ) (hj : |x-j| ≤ τ*N) : |1-((m+j:ℕ):ℝ)/N-v| ≤ τ := by
    rw [show 1-((m+j:ℕ):ℝ)/N-v = (x-j)/N by
      dsimp only [x]
      push_cast
      field_simp
      <;> ring]
    rw [abs_div, abs_of_pos hNr]
    exact (div_le_iff₀ hNr).mpr hj
  by_cases hx : x ≤ 5*θ*n
  · refine ⟨0, Or.inl rfl, hm, hh _ ?_⟩
    change -(τ/4)*(n:ℝ) ≤ x at hlo
    rw [Nat.cast_zero, sub_zero]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hx0 : 0 ≤ x := by linarith
  have hle := Nat.floor_le hx0
  have hlt := Nat.lt_floor_add_one x
  refine ⟨⌊x⌋₊, Or.inr (by linarith), ?_, hh _ (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
  have hvN := mul_nonneg hv hNr.le
  dsimp only [x] at hle
  exact_mod_cast (show (m:ℝ)+⌊x⌋₊ ≤ N by linarith)

set_option maxHeartbeats 1500000 in
lemma perturbed_room {q : ℕ} {τ ρ θ a b l e u v : ℝ}
    (hθ : 0 < θ) (hθs : θ ≤ 1/1000) (ht : 64*θ ≤ τ)
    (hb : b ≤ 19/40) (hl : 37/100 ≤ l) (he : e ≤ 19/40)
    (hr : Region q u v)
    (hρ : ρ ≤ 1/10) (hrτ : 2*θ ≤ τ-ρ)
    (ha₀ : u-τ/8 ≤ a) (hb₀ : b ≤ u+ρ) (hl₀ : v ≤ l+τ/8)
    {n d₁ d₂ N d m : ℕ} (hn : 1 ≤ θ*(n:ℝ))
    (h₁ : (d₁:ℝ)/n ∈ Set.Ico l e) (h₂ : (d₂:ℝ)/n ∈ Set.Ico a b)
    (hN : N ≤ n) (hN' : (n:ℝ) ≤ N + θ*n)
    (hd : d ≤ d₂) (hd' : (d₂:ℝ) ≤ d + θ*n)
    (hm : n-d₁ ≤ m) (hm' : (m:ℝ) ≤ ((n-d₁:ℕ):ℝ) + θ*n) :
    LiftRoom q τ θ n N m d := by
  have hn0 : 0 < (n:ℝ) := pos_of_mul_pos_right (by linarith : 0 < θ*(n:ℝ)) hθ.le
  have hθn := mul_le_mul_of_nonneg_right hθs hn0.le
  have htn := mul_le_mul_of_nonneg_right ht hn0.le
  have hd₁ := (div_lt_iff₀ hn0).mp h₁.2
  have hd₂ := (div_lt_iff₀ hn0).mp h₂.2
  have hdn : d₁ ≤ n := by exact_mod_cast (show (d₁:ℝ) ≤ n by
    linarith [mul_le_mul_of_nonneg_right he hn0.le])
  rw [Nat.cast_sub hdn] at hm'
  have hm₀ : (n:ℝ)-d₁ ≤ m := by rw [← Nat.cast_sub hdn]; exact_mod_cast hm
  have hd₀ : (d:ℝ) ≤ d₂ := by exact_mod_cast hd
  have hN₀ : (N:ℝ) ≤ n := by exact_mod_cast hN
  have hdU := mul_le_mul_of_nonneg_right hb hn0.le
  have heU := mul_le_mul_of_nonneg_right he hn0.le
  have hlL := mul_le_mul_of_nonneg_right hl hn0.le
  have hdl := (le_div_iff₀ hn0).mp h₁.1
  have hda := (le_div_iff₀ hn0).mp h₂.1
  have hNpos : 0 < (N:ℝ) := by linarith
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hN2 : n ≤ 2*N := by exact_mod_cast (show (n:ℝ) ≤ 2*N by linarith)
  have hmN : m ≤ N := by exact_mod_cast (show (m:ℝ) ≤ N by linarith)
  have hdm : d < m := by exact_mod_cast (show (d:ℝ) < m by linarith)
  have hm2 : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ m by linarith)
  have h2 : 2*d ≤ N := by exact_mod_cast (show 2*(d:ℝ) ≤ N by linarith)
  obtain ⟨hu0, hu, huv, hv⟩ := hr.bounds
  have hv0 : 0 ≤ v := by linarith
  have hvL := mul_le_mul_of_nonneg_right hl₀ hn0.le
  have hlower : -(τ/4)*(n:ℝ) ≤ (1-v)*N-m := by
    linarith [mul_le_mul_of_nonneg_left hN₀ hv0]
  obtain ⟨j, hj, hmj, hvj⟩ := lift_length hθ (by linarith : 16*θ ≤ τ)
    hn hN0 hN2 hmN hv0 hlower
  refine ⟨h2, j, hj, hN0, hN, hN2, by omega, hmj, by omega, u, v, hr, ?_, hvj⟩
  have htN := mul_le_mul_of_nonneg_left
    (show (n:ℝ) ≤ 2*N by linarith) (show 0 ≤ τ by linarith)
  have hud := mul_le_mul_of_nonneg_right (show u+ρ ≤ 1 by linarith) (sub_nonneg.mpr hN₀)
  have htt := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ 2*N by linarith)
    (show 0 ≤ τ-ρ by linarith)
  have hrr := mul_le_mul_of_nonneg_right hrτ hn0.le
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hNpos, div_le_iff₀ hNpos]
  constructor
  · linarith [mul_le_mul_of_nonneg_right ha₀ hn0.le,
      mul_le_mul_of_nonneg_left hN₀ (show 0 ≤ u by linarith)]
  · linarith [mul_le_mul_of_nonneg_right hb₀ hn0.le]

theorem ready_at (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {τ ρ δ a b l e u v : ℝ} (ht : 0 < τ) (hdlt : 0 < δ) (hρ : ρ ≤ 1/10) (hrτ : ρ < τ)
    (hb : b ≤ 19/40) (hl : 37/100 ≤ l) (he : e ≤ 19/40)
    (hr : Region (Fintype.card F) u v)
    (ha₀ : u-τ/8 ≤ a) (hb₀ : b ≤ u+ρ) (hl₀ : v ≤ l+τ/8) :
    Ready F τ δ a b l e := by
  let θ := min (1/1000) (min (δ/2) (min (τ/64) ((τ-ρ)/2)))
  have hθ : 0 < θ := by
    have := sub_pos.mpr hrτ
    unfold θ
    positivity
  have hlower : θ ≤ min (δ/2) (min (τ/64) ((τ-ρ)/2)) := min_le_right _ _
  have hsmall := hlower.trans (min_le_right _ _)
  have ht' : 64*θ ≤ τ := by linarith [hsmall.trans (min_le_left _ _)]
  have hd' : 2*θ ≤ δ := by linarith [hlower.trans (min_le_left _ _)]
  have hr' : 2*θ ≤ τ-ρ := by linarith [hsmall.trans (min_le_right _ _)]
  have hq : 3 ≤ Fintype.card F := by
    have := Nat.odd_iff.mp ho
    have := Fintype.one_lt_card (α := F)
    omega
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [small_on_lifts (τ := τ) ho hq hθ hd',
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/θ))]
    with n hn hn' s h hh hs d₁ d₂ h₁ h₂ N d m hN hN' hD hD' hm hm' Q T L
  have hn0 : 1 ≤ θ*(n:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hθ).mp hn'
  exact hn s h hh hs N m d (perturbed_room hθ (min_le_left _ _) ht' hb hl he hr
    hρ hr' ha₀ hb₀ hl₀ hn0 h₁ h₂ hN hN' hD hD' hm hm') Q (T*L)

end FruitG1Affine.Reduction
end
