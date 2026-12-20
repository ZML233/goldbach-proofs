import QuarterBoxes14
namespace QuarterFifth.Dyadic11
open Finset Filter Mass12 KcTwoLin
open scoped Classical
noncomputable section

def logPrime14 (N : ℕ) :=
  ∑ n ∈ Icc 1 N with (N-n).Prime, canonical12 N (cutoff14 N) n * Real.log (N-n : ℕ)

def price14 (N : ℕ) :=
  4.005 * (singular13 N * total N (canonical12 N (cutoff14 N)))

theorem grhCharge14 (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ M : ℝ,
      logPrime14 N - M ≤ price14 N - M + C*N / Real.log N^7 := by
  obtain ⟨C,hc,h⟩ := grhSift13 hg
  refine ⟨C,hc,?_⟩
  filter_upwards [h,parameters12] with N he hn
  intro M
  have hl : 0 < Real.log N := by linarith [hn.2.1]
  have hw : logPrime14 N ≤ primeMass13 N (cutoff14 N) * Real.log N := by
    unfold logPrime14 primeMass13
    rw [sum_mul]
    apply sum_le_sum
    intro n h
    have hp := (mem_filter.mp h).2.pos
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by exact_mod_cast (Nat.sub_le N n))) (nonneg13 _ _ _)
  obtain ⟨a,b⟩ := he (cutoff14 N)
  have hu := hw.trans (mul_le_mul_of_nonneg_right (a.trans b) hl.le)
  have eq : (4.005*scale13 N (cutoff14 N) + C*N/Real.log N^8)*Real.log N =
      price14 N + C*N/Real.log N^7 := by
    unfold price14 scale13
    field_simp
  linarith only [eq,hu]

def localV14 (N s : ℕ) : ℝ :=
  ∏ p ∈ (range s).filter (fun p => p.Prime ∧ 2 < p ∧ p.Coprime N),
    (1 - ((p:ℝ)-1)⁻¹)

def model14 (N : ℕ) (H : ℝ) (K : Finset (ℕ × Finset ℕ)) :=
  ∑ z ∈ K, H * localV14 N z.1 / ((z.1:ℝ)-1) / (∏ a ∈ z.2, ((a:ℝ)-1))

theorem localMono14 (N : ℕ) {s z : ℕ} (hs : s ≤ z) :
    0 ≤ localV14 N z ∧ localV14 N z ≤ localV14 N s := by
  let F := fun r => (range r).filter (fun p => p.Prime ∧ 2 < p ∧ p.Coprime N)
  let g := fun p : ℕ => (1:ℝ) - ((p:ℝ)-1)⁻¹
  have sub : F s ⊆ F z := filter_subset_filter _ (range_mono hs)
  have h (p : ℕ) (hp : p ∈ F z) : 0 ≤ g p ∧ g p ≤ 1 := by
    have ht : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.2.1
    have he : (1:ℝ) ≤ (p:ℝ)-1 := by linarith
    unfold g
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ he),sub_le_self _ (inv_nonneg.mpr (by linarith))⟩
  refine ⟨prod_nonneg fun p hp => (h p hp).1,?_⟩
  change (∏ p ∈ F z, g p) ≤ ∏ p ∈ F s, g p
  rw [← prod_sdiff sub]
  exact mul_le_of_le_one_left (prod_nonneg fun p hp => (h p (sub hp)).1)
    (by
      calc
        _ ≤ ∏ _p ∈ F z \ F s, (1:ℝ) := prod_le_prod₀
          (fun p hp => (h p (Finset.mem_sdiff.mp hp).1).1)
          (fun p hp => (h p (Finset.mem_sdiff.mp hp).1).2)
        _ = 1 := by simp)

theorem modelFloor14 {N z : ℕ} {H : ℝ} (hh : 0 ≤ H)
    (K : Finset (ℕ × Finset ℕ))
    (hk : ∀ k ∈ K, 2 ≤ k.1 ∧ k.1 ≤ z ∧ ∀ a ∈ k.2, 2 ≤ a) :
    H * localV14 N z * (∑ k ∈ K, ((k.1 * prodPair k.2 : ℕ):ℝ)⁻¹) ≤ model14 N H K := by
  unfold model14
  rw [mul_sum]
  apply sum_le_sum
  intro k hm
  obtain ⟨hs,hu,ha⟩ := hk k hm
  have hp (a : ℕ) (h : a ∈ k.2) : 0 < (a:ℝ)-1 := by
    have := ha a h
    exact sub_pos.mpr (by exact_mod_cast (show 1 < a from this))
  have hpos : 0 < (k.1:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < k.1 from hs))
  have he := localMono14 N hu
  rw [← div_eq_mul_inv,div_div]
  apply div_le_div₀ (mul_nonneg hh (he.1.trans he.2)) (mul_le_mul_of_nonneg_left he.2 hh)
    (mul_pos hpos (prod_pos hp))
  unfold prodPair
  rw [Nat.cast_mul,Nat.cast_prod]
  exact mul_le_mul (sub_le_self _ zero_le_one)
    (prod_le_prod₀ (fun a h => (hp a h).le) (fun a _ => sub_le_self _ zero_le_one))
    (prod_pos hp).le (by positivity)

theorem costInterval14 {b M T : ℝ} (hb : 0 < b)
    (ml : 0.03069*b ≤ M) (mu : M ≤ 0.03076*b)
    (tl : 0.889*M ≤ T) (tu : T ≤ 1.018*M) :
    0.07858*b < 4.005*T-M ∧ 4.005*T-M < 0.09466*b ∧
    0.06838999*b < 4.005*T-M := by
  constructor
  · linarith
  constructor <;> linarith

end
end QuarterFifth.Dyadic11
