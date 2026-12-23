import Conjectures.TriangleLogSaving.By12.Layout

noncomputable section
namespace BY
open scoped Classical
open Finset

variable {r : ℕ}

private theorem lab_card_count (r : ℕ) : Fintype.card (Lab r) = (sizeD r)^2 := by
  simp only [Lab, Bit, sizeD, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← mul_pow, show 2 * 2 = 4 from rfl, sq]

/-- Choose the exceptional coordinates, then allow arbitrary letters on those coordinates. -/
theorem count_out (H : Finset (Lab r)) (k s : ℕ) :
   ((univ.filter fun v : Fin k → Lab r => (univ.filter fun i => v i ∉ H).card = s).card : ℝ) ≤
     (k.choose s:ℝ) * ((sizeD r:ℝ)^2)^s * (H.card:ℝ)^(k-s) := by
  let S := univ.filter fun v : Fin k → Lab r => (univ.filter fun i => v i ∉ H).card = s
  let T := (univ : Finset (Fin k)).powersetCard s
  let U := fun E : Finset (Fin k) =>
    Fintype.piFinset (fun i => if i ∈ E then univ else H)
  have hsub : S ⊆ T.biUnion U := by
    intro v hv
    refine mem_biUnion.mpr ⟨univ.filter fun i => v i ∉ H, ?_, ?_⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hv).2⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      by_cases hi : v i ∈ H <;> simp [hi]
  have hc (E : Finset (Fin k)) (hE : E ∈ T) :
      (U E).card = ((sizeD r)^2)^s * H.card^(k-s) := by
    have he := (mem_powersetCard.mp hE).2
    dsimp only [U]
    rw [Fintype.card_piFinset]
    simp only [apply_ite card, prod_ite, prod_const, filter_mem_eq_inter, univ_inter,
      filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ _), he, card_univ,
      Fintype.card_fin, lab_card_count]
  have hb : S.card ≤ k.choose s * ((sizeD r)^2)^s * H.card^(k-s) := by
    calc
      S.card ≤ (T.biUnion U).card := card_le_card hsub
      _ ≤ ∑ E ∈ T, (U E).card := card_biUnion_le
      _ = ∑ _E ∈ T, ((sizeD r)^2)^s * H.card^(k-s) := sum_congr rfl hc
      _ = _ := by simp [T, card_powersetCard, mul_assoc]
  change (S.card : ℝ) ≤ _
  exact_mod_cast hb

-- An exceptional letter has weight x^(-L). The prefactor x^k pays for all exceptions.
private theorem count_weighted (H : Finset (Lab r)) (k L : ℕ)
    (x : ℝ) (hx : 1 < x) :
    ((univ.filter fun v : Fin k → Lab r => L * (univ.filter fun i => v i ∉ H).card ≤ k).card : ℝ)
      ≤ (x * ((sizeD r:ℝ)^2 / x^L + H.card))^k := by
  let S := univ.filter fun v : Fin k → Lab r => L * (univ.filter fun i => v i ∉ H).card ≤ k
  let w := fun u : Lab r => if u ∉ H then (x^L)⁻¹ else 1
  have hx0 : 0 < x := by linarith
  have hw (u : Lab r) : 0 ≤ w u := by
    dsimp only [w]
    split <;> positivity
  have h1 (v : Fin k → Lab r) (hv : v ∈ S) : 1 ≤ x^k * ∏ i, w (v i) := by
    have hk := (mem_filter.mp hv).2
    dsimp only [w]
    rw [← prod_filter, prod_const, inv_pow, ← pow_mul, ← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ hx.le hk)
  have h2 : ∑ u, w u ≤ (sizeD r:ℝ)^2 / x^L + H.card := by
    dsimp only [w]
    rw [sum_ite]
    simp only [not_not, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    rw [div_eq_mul_inv]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hc := card_filter_le univ (fun u => u ∉ H)
    rw [card_univ, lab_card_count] at hc
    exact_mod_cast hc
  calc
    (S.card : ℝ) = ∑ _v ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ v ∈ S, x^k * ∏ i, w (v i) := sum_le_sum h1
    _ ≤ ∑ v : Fin k → Lab r, x^k * ∏ i, w (v i) :=
      sum_le_univ_sum_of_nonneg fun v =>
        mul_nonneg (pow_nonneg hx0.le _) (prod_nonneg fun i _ => hw (v i))
    _ = (x * ∑ u, w u)^k := by
      rw [← mul_sum, ← Fintype.prod_sum (fun _ : Fin k => w), prod_const, card_univ,
        Fintype.card_fin, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hx0.le (sum_nonneg fun u _ => hw u))
      (mul_le_mul_of_nonneg_left h2 hx0.le) _

/-- For a strict subset in cardinality, the permitted words have exponential base below D. -/
theorem count_few (r : ℕ) :
   ∃ L : ℕ, 1 ≤ L ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
     ∀ H : Finset (Lab r), H.card < sizeD r → ∀ k : ℕ,
       ((univ.filter fun v : Fin k → Lab r => L * (univ.filter fun i => v i ∉ H).card ≤ k).card : ℝ)
         ≤ (sizeD r * ρ)^k := by
  let D : ℝ := sizeD r
  have hD : 1 ≤ D := by
    have hp : 1 ≤ sizeD r := by
      unfold sizeD
      exact Nat.one_le_pow _ _ (by decide)
    dsimp only [D]
    exact_mod_cast hp
  have hD0 : 0 < D := by linarith
  have hD2 : 0 < D - 1/2 := by linarith
  let x := (D - 1/4) / (D - 1/2)
  have hx : 1 < x := (one_lt_div hD2).mpr (by linarith)
  have hx0 : 0 < x := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * D^2) hx
  let L := n + 1
  have hL : 2 * D^2 ≤ x^L := hn.le.trans (pow_le_pow_right₀ hx.le (Nat.le_succ _))
  let ρ := (D - 1/4) / D
  have hρ : 0 < ρ := div_pos (by linarith) hD0
  have hρ1 : ρ < 1 := (div_lt_one hD0).mpr (by linarith)
  refine ⟨L, Nat.succ_pos _, ρ, hρ, hρ1, ?_⟩
  intro H hH k
  have hH' : (H.card:ℝ) + 1 ≤ D := by
    dsimp only [D]
    exact_mod_cast Nat.succ_le_of_lt hH
  have h1 : D^2 / x^L ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine (count_weighted H k L x hx).trans ?_
  change (x * (D^2 / x^L + H.card))^k ≤ (D * ρ)^k
  apply pow_le_pow_left₀ (by positivity)
  calc
    x * (D^2 / x^L + H.card) ≤ x * (D - 1/2) :=
      mul_le_mul_of_nonneg_left (by linarith) hx0.le
    _ = D * ρ := by
      dsimp only [x, ρ]
      rw [div_mul_cancel₀ _ hD2.ne', mul_div_cancel₀ _ hD0.ne']

end BY
end
