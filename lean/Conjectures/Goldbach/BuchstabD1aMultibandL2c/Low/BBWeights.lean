import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.BBGeometry
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.TagBounds

/- The low branch only involves products below the GRH cutoff. The high
   branch has the original Rosser support. The low-product argument uses
   the squarefree factorization in BB.Mark.line_low_capped, Goldbach-Proofs
   contributors, Apache-2.0. -/
noncomputable section
namespace L2cCurve
open Finset WangSieve Dyadic2k.RI L2cAlt Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Small Capped)
open scoped Classical

variable {N k n : ℕ} {l : Box} {L : List (Finset ℕ)} {η z θ g c : ℝ} {a b : Weight}
  {big u : Bool}

theorem upper_total (ha : Admissible l) (hf : Fine l) :
    0 ≤ (l.map Prod.snd).sum ∧ (l.map Prod.snd).sum ≤ center l + 0.000033 := by
  have hw := ha.2.2
  have hn : Near Prod.snd l l := by
    clear ha hf
    induction l with
    | nil => exact .nil
    | cons w t ih =>
      refine .cons ⟨by linarith [(hw w List.mem_cons_self).2.1],by linarith⟩
        (ih fun x hx => hw _ (List.mem_cons_of_mem _ hx))
  refine ⟨?_,mass_near hn hf ha.2.1⟩
  apply List.sum_nonneg
  intro x hx
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hx
  linarith [(hw w hw').1,(hw w hw').2.1]

theorem select_join (k : ℕ) (l : Box) (b : Weight) :
    selectBB true k l b + selectBB false k l b = b := by
  ext n
  by_cases h : BB.Mark.large k (l.map Prod.snd).sum 0 n <;>
    simp [selectBB_apply,h]

private theorem choice (h : selectBB big k l b n ≠ 0) :
    (BB.Mark.large k (l.map Prod.snd).sum 0 n ↔ big = true) ∧ b n ≠ 0 := by
  rw [selectBB_apply] at h
  split_ifs at h with hc
  · exact ⟨hc,h⟩
  exact False.elim (h rfl)

theorem small_of_bounded (hb : ∀ n : ℕ, |b n| ≤ 1) : Small 1 b := by
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have h : 0 < n.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn⟩
  rw [pow_one]
  exact (hb n).trans (by exact_mod_cast h)

theorem marked_basic (hN : 1 < N) (hev : Even N) (ha : Admissible l)
    (ht : MarkFit N L l) (hd : L.Pairwise Disjoint)
    (hs : Seed η N a) (hη : η ≤ z) (hz : z ≤ 7/100)
    (hb : HasPrimeSupport (band η z N) b) (hb' : ∀ n, |b n| ≤ 1) :
    let w := a * ((L.map BB.Mark.tags).prod * b)
    Wang2.Pack.Unit N w ∧ Small 1 w := by
  dsimp only
  constructor
  · intro n hn
    have hp : ∀ p ∈ primeSet η N ∪ (tagUnion L ∪ band η z N), ¬p ∣ N := by
      intro p hp
      rcases mem_union.mp hp with he|hr
      · exact (primeSet_mem.mp he).2.2.1
      rcases mem_union.mp hr with hm|ht'
      · exact (tagUnion_prime ht p hm).2.2
      exact (band_mem.mp ht').2.2.1
    exact prime_support_coprime hp (prime_support_mul
      (prime_support_le hs.prime subset_union_left) (prime_support_le (prime_support_mul
        (prime_support_le (tags_support ht) subset_union_left)
        (prime_support_le hb subset_union_right)) subset_union_right)) hn
  · apply small_of_bounded
    rw [mul_left_comm]
    have h : HasPrimeSupport (primeSet z N) (a * b) :=
      prime_support_mul (prime_support_le hs.prime (primeSet_mono hN.le hη))
        (prime_support_le hb sdiff_subset)
    exact mul_bound (marks_disjoint hN hev ha ht hz) (tags_support ht) h (tags_bound ht hd)
      (mul_bound (band_disjoint η z N) hs.prime hb hs.bounded hb')

theorem selected_basic (hN : 1 < N) (hev : Even N) (ha : Admissible l)
    (ht : MarkFit N L l) (hd : L.Pairwise Disjoint)
    (hs : Seed η N a) (hη : η ≤ z) (hz : z ≤ 7/100) (k : ℕ) (big u : Bool) (θ : ℝ) :
    let w := a * ((L.map BB.Mark.tags).prod * selectBB big k l (tail N η z θ u))
    Wang2.Pack.Unit N w ∧ Small 1 w := by
  apply marked_basic hN hev ha ht hd hs hη hz
  · exact fun n hn => tail_prime n (choice hn).2
  intro n
  rw [selectBB_apply]
  split_ifs
  · exact rosserArithmeticWeight_abs_le_one _ _ _ n
  simp

private theorem pieces (h : (a*b) n ≠ 0) :
    ∃ i j : ℕ, n = i*j ∧ a i ≠ 0 ∧ b j ≠ 0 := by
  rw [convolution_apply] at h
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,n/i,(Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hi)).symm,
    left_ne_zero_of_mul he,right_ne_zero_of_mul he⟩

theorem marked_cap (hN : 1 < N) (hu : N ≤ 2^k) (ha : Admissible l) (hf : Fine l)
    (ht : MarkFit N L l) (hs : Seed η N a)
    (hb : ∀ n, b n ≠ 0 → (n:ℝ) ≤ (2^k:ℝ)^(c-(l.map Prod.snd).sum-1/100000)) :
    Capped (2^k) c (a * ((L.map BB.Mark.tags).prod * b)) := by
  intro n hn
  obtain ⟨i,j,rfl,hi,hj⟩ := pieces hn
  obtain ⟨r,s,rfl,hr,ht'⟩ := pieces hj
  have h' : (N:ℝ) ≤ (2^k:ℝ) := by exact_mod_cast hu
  have hi' := (not_not.mp (mt (hs.support i) hi)).2
  have h₁ : (i:ℝ) ≤ (2^k:ℝ)^(1/100000:ℝ) :=
    (Nat.cast_le.mpr hi').trans ((Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow (by positivity) h' (by norm_num)))
  have h₂ : (r:ℝ) ≤ (2^k:ℝ)^(l.map Prod.snd).sum :=
    (tags_length hN ht r hr).2.trans
      (Real.rpow_le_rpow (by positivity) h' (upper_total ha hf).1)
  have he := mul_le_mul h₁ (mul_le_mul h₂ (hb s ht') (by positivity) (by positivity))
    (by positivity) (by positivity)
  have hpos : (0:ℝ) < 2^k := by positivity
  rw [← Real.rpow_add hpos,← Real.rpow_add hpos,
    show (1:ℝ)/100000 + ((l.map Prod.snd).sum + (c-(l.map Prod.snd).sum-1/100000)) =
      c by ring] at he
  refine ⟨by positivity,?_⟩
  push_cast
  exact he

theorem selected_high_cap (hN : 1 < N) (hu : N ≤ 2^k) (ha : Admissible l) (hf : Fine l)
    (ht : MarkFit N L l) (hs : Seed η N a) (hθ : 0 ≤ θ)
    (hc : (l.map Prod.snd).sum + 1/100000 + θ ≤ c) (z : ℝ) (u big : Bool) :
    Capped (2^k) c (a * ((L.map BB.Mark.tags).prod * selectBB big k l (tail N η z θ u))) := by
  apply marked_cap hN hu ha hf ht hs
  intro n hn
  have h := (rosserArithmeticWeight_support (band η z N) ⌊(N:ℝ)^θ⌋₊ u
    (fun _ hp => band_info hp) (choice hn).2).2.2.1
  exact (Nat.cast_le.mpr h.le).trans ((Nat.floor_le (by positivity)).trans
    ((Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu : (N:ℝ) ≤ (2^k:ℝ)) hθ).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith))))

theorem selected_low_cap (hN : 1 < N) (hk : 0 < k) (hu : N ≤ 2^k)
    (ha : Admissible l) (hf : Fine l) (ht : MarkFit N L l) (hs : Seed η N a)
    (hz : 0 ≤ z) (hz' : z ≤ 7/100) (θ : ℝ) (u : Bool) :
    Capped (2^k) 0.49501
      (a * ((L.map BB.Mark.tags).prod * selectBB false k l (tail N η z θ u))) := by
  apply marked_cap hN hu ha hf ht hs
  intro d hd
  have he := choice hd
  have hs' : ¬BB.Mark.large k (l.map Prod.snd).sum 0 d :=
    fun h => Bool.false_ne_true (he.1.mp h)
  have hsum : ∑ p ∈ d.primeFactors, Wang2.Sort.bin k p ≤
      0.49501 - (l.map Prod.snd).sum - 1/100000 := by
    change ¬0.495 ≤ (l.map Prod.snd).sum + 0 + ∑ p ∈ d.primeFactors, Wang2.Sort.bin k p at hs'
    linarith
  obtain ⟨hd',_,_,hp⟩ := rosserArithmeticWeight_support (band η z N) ⌊(N:ℝ)^θ⌋₊ u
    (fun _ hp => band_info hp) he.2
  have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ band η z N, p)
  rw [Nat.primeFactors_prod (fun p hp => (band_mem.mp hp).1)] at hsq
  have hprod := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd
    (Nat.mem_divisors.mp hd').1)
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hsum)
  rw [Real.rpow_sum_of_pos (by positivity : 0 < (2^k:ℝ))]
  nth_rw 1 [← hprod]
  push_cast
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
  intro p hmem
  apply JointTenth.Sort.bin_covers hk
  exact ((band_mem.mp (hp hmem)).2.2.2.2.trans
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu : (N:ℝ) ≤ (2^k:ℝ)) hz)).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith))

end L2cCurve
end
