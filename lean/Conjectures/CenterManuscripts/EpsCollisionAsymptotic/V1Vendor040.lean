import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor029

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.GraphRowsDegree =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.GraphRowsDegree with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real
open scoped Classical
noncomputable section

private theorem atom_bounds (p : ℕ) (hp : p.Prime) (n : ℤ) :
    |incidence p n - (p:ℝ)⁻¹| ≤ 1 ∧
      |incidence p n - (p:ℝ)⁻¹| ≤ incidence p n + (p:ℝ)⁻¹ := by
  have h0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have h1 : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)
  by_cases h : (p:ℤ) ∣ n
  · simp only [incidence,h,↓reduceIte,abs_of_nonneg (sub_nonneg.mpr h1)]
    constructor <;> linarith only [h0]
  · simp [incidence,h,abs_of_nonneg h0,h1]

theorem abs_centered_le_one (d : ℕ) (n : ℤ) : |centered d n| ≤ 1 := by
  rw [centered,Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun p hp =>
    (atom_bounds p (Nat.prime_of_mem_primeFactors hp) n).1)

theorem centered_at_arrival (G : Stage2Graph.Data) (d q n : ℕ) :
    centered d (G.arrival n d q) = centered d n := by
  apply prod_congr rfl
  intro p hp
  have he : p ∣ G.h*q*d := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
  have H : (p:ℤ) ∣ (G.arrival n d q:ℕ) ↔ (p:ℤ) ∣ (n:ℕ) := by
    norm_cast
    exact (Nat.dvd_add_iff_left he).symm
  simp only [incidence,H]

private theorem band_degree_sum (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A) (n : ℤ) :
    ∑ i, degree (G.bands i) n = degree G.P n := by
  let D (i : Fin G.J) := (G.bands i).filter fun p : ℕ => (p : ℤ) ∣ n
  have hd : ((univ : Finset (Fin G.J)):Set (Fin G.J)).PairwiseDisjoint D := by
    intro i _ j _ hij
    exact (ha.2.2.2.2.2.2.2.2.1 i j hij).mono (filter_subset ..) (filter_subset ..)
  have he : univ.biUnion D = G.P.filter (fun p : ℕ => (p:ℤ) ∣ n) := by
    ext p
    simp [D,P,exists_and_right]
  change ∑ i, (D i).card = _
  rw [← card_biUnion hd,he]
  rfl

private theorem prod_le_mean_pow {J : ℕ} (z : Fin J → ℝ) {c : ℝ} (hc : 0 < c)
    (hz : ∀ i, 0 < z i) (hs : ∑ i, z i ≤ (J:ℝ)*c) : ∏ i, z i ≤ c^J := by
  apply (Real.log_le_log_iff (prod_pos (fun i _ => hz i)) (pow_pos hc _)).mp
  rw [Real.log_prod (fun i _ => (hz i).ne'),Real.log_pow]
  have h := sum_le_sum (s:=univ) (fun i _ => Real.log_le_sub_one_of_pos (div_pos (hz i) hc))
  simp only [fun i => Real.log_div (hz i).ne' hc.ne',sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,← sum_div] at h
  linarith only [h,(div_le_iff₀ hc).mpr hs]

theorem centered_abs_degree (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hW : 0 < G.W) (n : ℤ) (hn : (degree G.P n:ℝ) ≤ 6*G.W*G.J) :
    ∑ d ∈ G.D, |centered d n| ≤ (8*G.W)^G.J := by
  let a (p : ℕ) := incidence p n + (p:ℝ)⁻¹
  let Z (i : Fin G.J) := (degree (G.bands i) n:ℝ) + ∑ p ∈ G.bands i, (p:ℝ)⁻¹
  have he (i : Fin G.J) : ∑ p ∈ G.bands i, a p = Z i := by
    dsimp only [a,Z]
    rw [sum_add_distrib]
    simp only [degree,incidence,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hmass := ha.2.2.2.2.2.2.2.2.2.2.2.1
  have htot : ∑ i, Z i ≤ G.J*(8*G.W) := by
    dsimp only [Z]
    rw [sum_add_distrib,← Nat.cast_sum,band_degree_sum G ha n]
    have H := sum_le_sum (s:=univ) (fun i _ => (hmass i).2)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    linarith only [hn,H]
  have hZ (i : Fin G.J) : 0 < Z i := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
    (hW.trans_le (hmass i).1)
  calc
    _ = ∑ x : G.Tuple, ∏ i, |incidence (x i) n - ((x i : ℕ):ℝ)⁻¹| := by
      rw [show G.D = univ.image G.tupleProduct from rfl,sum_image (G.tupleProduct_injective ha).injOn]
      apply sum_congr rfl
      intro x _
      rw [centered,G.tuple_primeFactors ha,prod_image (G.tuple_entry_injective ha x).injOn, Finset.abs_prod]
    _ ≤ ∑ x : G.Tuple, ∏ i, a (x i) := by
      apply sum_le_sum
      intro x _
      exact prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => (atom_bounds _ (G.tuple_entry_prime ha x i) n).2)
    _ = ∏ i, Z i := by
      rw [← Fintype.prod_sum (fun (i : Fin G.J) (p : G.bands i) => a p)]
      exact prod_congr rfl fun i _ => (sum_coe_sort (G.bands i) a).trans (he i)
    _ ≤ _ := prod_le_mean_pow Z (by positivity) hZ htot

theorem centered_sq_degree (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (hW : 0 < G.W) (n : ℤ) (hn : (degree G.P n:ℝ) ≤ 6*G.W*G.J) :
    ∑ d ∈ G.D, (centered d n)^2 ≤ (8*G.W)^G.J := by
  refine (sum_le_sum (g := fun d => |centered d n|) ?_).trans (centered_abs_degree G ha hW n hn)
  intro d _
  simpa [sq_abs] using (show |centered d n|^2 ≤ |centered d n| by
    rw [sq]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_centered_le_one _ _))

end
end AllScalesEPSElliott.Stage2Graph.Data

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.GraphRowsPadding =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.GraphRowsPadding with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real DirectedSpectral
open scoped Classical
noncomputable section

theorem siteWeight_pos (G : Stage2Graph.Data) (n : ℤ) : 0 < G.siteWeight n := by
  unfold siteWeight
  positivity

def rowPadding (G : Stage2Graph.Data) (j d n : ℕ) (e : ℕ × ℕ) : ℝ :=
  if e.1 = d ∧ e.2 ∣ n ∧ G.traceKeep j d n then G.L * u e.2 / G.siteWeight n else 0

theorem rowPadding_nonneg (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (j d n : ℕ) (e : ℕ × ℕ) : 0 ≤ G.rowPadding j d n e := by
  have hL := (zero_lt_one.trans_le ha.1).le
  have hw := (G.siteWeight_pos n).le
  dsimp only [rowPadding,u]
  split <;> positivity

theorem rowPadding_sum (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A) (j d n : ℕ) :
    ∑ e ∈ G.binPairs j, G.rowPadding j d n e ≤ G.K := by
  let E (s : ↥G.Q.powerset) := paddingEdge G.Q (fun _ => 0) (j*G.η) ((j+1:ℕ)*G.η)
    G.L G.K (fun _ _ => 1) d n s
  have hK := exp_nonneg (4*G.J)
  have hL := zero_lt_one.trans_le ha.1
  have H := padding_backward_induction G.Q (fun _ => 0) (j*G.η) ((j+1:ℕ)*G.η)
    G.L G.K hL hK (fun _ _ => 1) (by simp) (fun _ => d) (fun _ => 1) G.h 1 0 n
  have hE : ∑ s, ‖E s‖ ≤ G.K := by
    rw [← (Equiv.funUnique (Fin 1) ↥G.Q.powerset).symm.sum_comp] at H
    simpa [E,paddingWord] using H
  let V (q : ℕ) := ∑ s : ↥G.Q.powerset, if paddingProduct s = q then ‖E s‖ else 0
  have hV (q : ℕ) : 0 ≤ V q := sum_nonneg fun _ _ => by split <;> simp [norm_nonneg]
  have hs (e : ℕ × ℕ) (he : e ∈ G.binPairs j) :
      G.rowPadding j d n e ≤ if e.1 = d then V e.2 else 0 := by
    by_cases h : e.1 = d ∧ e.2 ∣ n ∧ G.traceKeep j d n
    · obtain ⟨hd,hq,hc⟩ := h
      obtain ⟨hep,hdeg,hlo,hhi⟩ := mem_filter.mp he
      obtain ⟨s,hs,hps⟩ := mem_image.mp (mem_product.mp hep).2
      let s' : ↥G.Q.powerset := ⟨s,hs⟩
      have hact (p : ℕ) (hp : p ∈ s) : (p:ℤ) ∣ (n:ℤ) := by
        rw [Int.natCast_dvd_natCast]
        apply (dvd_prod_of_mem id hp).trans
        change paddingProduct s ∣ n
        rwa [hps]
      have hc' := hc.2.1
      change binDensity G.Q (fun _ => 0) (j*G.η) ((j+1:ℕ)*G.η) d n ≤ G.K/G.L at hc'
      have hfac := G.q_paddingFactors ha (mem_powerset.mp hs)
      have hdeg' : (s.card : ℝ) ≤ 100*log G.L := by simpa [← hps,hfac] using hdeg
      have hedge : ‖E s'‖ = G.L*u e.2/G.siteWeight n := by
        have hb : (j:ℝ)*G.η ≤ Real.log ((paddingProduct s*d:ℕ):ℝ) ∧
            Real.log ((paddingProduct s*d:ℕ):ℝ) < (j+1:ℕ)*G.η := by simpa [hps,← hd,Nat.mul_comm] using And.intro hlo hhi
        have hweight : binWeight G.Q (fun _ => 0) (j*G.η) ((j+1:ℕ)*G.η) d n s' =
            u e.2 / G.siteWeight n := by
          have hboth : (∀ p ∈ s, (p : ℤ) ∣ 0+(n:ℤ)) ∧
              (j:ℝ)*G.η ≤ Real.log ((paddingProduct s*d:ℕ):ℝ) ∧
              Real.log ((paddingProduct s*d:ℕ):ℝ) < (j+1:ℕ)*G.η :=
            ⟨by simpa only [zero_add] using hact,hb⟩
          dsimp only [binWeight,s']
          split
          · simp only [siteWeight,degree,u,← hps,hfac,zero_add]
          · exact False.elim (by contradiction)
        simp only [E,paddingEdge,s',hc',hdeg',and_self,↓reduceIte,mul_one,Complex.norm_real,
          Real.norm_eq_abs]
        change |G.L * binWeight _ _ _ _ _ _ s'| = _
        rw [hweight,abs_of_nonneg (mul_nonneg hL.le (div_nonneg (show 0 ≤ u e.2 from pow_nonneg (by norm_num) _)
          (G.siteWeight_pos n).le))]
        ring
      simp only [rowPadding,hd,hq,hc,and_self,↓reduceIte,← hedge]
      simpa only [s',hps,↓reduceIte] using single_le_sum (s:=univ)
        (f:=fun t : ↥G.Q.powerset => if paddingProduct t = e.2 then ‖E t‖ else 0)
        (fun t _ => by split <;> simp [norm_nonneg]) (mem_univ s')
    · simp only [rowPadding,h,↓reduceIte]
      split <;> simp [hV]
  let Qn := G.Q.powerset.image paddingProduct
  calc
    _ ≤ ∑ e ∈ G.binPairs j, if e.1 = d then V e.2 else 0 := sum_le_sum hs
    _ ≤ ∑ e ∈ G.D ×ˢ Qn, if e.1 = d then V e.2 else 0 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun e _ _ => by split <;> simp [hV])
    _ ≤ ∑ q ∈ Qn, V q := by
      rw [sum_product,sum_comm]
      apply sum_le_sum
      intro q _
      by_cases hd : d ∈ G.D <;> simp [hd,hV]
    _ = ∑ t, ‖E t‖ := by
      dsimp only [V]
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      simp [Qn,mem_image_of_mem paddingProduct s.property]
    _ ≤ _ := hE

end
end AllScalesEPSElliott.Stage2Graph.Data
