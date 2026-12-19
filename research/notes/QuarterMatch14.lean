import QuarterPool14
namespace QuarterFifth.Dyadic11
open Finset Filter Mass12 KcTwoLin
noncomputable section

private def rounds : Finset (Finset (Finset (Fin 6))) :=
  {{{5,0},{1,4},{2,3}}, {{5,1},{2,0},{3,4}}, {{5,2},{3,1},{4,0}},
   {{5,3},{4,2},{0,1}}, {{5,4},{0,3},{1,2}}}

set_option maxHeartbeats 2000000 in
private theorem rounds_spec :
    rounds.card = 5 ∧
    (∀ R ∈ rounds, R.card = 3 ∧ (∀ e ∈ R, e.card = 2) ∧
      ∀ e ∈ R, ∀ f ∈ R, e ≠ f → Disjoint e f) ∧
    ∀ R ∈ rounds, ∀ S ∈ rounds, R ≠ S → Disjoint R S := by
  simp only [rounds, forall_mem_insert, mem_singleton, forall_eq, Finset.disjoint_iff_inter_eq_empty]
  repeat' apply And.intro
  all_goals decide

open scoped Classical

private theorem graph14 (U : Finset ℕ) (E : Finset (Finset ℕ)) (hu : U.card ≤ 6)
    (he : E ⊆ powersetCard 2 U)
    (h : ∀ T : Finset (Finset ℕ), T ⊆ E → T.card = 3 →
      (T : Set (Finset ℕ)).PairwiseDisjoint id → False) : E.card ≤ 10 := by
  by_cases h6 : U.card = 6
  · let f : Fin 6 ↪ ℕ := (equivFinOfCardEq h6).symm.toEmbedding.trans (Function.Embedding.subtype _)
    let g : Finset (Fin 6) ↪ Finset ℕ := ⟨map f,map_injective f⟩
    have miss : ∀ R ∈ rounds, ∃ e ∈ R, g e ∉ E := by
      intro R hr
      by_contra! hall
      obtain ⟨hc,_,hd⟩ := rounds_spec.2.1 R hr
      apply h (R.map g) (by
        intro x hx
        obtain ⟨e,he',rfl⟩ := mem_map.mp hx
        exact hall e he') (by rwa [card_map])
      intro x hx y hy hxy
      obtain ⟨e,he',rfl⟩ := mem_map.mp hx
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
      exact (disjoint_map f).mpr (hd e he' a ha (fun eq => hxy (congrArg g eq)))
    choose! pick hp hno using miss
    have hb : rounds.card ≤ (powersetCard 2 U \ E).card := by
      refine card_le_card_of_injOn (fun R => g (pick R)) ?_ ?_
      · intro R hr
        refine Finset.mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,hno R hr⟩
        · intro n hn
          obtain ⟨a,_,rfl⟩ := mem_map.mp (show n ∈ (pick R).map f from hn)
          exact ((equivFinOfCardEq h6).symm a).property
        · exact (card_map (f := f)).trans ((rounds_spec.2.1 R hr).2.1 _ (hp R hr))
      · intro R hr S hs eq
        by_contra ne
        exact Finset.disjoint_left.mp (rounds_spec.2.2 R hr S hs ne) (hp R hr)
          ((g.injective eq).symm ▸ hp S hs)
    rw [rounds_spec.1,card_sdiff_of_subset he,card_powersetCard,h6,show Nat.choose 6 2 = 15 by decide] at hb
    omega
  · refine (card_le_card he).trans ?_
    rw [card_powersetCard]
    exact (Nat.choose_le_choose 2 (show U.card ≤ 5 by omega)).trans (by decide)

variable {N X B s v : ℕ}

theorem sharpCap14 (hn : 0 < N) (hv : 0 < v) (hx : N^41 ≤ (X+1)^100) :
    multiplicity12 N X B s v ≤ 10 := by
  by_cases h : multiplicity12 N X B s v = 0
  · omega
  have hk := poolBound14 hn hv hx h
  obtain ⟨_,_,_,_,ha⟩ := active12 h
  have hsv : s*v < N := by have := ha.2.1; omega
  unfold multiplicity12
  split
  next hg =>
    have hs := (of_decide_eq_true hg).2.2.2
    refine graph14 _ _ hk (fun _ hp => eligible14 hn hs hx (mem_filter.mp hp).1 (mem_filter.mp hp).2) ?_
    intro T ht hc hd
    have dv : (∏ P ∈ T, prodPair P) ≤ v := by
      have sub : T.biUnion id ⊆ v.primeFactors := by
        intro a ha'
        obtain ⟨P,hP,hm⟩ := mem_biUnion.mp ha'
        have hh := mem_filter.mp (ht hP)
        exact (mem_filter.mp ((mem_powersetCard.mp (mem_filter.mp hh.1).1).1 hm)).1
      have hh := Nat.le_of_dvd hv ((prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd v))
      rw [prod_biUnion hd] at hh
      exact hh
    have low : (N^41)^T.card ≤ ∏ P ∈ T, (s*prodPair P)^100 :=
      pow_card_le_prod T _ _ (fun P hP => hx.trans (Nat.pow_le_pow_left (mem_filter.mp (ht hP)).2.2.2.1 100))
    rw [hc,prod_pow,prod_mul_distrib,prod_const,hc] at low
    have up : s^3 * (∏ P ∈ T, prodPair P) ≤ s^2*N := by
      rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left s dv).trans hsv.le)
    exact (not_lt.mpr (Nat.pow_le_pow_right hn (by decide : 118 ≤ 123))) (calc
      N^123 = (N^41)^3 := by ring
      _ ≤ (s^2*N)^100 := low.trans (Nat.pow_le_pow_left up _)
      _ = (s^100)^2*N^100 := by rw [mul_pow,← pow_mul,mul_comm 2 100,pow_mul]
      _ < (N^9)^2*N^100 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hs (by decide)) (by positivity)
      _ = N^118 := by ring)
  next => decide

theorem sharpCoeff14 (hn : 0 < N) (hx : N^41 ≤ (X+1)^100) (n : ℕ) :
    canonical12 N X n ≤ 10 := by
  by_cases h : canonical12 N X n = 0
  · rw [h]; norm_num
  unfold canonical12 coeff12 at *
  obtain ⟨⟨s,v⟩,hm,hc⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hz,he⟩ := mem_filter.mp hm
  have hv : 0 < v := (mem_Icc.mp (mem_product.mp hz).2).1
  have hs : multiplicity12 N X (base12 N) s v ≠ 0 := by exact_mod_cast hc
  rw [sum_eq_single_of_mem _ hm]
  · exact_mod_cast sharpCap14 (s := s) (B := base12 N) hn hv hx
  · rintro ⟨t,u⟩ hg hne
    obtain ⟨ht,hu⟩ := mem_filter.mp hg
    by_cases htu : multiplicity12 N X (base12 N) t u = 0
    · simp [htu]
    have hp : 0 < u := (mem_Icc.mp (mem_product.mp ht).2).1
    obtain ⟨rfl,rfl⟩ := unique12 hv hp hs htu (he.trans hu.symm)
    exact False.elim (hne rfl)

theorem sharpMass14 (hn : 0 < N) (hx : N^41 ≤ (X+1)^100) :
    total N (canonical12 N X) ≤ 10 * ((candidates14 N).card : ℝ) := by
  unfold total
  calc
    _ = ∑ n ∈ candidates14 N, canonical12 N X n := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hi ho
      exact Classical.byContradiction fun h => ho (support14 hn hx h hi)
    _ ≤ ∑ _n ∈ candidates14 N, (10:ℝ) := sum_le_sum fun n _ => sharpCoeff14 hn hx n
    _ = _ := by simp [mul_comm]

theorem sharpBudget14 (hg : Goldbach.GRH) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (available other : ℝ),
      40.05 * (singular13 N * (candidates14 N).card / Real.log N) +
        ε*N / Real.log N^2 ≤ available - other →
      0 < available - other - primeMass13 N (cutoff14 N) := by
  obtain ⟨Z,hZ,hglo⟩ := normalizerLower13 (η := 1/2) (by norm_num) (by norm_num)
  filter_upwards [budget13 hg hε, parameters12, radiusSpec13 Z] with N hb hn hr
  intro A H h
  have hL : 0 < Real.log N := by linarith [hn.2.1]
  have hG := normalizer13_pos N (hZ.trans hr.1)
  have hs : 0 ≤ singular13 N := by
    apply nonneg_of_mul_nonneg_left _ hG
    exact le_trans (mul_nonneg (sq_nonneg _) (le_trans (by positivity) hr.2.2.2))
      (hglo N _ hn.1.ne' hr.1)
  apply hb _ A H
  refine le_trans (add_le_add ?_ le_rfl) h
  unfold scale13
  have hm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sharpMass14 hn.1 (threshold14 hn.1)) hs) hL.le
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4.005)).trans_eq (by ring)

end
end QuarterFifth.Dyadic11
