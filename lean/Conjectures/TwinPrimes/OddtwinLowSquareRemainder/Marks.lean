import Mathlib
import Conjectures.Goldbach.DswLeastPrimeSignedBand

section

section

open OddCarrier Polynomial Finset Filter
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswLeastPrime

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open UniqueFactorizationMonoid (normalizedFactors)

def mkMass (h : Poly) (y u : ℕ) (z : ℝ) :=
  ∑ D ∈ Slice.marks y u h, z^(normalizedFactors D).card

lemma mkMass_nonneg (h : Poly) (y u : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ mkMass h y u z := Finset.sum_nonneg (fun _ _ => by positivity)

lemma mkMass_zero (h : Poly) (y : ℕ) (z : ℝ) : mkMass h y 0 z ≤ 1 := by
  have hs : Slice.marks y 0 h ⊆ {1} := by
    intro D hD
    obtain ⟨hm,hd⟩ := Slice.marks_monic hD
    have hc : D.coeff 0 = 1 := by
      have he : D.coeff D.natDegree = 1 := coeff_natDegree.trans hm
      rwa [hd] at he
    rw [mem_singleton, eq_C_of_natDegree_eq_zero hd, hc, map_one]
  by_cases ho : (1:Poly) ∈ Slice.marks y 0 h
  · have he := Finset.Subset.antisymm hs (singleton_subset_iff.mpr ho)
    simp [mkMass,he]
  · have he : Slice.marks y 0 h = ∅ := by
      apply eq_empty_of_forall_notMem
      intro D hD
      exact ho ((mem_singleton.mp (hs hD)) ▸ hD)
    simp [mkMass,he]

lemma mkMass_conv (h : Poly) (y u : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    mkMass h y u (2*z) ≤ ∑ i ∈ range (u+1), mkMass h y i z * mkMass h y (u-i) z := by
  let P := (Slice.marks y u h).sigma (fun D => (factors D).powerset)
  let Q := (range (u+1)).sigma (fun i => Slice.marks y i h ×ˢ Slice.marks y (u-i) h)
  let f (p : Σ _ : Poly, Finset Poly) : Σ _ : ℕ, Poly × Poly :=
    ⟨p.2.val.prod.natDegree,p.2.val.prod,(factors p.1 \ p.2).val.prod⟩
  let g (p : Σ _ : ℕ, Poly × Poly) :=
    z^(normalizedFactors p.2.1).card * z^(normalizedFactors p.2.2).card
  have hval {D : Poly} (hd : D ∈ Slice.marks y u h) :
      (factors D).val = normalizedFactors D := by
    have ht := (Pattern.Degree.mem_modelSet.mp (mem_filter.mp hd).1).2.2.2
    unfold factors
    rw [Multiset.toFinset_val,ht.dedup]
  have pair {D : Poly} {T : Finset Poly} (hd : D ∈ Slice.marks y u h)
      (ht : T ⊆ factors D) : T.val.prod * (factors D \ T).val.prod = D := by
    rw [mul_comm, prod_val, prod_val, prod_sdiff ht, ← prod_val,
      hval hd, monic_factorization (Slice.marks_monic hd).1]
  have good {D E : Poly} (hd : D ∈ Slice.marks y u h) (hem : E.Monic)
      (hed : E ∣ D) (hen : (normalizedFactors E).Nodup) :
      E ∈ Slice.marks y E.natDegree h := by
    refine mem_filter.mpr ⟨Pattern.Degree.mem_modelSet.mpr ⟨hem,rfl,?_,hen⟩,
      (mem_filter.mp hd).2.of_isCoprime_of_dvd_left hed⟩
    exact fun R hr hR => Slice.marks_rough hd R hr (hR.trans hed)
  have inc : P.image f ⊆ Q := by
    intro p hp
    obtain ⟨⟨D,T⟩,ht,rfl⟩ := mem_image.mp hp
    obtain ⟨hd,hT⟩ := mem_sigma.mp ht
    have hS := mem_powerset.mp hT
    have hC : factors D \ T ⊆ factors D := sdiff_subset
    have he := pair hd hS
    have ha := factor_choice_monic hS
    have hb := factor_choice_monic hC
    have hx : T.val.prod.natDegree + (factors D \ T).val.prod.natDegree = u := by
      rw [← natDegree_mul ha.ne_zero hb.ne_zero,he,(Slice.marks_monic hd).2]
    dsimp only [f]
    apply mem_sigma.mpr
    refine ⟨mem_range.mpr (by change T.val.prod.natDegree < u+1; omega),mem_product.mpr ⟨?_,?_⟩⟩
    · exact good hd ha ⟨_,he.symm⟩ (by rw [factor_choice hS]; exact T.nodup)
    · rw [show u - T.val.prod.natDegree = (factors D \ T).val.prod.natDegree by omega]
      exact good hd hb ⟨_,he.symm.trans (mul_comm _ _)⟩
        (by rw [factor_choice hC]; exact Finset.nodup _)
  have inj : Set.InjOn f ↑P := by
    rintro ⟨D,T⟩ hx ⟨E,V⟩ hy he
    obtain ⟨hd,ht⟩ := mem_sigma.mp hx
    obtain ⟨he',hv⟩ := mem_sigma.mp hy
    have hs := mem_powerset.mp ht
    have hr := mem_powerset.mp hv
    have e1 := congrArg (fun p : Σ _ : ℕ, Poly × Poly => p.2.1 * p.2.2) he
    have e2 := congrArg (fun p : Σ _ : ℕ, Poly × Poly => normalizedFactors p.2.1) he
    dsimp only [f] at e1 e2
    rw [pair hd hs, pair he' hr] at e1
    rw [factor_choice hs, factor_choice hr] at e2
    have e3 : T = V := Finset.val_injective e2
    change D = E at e1
    subst E; subst V; rfl
  calc
    _ = ∑ p ∈ P.image f, g p := by
      rw [sum_image inj]
      unfold P mkMass
      rw [sum_sigma]
      apply sum_congr rfl
      intro D hd
      have hcard : (factors D).card = (normalizedFactors D).card :=
        congrArg Multiset.card (hval hd)
      symm
      calc
        _ = ∑ _T ∈ (factors D).powerset, z^(normalizedFactors D).card := by
          apply sum_congr rfl
          intro T hT
          have hs := mem_powerset.mp hT
          have hr : factors D \ T ⊆ factors D := sdiff_subset
          dsimp only [f,g]
          rw [factor_choice hs,factor_choice hr,← pow_add]
          change z^(T.card+(factors D \ T).card) = _
          rw [add_comm,card_sdiff_add_card_eq_card hs,hcard]
        _ = _ := by rw [sum_const,nsmul_eq_mul,card_powerset,hcard,mul_pow]; push_cast <;> rfl
    _ ≤ ∑ p ∈ Q, g p := sum_le_sum_of_subset_of_nonneg inc (fun p _ _ => by unfold g; positivity)
    _ = _ := by
      unfold Q mkMass
      rw [sum_sigma]
      apply sum_congr rfl
      intro i _
      rw [sum_product,sum_mul]
      apply sum_congr rfl
      intro D _
      rw [mul_sum]
      all_goals rfl

lemma markStep (h : Poly) {y : ℕ} (hy : 0 < y) (z C K : ℝ) (r : ℕ)
    (hz : 0 ≤ z) (hc : 0 ≤ C) (hc1 : 2*C ≤ K) (hc2 : C^2 ≤ K)
    (H : ∀ i : ℕ, 0 < i → mkMass h y i z ≤ C * (1 + (i:ℝ)/y)^r * (𝓺:ℝ)^i / y)
    (u : ℕ) (hu : 0 < u) :
    mkMass h y u (2*z) ≤ K * (1 + (u:ℝ)/y)^(r+r+1) * (𝓺:ℝ)^u / y := by
  cases u with
  | zero => omega
  | succ v =>
    let T := 1 + ((v+1:ℕ):ℝ)/y
    have ht : 1 ≤ T := by unfold T; exact le_add_of_nonneg_right (by positivity)
    have ht0 : 0 ≤ T := zero_le_one.trans ht
    have ht1 : 1 ≤ T^r := one_le_pow₀ ht
    let J := T^(r+r) * (𝓺:ℝ)^(v+1) / y
    have hj : 0 ≤ J := by unfold J; positivity
    have hz0 := mkMass_zero h y z
    have hu1 : mkMass h y (v+1) z ≤ C * J := by
      refine (H _ hu).trans ?_
      unfold J
      rw [← mul_div_assoc,← mul_assoc,pow_add T r r]
      have hT : T^r ≤ T^r * T^r := le_mul_of_one_le_right (by positivity) ht1
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hc) (by positivity)) (by positivity)
    have hterm (i : ℕ) (hi : i ∈ range v) :
        mkMass h y (i+1) z * mkMass h y (v+1-(i+1)) z ≤ K * J / y := by
      have hi' := mem_range.mp hi
      let j := v+1-(i+1)
      have hj' : 0 < j := by unfold j; omega
      have aux (l : ℕ) (hl : 0 < l) (hl' : l ≤ v+1) :
          mkMass h y l z ≤ C * T^r * (𝓺:ℝ)^l / y := by
        refine (H l hl).trans ?_
        unfold T
        gcongr <;> omega
      have ha := aux (i+1) (by omega) (by omega)
      have hb := aux j hj' (by unfold j; omega)
      refine (mul_le_mul ha hb (mkMass_nonneg h _ _ hz) (by positivity)).trans ?_
      calc
        _ = C^2 * J / y := by
          unfold J
          rw [show (𝓺:ℝ)^(v+1) = (𝓺:ℝ)^(i+1)*(𝓺:ℝ)^j by
            rw [← pow_add,show i+1+j=v+1 by unfold j;omega],pow_add T r r]
          ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hj) (by positivity)
    have hk : 0 ≤ K := le_trans (by positivity) hc2
    have hs : (∑ i ∈ range v, mkMass h y (i+1) z * mkMass h y (v+1-(i+1)) z) ≤
        ((v+1:ℕ):ℝ) * (K * J / y) := by
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const,nsmul_eq_mul,card_range]
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
    have he : mkMass h y (v+1) z * mkMass h y 0 z ≤ C * J :=
      (mul_le_of_le_one_right (mkMass_nonneg h _ _ hz) hz0).trans hu1
    refine (mkMass_conv h y (v+1) hz).trans ?_
    rw [sum_range_succ, sum_range_succ', Nat.sub_zero, Nat.sub_self]
    have he' : mkMass h y 0 z * mkMass h y (v+1) z ≤ C * J := by rw [mul_comm]; exact he
    have hcj := mul_le_mul_of_nonneg_right hc1 hj
    calc
      _ ≤ K * J + ((v+1:ℕ):ℝ) * (K * J / y) := by linarith only [hs,he,he',hcj]
      _ = _ := by
        unfold J T
        rw [pow_succ _ (r+r)]
        ring

theorem mark8 (h : Poly) {y u : ℕ} (hy : 0 < y) (hu : 0 < u) :
    (∑ D ∈ Slice.marks y u h, (8:ℝ)^(normalizedFactors D).card) ≤
    16 * (1 + (u:ℝ)/y)^7 * (𝓺:ℝ)^u / y := by
  have base (i : ℕ) (hi : 0 < i) :
      mkMass h y i 1 ≤ 1 * (1 + (i:ℝ)/y)^0 * (𝓺:ℝ)^i / y := by
    simpa [mkMass] using Slice.marks_size h hy hi
  have t2 := markStep h hy 1 1 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) base
  have t4 := markStep h hy (2*1) 2 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) t2
  have t8 := markStep h hy (2*(2*1)) 4 16 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) t4 u hu
  norm_num [mkMass] at t8
  exact t8

end
end DswLeastPrime
end
end

