import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor029
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor033
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor030

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.TiltedEffectiveMassGraph =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.TiltedEffectiveMassGraph with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph.Data

open DirectedSpectral Finset Real Filter
open scoped Classical
noncomputable section

def fullDivisibilityMass (G : Stage2Graph.Data) (f g : ℕ → ℂ) : ℝ :=
  ∑ j ∈ G.bins, ∑ e ∈ G.binPairs j,
    u e.2 * ‖f (e.1*e.2)*g (e.1*e.2)‖ / ((e.1*e.2 : ℕ) : ℝ)

def tupleWeight (G : Stage2Graph.Data) (r : ℕ → ℝ) (x : G.Tuple) : ℝ :=
  ∏ i, (r (x i) / (x i : ℕ))

theorem tupleWeight_total (G : Stage2Graph.Data) (r : ℕ → ℝ) :
    ∑ x : G.Tuple, tupleWeight G r x = ∏ i, effectiveBandMass (G.bands i) r := by
  unfold tupleWeight
  rw [← Fintype.prod_sum (fun (i : Fin G.J) (p : G.bands i) => r p / (p : ℕ))]
  exact prod_congr rfl fun i _ => sum_coe_sort (G.bands i) (fun p : ℕ => r p / p)

theorem pairWeight (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (f g : ℕ → ℂ) (hf : IsOneBoundedMultiplicative f) (hg : IsOneBoundedMultiplicative g)
    (x : G.Tuple) (t : Finset ℕ) (ht : t ⊆ G.Q) :
    let d := G.tupleProduct x
    let q := paddingProduct t
    let r := fun p => ‖f p*g p‖
    u q * ‖f (d*q)*g (d*q)‖ / ((d*q:ℕ):ℝ) =
      tupleWeight G r x * effectivePaddingWeight t r := by
  intro d q r
  have hP (p : ℕ) (hp : p ∈ t) := (G.q_prime ha (ht hp)).1
  have hd : 0 < d := prod_pos fun i _ => (G.tuple_entry_prime ha x i).pos
  have hq : 0 < q := prod_pos fun p hp => (hP p hp).pos
  have hfun (F : ℕ → ℂ) (hF : IsOneBoundedMultiplicative F) :
      F (d*q) = (∏ i, F (x i))*(∏ p ∈ t, F p) := by
    rw [hF.2.2 d q hd hq (G.tuple_padding_coprime ha x ht),
      show F d = ∏ i, F (x i) from mult_prime_product univ _ (fun i _ => G.tuple_entry_prime ha x i)
        (G.tuple_entry_injective ha x).injOn F hF,
      show F q = ∏ p ∈ t, F p from mult_prime_product t id hP Function.injective_id.injOn F hF]
  rw [hfun f hf,hfun g hg,u,G.q_paddingFactors ha ht]
  simp only [d,q,r,tupleWeight,tupleProduct,paddingProduct,effectivePaddingWeight,norm_mul,
    norm_prod,Nat.cast_mul,Nat.cast_prod,prod_div_distrib,prod_mul_distrib,prod_const]
  ring

def pairFits (G : Stage2Graph.Data) (j d q : ℕ) : Prop :=
  (q.primeFactors.card : ℝ) ≤ 100 * Real.log G.L ∧
    j * G.η ≤ Real.log ((d*q : ℕ):ℝ) ∧ Real.log ((d*q : ℕ):ℝ) < (j+1 : ℕ)*G.η

theorem pair_reindex (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A)
    (j : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ e ∈ G.binPairs j, F e.1 e.2) = ∑ x : G.Tuple, ∑ t ∈ G.Q.powerset,
      if pairFits G j (G.tupleProduct x) (paddingProduct t) then F (G.tupleProduct x) (paddingProduct t)
      else 0 := by
  rw [binPairs,sum_filter, sum_product]
  rw [show G.D = univ.image G.tupleProduct from rfl, sum_image (G.tupleProduct_injective ha).injOn]
  apply sum_congr rfl
  intro x _
  rw [sum_image (G.q_paddingProduct_injOn ha)]
  apply sum_congr rfl
  intro t _
  by_cases hh : pairFits G j (G.tupleProduct x) (paddingProduct t) <;>
    simp only [pairFits] at hh ⊢ <;> simp [hh]

theorem fullDivisibilityMass_retained (h : ModFiveThetaInput) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Stage2Graph.Data) {A : ℝ}, G.L = L → G.Admissible A →
      ∀ f g : ℕ → ℂ, IsOneBoundedMultiplicative f → IsOneBoundedMultiplicative g →
      let r := fun p => ‖f p * g p‖
      effectivePaddingMass G.Q r * (∏ i, effectiveBandMass (G.bands i) r) / 2 ≤
        G.fullDivisibilityMass f g := by
  filter_upwards [effectivePaddingMass_retained h] with L hret G A hL ha f g hf hg r
  have hQ : G.Q = paddingPrimes L 100 1 := by
    rw [ha.2.2.2.2.2.2.1, hL]
    unfold paddingPrimes primesTo
    apply filter_congr
    intro p hp
    simp [(Nat.prime_of_mem_primesLE hp).not_dvd_one]
  let T := G.Q.powerset.filter (fun t : Finset ℕ =>
    (∑ p ∈ t, Real.log p) ≤ 98*G.L ∧ (t.card:ℝ) ≤ 100*Real.log G.L)
  have hR : effectivePaddingMass G.Q r / 2 ≤ ∑ t ∈ T, effectivePaddingWeight t r := by
    dsimp only [T]
    rw [hL,hQ]
    apply hret 1 r (fun _ => norm_nonneg _)
    intro p hp
    rw [← hQ] at hp
    have hp' := (G.q_prime ha hp).1.pos
    dsimp [r]
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg.2.1 p hp')).trans (hf.2.1 p hp')
  let F (x : G.Tuple) (t : Finset ℕ) := tupleWeight G r x * effectivePaddingWeight t r
  have hF (x : G.Tuple) (t : Finset ℕ) : 0 ≤ F x t := by
    dsimp only [F,r,tupleWeight,effectivePaddingWeight]
    apply mul_nonneg <;> apply prod_nonneg <;> intros <;> positivity
  have hη : 0 < G.η := Real.exp_pos _
  have hηbin (x : G.Tuple) {t : Finset ℕ} (ht : t ∈ T) :
      ∃ j ∈ G.bins, pairFits G j (G.tupleProduct x) (paddingProduct t) := by
    obtain ⟨hp,hsize,hdeg⟩ := mem_filter.mp ht
    have htp := mem_powerset.mp hp
    let j := paddingBin G.η (G.tupleProduct x) t
    have hj : j ≤ ⌊100*G.L/G.η⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right
      (by linarith only [G.tuple_log_bound ha x,hsize] :
        Real.log (G.tupleProduct x)+∑ p ∈ t, Real.log p ≤ 100*G.L) hη.le)
    refine ⟨j,mem_Icc.mpr ⟨Nat.zero_le _,hj⟩,?_⟩
    dsimp only [pairFits]
    rw [G.q_paddingFactors ha htp]
    refine ⟨hdeg,?_⟩
    have hd : 0 < G.tupleProduct x := prod_pos fun i _ => (G.tuple_entry_prime ha x i).pos
    simpa [j,paddingProduct] using paddingBin_spec hη hd.ne' t (fun p hp => (G.q_prime ha (htp hp)).1)
  have hbin (x : G.Tuple) (t : Finset ℕ) (ht : t ∈ T) :
      F x t ≤ ∑ j ∈ G.bins, if pairFits G j (G.tupleProduct x) (paddingProduct t) then F x t else 0 := by
    obtain ⟨j,hj,hfit⟩ := hηbin x ht
    simpa only [hfit,↓reduceIte] using single_le_sum (f := fun j =>
      if pairFits G j (G.tupleProduct x) (paddingProduct t) then F x t else 0)
      (fun k _ => by split <;> simp [hF]) hj
  unfold fullDivisibilityMass
  simp_rw [pair_reindex G ha _ (fun d q => u q * ‖f (d*q) * g (d*q)‖ / ((d*q : ℕ) : ℝ))]
  rw [sum_comm]
  rw [← tupleWeight_total]
  calc
    _ = ∑ x : G.Tuple, tupleWeight G r x * (effectivePaddingMass G.Q r / 2) := by rw [← sum_mul]; ring
    _ ≤ ∑ x : G.Tuple, ∑ t ∈ T, F x t := by
      apply sum_le_sum
      intro x _
      change _ ≤ ∑ t ∈ T, tupleWeight G r x * effectivePaddingWeight t r
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hR (prod_nonneg fun i _ => by dsimp [r]; positivity)
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      refine (sum_le_sum (fun t ht => hbin x t ht)).trans ?_
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ =>
        sum_nonneg fun j _ => by split <;> simp [hF])).trans ?_
      apply sum_le_sum
      intro t ht
      apply sum_le_sum
      intro j _
      split
      · rw [G.pairWeight ha f g hf hg x t (mem_powerset.mp ht)]
      · rfl

end
end AllScalesEPSElliott.Stage2Graph.Data

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.MovingCenteringFibers =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.MovingCenteringFibers with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph.Data
open Finset Real DirectedSpectral
open scoped Classical
noncomputable section

def subLabels (G : Stage2Graph.Data) := G.D.biUnion Nat.divisors
def padLabels (G : Stage2Graph.Data) := G.Q.powerset.image paddingProduct
def missingShifts (G : Stage2Graph.Data) (j q d' : ℕ) :=
  G.subLabels.filter fun z => 1 < z ∧ (d'*z,q) ∈ G.binPairs j

theorem partial_divisor_fibers (G : Stage2Graph.Data) (j : ℕ) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ e ∈ G.binPairs j, ∑ t ∈ e.1.divisors.filter (fun t => t ≠ e.1), F e.2 t (e.1/t)) =
      ∑ q ∈ G.padLabels, ∑ t ∈ G.subLabels, ∑ z ∈ G.missingShifts j q t, F q t z := by
  let S := (G.binPairs j).sigma (fun e => e.1.divisors.filter (fun t => t ≠ e.1))
  let T := (G.padLabels ×ˢ G.subLabels).sigma (fun u => G.missingShifts j u.1 u.2)
  rw [sum_sigma',← sum_product',sum_sigma']
  change (∑ x ∈ S,F x.1.2 x.2 (x.1.1/x.2)) = ∑ y ∈ T,F y.1.1 y.1.2 y.2
  let forward (x : (e : ℕ × ℕ) × ℕ) : (u : ℕ × ℕ) × ℕ := ⟨(x.1.2,x.2),x.1.1/x.2⟩
  let back (y : (u : ℕ × ℕ) × ℕ) : (e : ℕ × ℕ) × ℕ := ⟨(y.1.2*y.2,y.1.1),y.1.2⟩
  have bleft (x : (e : ℕ × ℕ) × ℕ) (hx : x ∈ S) : back (forward x)=x := by
    obtain ⟨⟨d,q⟩,t⟩ := x
    have hh := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hx).2).1
    simp [forward,back,Nat.mul_div_cancel' hh]
  apply sum_bij (fun x _ => forward x)
  · rintro ⟨⟨d,q⟩,t⟩ hx
    obtain ⟨he,ht⟩ := mem_sigma.mp hx
    obtain ⟨ht,hne⟩ := mem_filter.mp ht
    obtain ⟨htd,hd⟩ := Nat.mem_divisors.mp ht
    obtain ⟨hdD,hq⟩ := mem_product.mp (mem_filter.mp he).1
    change t ≠ d at hne
    change t ∣ d at htd
    change t ∈ d.divisors at ht
    change d ≠ 0 at hd
    have htd' : t*(d/t)=d := Nat.mul_div_cancel' htd
    have hz : 1 < d/t := by
      have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) htd) (Nat.pos_of_mem_divisors ht)
      by_contra! hn
      exact hne (by simpa [show d/t=1 by omega] using htd')
    apply mem_sigma.mpr
    refine ⟨mem_product.mpr ⟨hq,mem_biUnion.mpr ⟨d,hdD,ht⟩⟩,mem_filter.mpr ⟨?_,hz,?_⟩⟩
    · apply mem_biUnion.mpr
      exact ⟨d,hdD,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd htd,hd⟩⟩
    · simpa only [forward,htd'] using he
  · intro x hx y hy h
    exact (bleft x hx).symm.trans ((congrArg back h).trans (bleft y hy))
  · rintro ⟨⟨q,t⟩,z⟩ hy
    obtain ⟨hqt,hz⟩ := mem_sigma.mp hy
    obtain ⟨_,hzpos,he⟩ := mem_filter.mp hz
    change 1 < z at hzpos
    have htpos : 0 < t := by
      obtain ⟨d,_,ht⟩ := mem_biUnion.mp (mem_product.mp hqt).2
      exact Nat.pos_of_mem_divisors ht
    refine ⟨⟨(t*z,q),t⟩,mem_sigma.mpr ⟨he,mem_filter.mpr ⟨?_,?_⟩⟩,?_⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_right ..,(Nat.mul_pos htpos (by omega)).ne'⟩
    · exact ne_of_lt (by simpa using Nat.mul_lt_mul_of_pos_left hzpos htpos)
    · simp [forward,Nat.mul_div_cancel_left _ htpos]
  · intro _ _
    rfl

theorem untilted_bin_mass_upper (G : Stage2Graph.Data) {A : ℝ} (ha : G.Admissible A) :
    (∑ j ∈ G.bins, ∑ e ∈ G.binPairs j, u e.2/((e.1*e.2:ℕ):ℝ)) ≤ G.S*G.V := by
  let f (_ : ℕ) : ℂ := 1
  have hf : IsOneBoundedMultiplicative f := by simp [IsOneBoundedMultiplicative,f]
  let r (_ : ℕ) : ℝ := 1
  let F (x : G.Tuple) (t : Finset ℕ) := tupleWeight G r x*effectivePaddingWeight t r
  have pairEq (x : G.Tuple) (t : Finset ℕ) (ht : t ∈ G.Q.powerset) :
      u (paddingProduct t)/((G.tupleProduct x*paddingProduct t : ℕ):ℝ) = F x t := by
    simpa only [f,one_mul,norm_one,mul_one,F,r] using G.pairWeight ha f f hf hf x t (mem_powerset.mp ht)
  have hu (x : G.Tuple) (t : Finset ℕ) {i j : ℕ} (hi : pairFits G i (G.tupleProduct x) (paddingProduct t))
      (hj : pairFits G j (G.tupleProduct x) (paddingProduct t)) : i=j := by
    have he : 0 < G.η := exp_pos _
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hm := mul_le_mul_of_nonneg_right (by exact_mod_cast h : (↑(i+1):ℝ) ≤ j) he.le
      exact (not_lt_of_ge (hm.trans hj.2.1)) hi.2.2
    · have hm := mul_le_mul_of_nonneg_right (by exact_mod_cast h : (↑(j+1):ℝ) ≤ i) he.le
      exact (not_lt_of_ge (hm.trans hi.2.1)) hj.2.2
  have hmono (x : G.Tuple) (t : Finset ℕ) (ht : t ∈ G.Q.powerset) :
      (∑ j ∈ G.bins, if pairFits G j (G.tupleProduct x) (paddingProduct t) then
        u (paddingProduct t)/((G.tupleProduct x*paddingProduct t:ℕ):ℝ) else 0) ≤ F x t := by
    rw [pairEq x t ht]
    by_cases h : ∃ j ∈ G.bins, pairFits G j (G.tupleProduct x) (paddingProduct t)
    · obtain ⟨j,hj,hfit⟩ := h
      rw [sum_eq_single_of_mem j hj (fun i _ hij => ite_eq_right (fun hi => hij (hu x t hi hfit))),ite_eq_left hfit]
    · rw [sum_eq_zero fun j hj => ite_eq_right fun hj' => h ⟨j,hj,hj'⟩,← pairEq x t ht]
      unfold u
      positivity
  simp_rw [pair_reindex G ha _ (fun d q => u q/((d*q:ℕ):ℝ))]
  rw [sum_comm]
  calc
    _ ≤ ∑ x : G.Tuple, ∑ t ∈ G.Q.powerset, F x t := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      exact sum_le_sum (hmono x)
    _ = _ := by
      change (∑ x : G.Tuple, ∑ t ∈ G.Q.powerset, tupleWeight G r x*effectivePaddingWeight t r) = _
      simp_rw [← mul_sum]
      rw [← sum_mul,← effectivePaddingMass_eq_sum,tupleWeight_total,mul_comm]
      simp [effectivePaddingMass,effectiveBandMass,r,S,V,one_div]

end
end AllScalesEPSElliott.Stage2Graph.Data
