import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticBilinearTwist

/- Adapting the split-prime argument of OpenAI, The additive indecomposability of
   the primes, §3. We use the public OAI.Ostmann population, collision and
   Page exclusion theorems. A common residue may occur on both sides, but
   distinct cross differences have no common prime divisor. -/

namespace E432
open OAI.Ostmann Filter Finset

private def rootsSeparated (S T : Finset ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ x ∈ S, ∀ y ∈ T, ∀ x' ∈ S, ∀ y' ∈ T,
    (p : ℤ) ∣ x-y → (p : ℤ) ∣ x'-y' → x-y = x'-y'

private theorem roots_cancel_mod {p m : ℕ} [Fact p.Prime] (hpm : ¬ p ∣ m)
    {h x y : ℤ} (he : ((((m : ℤ) * x - h : ℤ) : ZMod p)) = (((m : ℤ) * y - h : ℤ) : ZMod p)) :
    (p : ℤ) ∣ x-y := by
  have hpm' : (m : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr hpm
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub y x p).mp
  apply mul_left_cancel₀ hpm'
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at he
  exact (sub_left_inj.mp he).symm

private theorem roots_common_zero {p m : ℕ} [Fact p.Prime] (hpm : ¬ p ∣ m)
    {h x y u v : ℤ} {a b : ℕ}
    (hx : u * (a : ℤ)^2 = (m : ℤ)*x - h)
    (hy : v * (b : ℤ)^2 = (m : ℤ)*y - h)
    (hu : p ∣ u.natAbs) (hv : p ∣ v.natAbs) :
    (p : ℤ) ∣ x-y := by
  apply roots_cancel_mod hpm (h := h)
  rw [← hx, ← hy]
  have zu := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr (Int.natCast_dvd.mpr hu)
  have zv := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mpr (Int.natCast_dvd.mpr hv)
  simp only [Int.cast_mul, zu, zv, zero_mul]

private theorem roots_kernel_coprime {S T : Finset ℤ} {f g : ℤ → ℤ} {r s : ℤ → ℕ}
    {m : ℕ} {h : ℤ} (hred : h.natAbs.Coprime m)
    (hS : ∀ x ∈ S, f x * (r x : ℤ) ^ 2 = (m : ℤ) * x - h)
    (hT : ∀ y ∈ T, g y * (s y : ℤ) ^ 2 = (m : ℤ) * y - h)
    (hsep : rootsSeparated S T) {x y : ℤ} (hx : x ∈ S) (hy : y ∈ T)
    (hcard : 1 < (S.filter fun z => f z = f x).card) :
    (f x).natAbs.Coprime (g y).natAbs := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hu hv
  let : Fact p.Prime := ⟨hp⟩
  have hpm := kernel_prime_not_dvd_denominator m h x (f x) (r x) hred (hS x hx) hp hu
  obtain ⟨x', hx', hne⟩ := Finset.exists_mem_ne hcard x
  obtain ⟨hx'S, hfx'⟩ := Finset.mem_filter.mp hx'
  have hu' : p ∣ (f x').natAbs := hfx'.symm ▸ hu
  have e := roots_common_zero hpm (hS x hx) (hT y hy) hu hv
  have e' := roots_common_zero hpm (hS x' hx'S) (hT y hy) hu' hv
  exact hne (sub_left_inj.mp (hsep p hp x' hx'S y hy x hx y hy e' e))

private theorem roots_match {p m : ℕ} [Fact p.Prime] (hpm : ¬ p ∣ m)
    {h x y u v : ℤ} {a b : ℕ} {c : ZMod p}
    (hx : u * (a : ℤ)^2 = (m : ℤ)*x - h)
    (hy : v * (b : ℤ)^2 = (m : ℤ)*y - h)
    (hc : (u : ZMod p) * c^2 = (v : ZMod p))
    (hab : (a : ZMod p) = c * (b : ZMod p)) :
    (p : ℤ) ∣ x-y := by
  apply roots_cancel_mod hpm (h := h)
  rw [← hx, ← hy]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, hab, mul_pow, ← mul_assoc, hc]

private theorem roots_inj {p m : ℕ} [Fact p.Prime] (hpm : ¬ p ∣ m)
    {S T : Finset ℤ} {r s : ℤ → ℕ} {h u v : ℤ} {c : ZMod p}
    (hS : ∀ x ∈ S, u * (r x : ℤ) ^ 2 = (m : ℤ) * x - h)
    (hT : ∀ y ∈ T, v * (s y : ℤ) ^ 2 = (m : ℤ) * y - h)
    (hc : (u : ZMod p) * c^2 = (v : ZMod p))
    (hsep : rootsSeparated S T)
    {a a' b : ℕ}
    (ha : a ∈ kernelRootPopulation S r)
    (ha' : a' ∈ kernelRootPopulation S r)
    (hb : b ∈ kernelRootPopulation T s)
    (hab : (a : ZMod p) = c * (b : ZMod p))
    (ha'b : (a' : ZMod p) = c * (b : ZMod p)) : a = a' := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have e := roots_match hpm (hS x hx) (hT y hy) hc hab
  have e' := roots_match hpm (hS x' hx') (hT y hy) hc ha'b
  have he := hsep p Fact.out x hx y hy x' hx' y hy e e'
  exact congrArg r (sub_left_inj.mp he)

private theorem roots_scaled_mono {V S : Finset ℕ} (hVS : V ⊆ S)
    (hV : V.Nonempty) (hS : S.Nonempty) (p : ℕ) :
    ((V.card : ℝ) / S.card)^2 * uniformResidueCollision V p ≤ uniformResidueCollision S p := by
  have hV' : 0 < (V.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV)
  have hS' : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  unfold uniformResidueCollision
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro r _
  rw [← mul_pow]
  simp only [residueMass, fiberMass, Finset.sum_const, nsmul_eq_mul]
  have hcount : (((V.filter fun a => a % p = r).card) : ℝ) ≤
      ((S.filter fun a => a % p = r).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hVS))
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ = (((V.filter fun a => a % p = r).card) : ℝ) * (1 / S.card) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

private theorem roots_scaled_loss {a t p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (ht : 0 ≤ t) (hta : t ≤ a) (h : a ≤ t + p) :
    4 / p ≤ (t/a)^2 * (4/p) + 8/a := by
  have he : (a-t)*(a+t) ≤ p*(2*a) :=
    mul_le_mul (by linarith only [h]) (by linarith only [hta]) (by positivity) hp.le
  field_simp
  nlinarith only [he]

private theorem roots_scaled_bound {p : ℕ} [Fact p.Prime]
    {S T : Finset ℕ} (hS : S.Nonempty) (hT : T.Nonempty)
    (c : ZMod p) (hc : c ≠ 0)
    (hu : ∀ a ∈ S, ∀ a' ∈ S, ∀ b ∈ T,
      (a : ZMod p) = c * (b : ZMod p) → (a' : ZMod p) = c * (b : ZMod p) → a = a') :
    4 / (p : ℝ) ≤ uniformResidueCollision S p + 8 / S.card + uniformResidueCollision T p := by
  let W : Finset (ZMod p) := T.image fun b : ℕ => c * (b : ZMod p)
  let U := S.filter fun a : ℕ => (a : ZMod p) ∈ W
  let V := S.filter fun a : ℕ => (a : ZMod p) ∉ W
  have huCard : U.card ≤ p := by
    have hi : Set.InjOn (fun a : ℕ => (a : ZMod p)) (↑U : Set ℕ) := by
      intro a ha a' ha' hh
      obtain ⟨haS, haw⟩ := Finset.mem_filter.mp ha
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp haw
      exact hu a haS a' (Finset.mem_filter.mp ha').1 b hb hba.symm (hh.symm.trans hba.symm)
    calc
      _ = (U.image fun a : ℕ => (a : ZMod p)).card := (Finset.card_image_of_injOn hi).symm
      _ ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
      _ = p := ZMod.card p
  have htot : U.card + V.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun a : ℕ => (a : ZMod p) ∈ W)
  have hVS : V ⊆ S := Finset.filter_subset _ _
  have hv : (V.card : ℝ) ≤ S.card := Nat.cast_le.mpr (Finset.card_le_card hVS)
  have hs : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hlarge : (S.card : ℝ) ≤ V.card + (p : ℝ) := by
    exact_mod_cast (show S.card ≤ V.card + p by omega)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have ht : 0 ≤ uniformResidueCollision T p :=
    le_trans (by positivity) (uniformResidueCollision_lower T hT hp)
  have hloss := roots_scaled_loss hs hp' (Nat.cast_nonneg V.card) hv hlarge
  by_cases hn : V.Nonempty
  · have hdis : Disjoint (V.image (fun a : ℕ => (a : ZMod p))) W := by
      apply Finset.disjoint_left.mpr
      intro z hz hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp ha).2 hw
    have hraw := uniformResidueCollision_lower_of_scaled_disjoint V T hn hT c hc hdis
    have hh := mul_le_mul_of_nonneg_left hraw (sq_nonneg ((V.card : ℝ) / S.card))
    rw [mul_add] at hh
    have hle : ((V.card : ℝ)/S.card)^2 ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hs).mpr hv)
    have hT' := mul_le_mul_of_nonneg_right hle ht
    have hV' := roots_scaled_mono hVS hn hS p
    linarith only [hloss, hh, hT', hV']
  · have hv0 : V.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    rw [hv0] at hloss
    simp only [Nat.cast_zero, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_mul, zero_add] at hloss
    have hs' : 0 ≤ uniformResidueCollision S p :=
      le_trans (by positivity) (uniformResidueCollision_lower S hS hp)
    linarith only [hloss, ht, hs']

private theorem roots_split_scaled {P : Finset ℕ} {p m : ℕ} (hp : p.Prime)
    {S T : Finset ℤ} {r s : ℤ → ℕ} {h u v : ℤ}
    (hS : ∀ x ∈ S, u * (r x : ℤ) ^ 2 = (m : ℤ) * x - h)
    (hT : ∀ y ∈ T, v * (s y : ℤ) ^ 2 = (m : ℤ) * y - h)
    (hsep : rootsSeparated S T)
    (hs : (kernelRootPopulation S r).Nonempty) (ht : (kernelRootPopulation T s).Nonempty)
    (hsplit : p ∈ quadraticSplitPrimes P m u v) :
    4 / (p : ℝ) ≤ uniformResidueCollision (kernelRootPopulation S r) p +
      8 / (kernelRootPopulation S r).card + uniformResidueCollision (kernelRootPopulation T s) p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hpm, hpu, hpv⟩ := quadratic_split_avoid P m u v hsplit
  obtain ⟨c, hc⟩ := exists_quadratic_split_root u v hp hpu (Finset.mem_filter.mp hsplit).2.2
  have hc0 : c ≠ 0 := by
    intro hzero
    have hv0 : (v : ZMod p) = 0 := by rw [← hc, hzero]; simp
    exact hpv (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv0))
  apply roots_scaled_bound hs ht c hc0
  intro a ha a' ha' b hb e e'
  exact roots_inj hpm hS hT hc hsep ha ha' hb e e'

private theorem roots_weighted {P R U V : Finset ℕ} (hU : U.Nonempty) (hV : V.Nonempty)
    (hRP : R ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (hsplit : ∀ p ∈ R, 4 / (p : ℝ) ≤ uniformResidueCollision U p +
      8 / U.card + uniformResidueCollision V p)
    {D : ℕ} (hD : 1 ≤ D)
    (huD : ∀ x ∈ U, ∀ y ∈ U, Nat.dist x y ≤ D)
    (hvD : ∀ x ∈ V, ∀ y ∈ V, Nat.dist x y ≤ D) :
    2 * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) +
      2 * (∑ p ∈ R, Real.log (p : ℝ) / (p : ℝ)) ≤
    2 * Real.log (D : ℝ) +
      (1 / (U.card : ℝ) + 1 / (V.card : ℝ)) * ∑ p ∈ P, Real.log (p : ℝ) +
      (8 / (U.card : ℝ)) * ∑ p ∈ P, Real.log (p : ℝ) := by
  have hbase : ∀ p ∈ P, 2 / (p : ℝ) ≤ uniformResidueCollision U p +
      8 / U.card + uniformResidueCollision V p := by
    intro p hp
    have h₁ := uniformResidueCollision_lower U hU (hP p hp).pos
    have h₂ := uniformResidueCollision_lower V hV (hP p hp).pos
    have h₃ : 0 ≤ 8 / (U.card : ℝ) := by positivity
    rw [show 2 / (p : ℝ) = 1 / (p : ℝ) + 1 / (p : ℝ) by ring]
    linarith only [h₁,h₂,h₃]
  have hh := split_collision_lower_bound P R
    (fun p => uniformResidueCollision U p + 8 / U.card) (uniformResidueCollision V)
    hRP hP hbase hsplit
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hh
  have h₁ := uniformResidueCollision_upper P U hU D hD hP huD
  have h₂ := uniformResidueCollision_upper P V hV D hD hP hvD
  linarith only [hh,h₁,h₂]

private theorem roots_error {Q a : ℕ} (hQ : 0 < Q) (ha : Q ≤ a) :
    (8 / (a : ℝ)) * ∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) ≤ 8 * Real.log 4 := by
  have hθ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Q)
  rw [Chebyshev.theta_eq_sum_primesLE, Nat.floor_natCast] at hθ
  have hle : (Q : ℝ) ≤ a := Nat.cast_le.mpr ha
  have hap : (0 : ℝ) < a := Nat.cast_pos.mpr (hQ.trans_le ha)
  calc
    _ ≤ (8 / (a : ℝ)) * (Real.log 4 * Q) :=
      mul_le_mul_of_nonneg_left hθ (by positivity)
    _ ≤ (8 / (a : ℝ)) * (Real.log 4 * a) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hle (Real.log_nonneg (by norm_num))) (by positivity)
    _ = 8 * Real.log 4 := by field_simp

private theorem roots_contradiction {Q D : ℕ} {R U V : Finset ℕ}
    (hQ : 0 < Q) (hU : Q ≤ U.card) (hV : Q ≤ V.card)
    (hR : R ⊆ Nat.primesLE Q)
    (hsplit : ∀ p ∈ R, 4 / (p : ℝ) ≤ uniformResidueCollision U p +
      8 / U.card + uniformResidueCollision V p)
    (hD : 1 ≤ D)
    (huD : ∀ x ∈ U, ∀ y ∈ U, Nat.dist x y ≤ D)
    (hvD : ∀ x ∈ V, ∀ y ∈ V, Nat.dist x y ≤ D)
    {L η C : ℝ} (hL : 0 ≤ L) (hη : η ≤ 1 / 1000)
    (hM : MertensLowerBound C)
    (hlogQ : (1/2 - 5*η) * L - 1 ≤ Real.log (Q : ℝ))
    (hsum : (3 / 100 : ℝ) * L ≤ ∑ p ∈ R, Real.log p / (p : ℝ))
    (hbudget : 2 * Real.log (D : ℝ) +
      (1 / (U.card : ℝ) + 1 / (V.card : ℝ)) * ∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) ≤
        (101 / 100 : ℝ) * L)
    (hlarge : 50 * (C + 1 + 4 * Real.log 4) < L) : False := by
  have hP : ∀ p ∈ Nat.primesLE Q, p.Prime := fun _ h => (Nat.mem_primesLE.mp h).2
  have hh := roots_weighted (Finset.card_pos.mp (hQ.trans_le hU))
    (Finset.card_pos.mp (hQ.trans_le hV)) hR hP hsplit hD huD hvD
  have hθ := roots_error hQ hU
  have hm := hM Q hQ
  have he := mul_le_mul_of_nonneg_right hη hL
  linarith only [hh, hθ, hm, he, hlogQ, hsum, hbudget, hlarge]

private theorem roots_population_assemble (S T : Finset ℤ) (r s : ℤ → ℕ)
    (m : ℕ) (h u v : ℤ) (L η C : ℝ) (D Q : ℕ)
    (hm : 0 < m) (hu : u ≠ 0) (hv : v ≠ 0)
    (hS : ∀ x ∈ S, u * (r x : ℤ) ^ 2 = (m : ℤ) * x - h)
    (hT : ∀ y ∈ T, v * (s y : ℤ) ^ 2 = (m : ℤ) * y - h)
    (hsS : ∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ Real.exp L)
    (hsT : ∀ x ∈ T, ∀ y ∈ T, |((x - y : ℤ) : ℝ)| ≤ Real.exp L)
    (hsep : rootsSeparated S T)
    (hL : 0 ≤ L) (hη : η ≤ 1 / 1000) (hM : MertensLowerBound C)
    (hD : 1 ≤ D) (hQ : 0 < Q) (hcS : Q ≤ S.card) (hcT : Q ≤ T.card)
    (hdS : Real.sqrt ((m : ℝ) * Real.exp L / |(u : ℝ)|) ≤ D)
    (hdT : Real.sqrt ((m : ℝ) * Real.exp L / |(v : ℝ)|) ≤ D)
    (hlogQ : (1/2 - 5*η) * L - 1 ≤ Real.log (Q : ℝ))
    (hsum : (3 / 100 : ℝ) * L ≤
      ∑ p ∈ quadraticSplitPrimes (Nat.primesLE Q) m u v, Real.log p / (p : ℝ))
    (hbudget : 2 * Real.log (D : ℝ) +
      (1 / (S.card : ℝ) + 1 / (T.card : ℝ)) * ∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) ≤
        (101 / 100 : ℝ) * L)
    (hlarge : 50 * (C + 1 + 4 * Real.log 4) < L) : False := by
  let U := kernelRootPopulation S r
  let V := kernelRootPopulation T s
  let R := quadraticSplitPrimes (Nat.primesLE Q) m u v
  have huCard : U.card = S.card := kernelRootPopulation_card S r m hm h u hS
  have hvCard : V.card = T.card := kernelRootPopulation_card T s m hm h v hT
  have hU : Q ≤ U.card := huCard.symm ▸ hcS
  have hV : Q ≤ V.card := hvCard.symm ▸ hcT
  have hsub : R ⊆ Nat.primesLE Q := Finset.filter_subset _ _
  have hsplit : ∀ p ∈ R, 4 / (p : ℝ) ≤ uniformResidueCollision U p +
      8 / U.card + uniformResidueCollision V p := by
    intro p hp
    exact roots_split_scaled (Nat.mem_primesLE.mp (hsub hp)).2 hS hT hsep
      (Finset.card_pos.mp (hQ.trans_le hU)) (Finset.card_pos.mp (hQ.trans_le hV)) hp
  have huD := kernelRootPopulation_diameter S r m D h u hu (Real.exp L) hS hsS hdS
  have hvD := kernelRootPopulation_diameter T s m D h v hv (Real.exp L) hT hsT hdT
  exact roots_contradiction hQ hU hV hsub hsplit hD huD hvD hL hη hM hlogQ hsum
    (by rw [huCard, hvCard]; exact hbudget) hlarge

private theorem roots_page_less (L a B : ℝ) (hL : 1 ≤ L) (hlarge : B / (a/2)^2 < L)
    (ha : 0 < a) {s t : ℕ}
    (hs : (a/2) * Real.exp (L/2) / L^6 ≤ s)
    (ht : (a/2) * Real.exp (L/2) / L^6 ≤ t) :
    B * (Real.exp L / L ^ (40 : ℕ)) < (s : ℝ) * t := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have h₁ := (div_lt_iff₀ (by positivity : 0 < (a/2)^2)).mp hlarge
  have h₂ : B < L^28 * (a/2)^2 :=
    lt_of_lt_of_le h₁ (mul_le_mul_of_nonneg_right (le_self_pow₀ hL (by decide)) (sq_nonneg _))
  have he : Real.exp L = Real.exp (L/2) * Real.exp (L/2) := by
    rw [← Real.exp_add, add_halves]
  calc
    _ < (L^28 * (a/2)^2) * (Real.exp L / L^40) :=
      mul_lt_mul_of_pos_right h₂ (by positivity)
    _ = ((a/2) * Real.exp (L/2) / L^6) * ((a/2) * Real.exp (L/2) / L^6) := by
      rw [he]
      field_simp
    _ ≤ (s : ℝ) * t := mul_le_mul hs ht (by positivity) (by positivity)

private theorem roots_select (P : PublishedProgressionInput) (Q₀ Q : ℕ) (L η a B : ℝ)
    (S T : Finset ℤ) (f g : ℤ → ℤ) (r s : ℤ → ℕ) (m : ℕ) (h : ℤ)
    (hL : 1 ≤ L) (ha : 0 < a) (hlarge : B / (a/2)^2 < L) (hQ : 1 < Q)
    (hm : 0 < m) (hmupper : (m : ℝ) ≤ Real.exp (η * L)) (hred : h.natAbs.Coprime m)
    (hS : ∀ x ∈ S, f x ≠ 0 ∧ Squarefree (f x).natAbs ∧
      f x * (r x : ℤ) ^ 2 = (m : ℤ) * x - h)
    (hT : ∀ y ∈ T, g y ≠ 0 ∧ Squarefree (g y).natAbs ∧
      g y * (s y : ℤ) ^ 2 = (m : ℤ) * y - h)
    (hsS : ∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ Real.exp L)
    (hsT : ∀ x ∈ T, ∀ y ∈ T, |((x - y : ℤ) : ℝ)| ≤ Real.exp L)
    (hsep : rootsSeparated S T)
    (hU : (a / 2) * Real.exp (L / 2) / L ^ 6 ≤
      (populatedKernelPoints S f (fun u => |(u : ℝ)| ≤ Real.exp (η * L)) Q).card)
    (hV : (a / 2) * Real.exp (L / 2) / L ^ 6 ≤
      (populatedKernelPoints T g (fun u => |(u : ℝ)| ≤ Real.exp (η * L)) Q).card)
    (hdecay : ∀ (U V : Finset ℤ) (f g : ℤ → ℤ) (r s : ℤ → ℕ) (m : ℕ) (h : ℤ),
      0 < m → (m : ℝ) ≤ Real.exp (η * L) →
      (∀ x ∈ U, f x ≠ 0) → (∀ y ∈ V, g y ≠ 0) →
      h.natAbs.Coprime m →
      (∀ x ∈ U, f x * (r x : ℤ) ^ 2 = (m : ℤ) * x - h) →
      (∀ y ∈ V, g y * (s y : ℤ) ^ 2 = (m : ℤ) * y - h) →
      (∀ x ∈ U, ∀ y ∈ U, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
      (∀ x ∈ V, ∀ y ∈ V, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
      (∀ x ∈ U, ∀ y ∈ V, (f x).natAbs.Coprime (g y).natAbs) →
      (((U.product V).filter fun z =>
        f z.1 * g z.2 ∈ pageKernelExclusion P Q₀ (L ^ (100 : ℕ))).card : ℝ) ≤
        B * (Real.exp L / L ^ (40 : ℕ))) :
    ∃ (u v : ℤ) (X Y : Finset ℤ),
      u ≠ 0 ∧ v ≠ 0 ∧ Squarefree (u*v).natAbs ∧
      (u.natAbs : ℝ) ≤ Real.exp (η * L) ∧ (v.natAbs : ℝ) ≤ Real.exp (η * L) ∧
      u*v ∉ pageKernelExclusion P Q₀ (L ^ (100 : ℕ)) ∧
      X ⊆ S ∧ Y ⊆ T ∧ Q ≤ X.card ∧ Q ≤ Y.card ∧
      (∀ x ∈ X, u * (r x : ℤ) ^ 2 = (m : ℤ) * x - h) ∧
      (∀ y ∈ Y, v * (s y : ℤ) ^ 2 = (m : ℤ) * y - h) := by
  let A := fun u : ℤ => |(u : ℝ)| ≤ Real.exp (η * L)
  let U := populatedKernelPoints S f A Q
  let V := populatedKernelPoints T g A Q
  have hUS : U ⊆ S := populatedKernelPoints_subset S f A Q
  have hVT : V ⊆ T := populatedKernelPoints_subset T g A Q
  have eS : ∀ x ∈ S, f x * (r x : ℤ) ^ 2 = (m : ℤ) * x - h :=
    fun x hx => (hS x hx).2.2
  have eT : ∀ y ∈ T, g y * (s y : ℤ) ^ 2 = (m : ℤ) * y - h :=
    fun y hy => (hT y hy).2.2
  have hcop : ∀ x ∈ U, ∀ y ∈ V, (f x).natAbs.Coprime (g y).natAbs := by
    intro x hx y hy
    have hh := populatedKernelPoints_fiber S f A Q (Finset.mem_image_of_mem f hx)
    exact roots_kernel_coprime hred eS eT hsep (hUS hx) (hVT hy) (hQ.trans_le hh.2.1)
  have hbad := hdecay U V f g r s m h hm hmupper
    (fun x hx => (hS x (hUS hx)).1) (fun y hy => (hT y (hVT hy)).1) hred
    (fun x hx => eS x (hUS hx)) (fun y hy => eT y (hVT hy))
    (fun x hx y hy => hsS x (hUS hx) y (hUS hy))
    (fun x hx y hy => hsT x (hVT hx) y (hVT hy)) hcop
  obtain ⟨x, hx, y, hy, he⟩ := exists_nonexceptional_endpoint_pair U V f g
    (fun z => z ∈ pageKernelExclusion P Q₀ (L ^ (100 : ℕ))) _ hbad
    (roots_page_less L a B hL hlarge ha hU hV)
  obtain ⟨hfx, hcx, _⟩ := populatedKernelPoints_fiber S f A Q (Finset.mem_image_of_mem f hx)
  obtain ⟨hgy, hcy, _⟩ := populatedKernelPoints_fiber T g A Q (Finset.mem_image_of_mem g hy)
  have hsf : Squarefree (f x * g y).natAbs := by
    rw [Int.natAbs_mul, Nat.squarefree_mul (hcop x hx y hy)]
    exact ⟨(hS x (hUS hx)).2.1, (hT y (hVT hy)).2.1⟩
  refine ⟨f x, g y, S.filter fun z => f z = f x, T.filter fun z => g z = g y,
    (hS x (hUS hx)).1, (hT y (hVT hy)).1, hsf, ?_, ?_, he,
    Finset.filter_subset _ _, Finset.filter_subset _ _, hcx, hcy, ?_, ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    exact hfx
  · rw [Nat.cast_natAbs, Int.cast_abs]
    exact hgy
  · intro z hz
    obtain ⟨hzS, heq⟩ := Finset.mem_filter.mp hz
    rw [← heq]
    exact eS z hzS
  · intro z hz
    obtain ⟨hzT, heq⟩ := Finset.mem_filter.mp hz
    rw [← heq]
    exact eT z hzT

theorem few_kernel_populations_impossible_coprime (P : PublishedProgressionInput)
    (H : PublishedRealZeroInput P) (hSiegel : PublishedSiegelBound)
    (C : ℝ) (hM : MertensLowerBound C) (a : ℝ) (ha : 0 < a) :
    ∃ η L₀ : ℝ, 0 < η ∧ η ≤ 1 / 1000 ∧ 0 < L₀ ∧
      ∀ L : ℝ, L₀ ≤ L → ∀ (S T : Finset ℤ) (f g : ℤ → ℤ)
        (r s : ℤ → ℕ) (m : ℕ) (h : ℤ),
        0 < m → (m : ℝ) ≤ Real.exp (η * L) → h.natAbs.Coprime m →
        ((S.image f).card : ℝ) ≤ Real.exp (3 * (η / 100) * L) →
        ((T.image g).card : ℝ) ≤ Real.exp (3 * (η / 100) * L) →
        (∀ x ∈ S, f x ≠ 0 ∧ Squarefree (f x).natAbs ∧
          f x * (r x : ℤ) ^ 2 = (m : ℤ) * x - h) →
        (∀ y ∈ T, g y ≠ 0 ∧ Squarefree (g y).natAbs ∧
          g y * (s y : ℤ) ^ 2 = (m : ℤ) * y - h) →
        (∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
        (∀ x ∈ T, ∀ y ∈ T, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
        (∀ p : ℕ, p.Prime → ∀ x ∈ S, ∀ y ∈ T, ∀ x' ∈ S, ∀ y' ∈ T,
          (p : ℤ) ∣ x-y → (p : ℤ) ∣ x'-y' → x-y = x'-y') →
        a * Real.exp (L / 2) / L ^ 6 ≤ S.card →
        a * Real.exp (L / 2) / L ^ 6 ≤ T.card → False := by
  obtain ⟨η, Ls, hη, hηU, _, hsupply⟩ := quadratic_split_supply P H hSiegel
  obtain ⟨B, Lp, _, _, hdecay⟩ := exists_page_population_decay
  obtain ⟨Lt, hretain⟩ := eventually_atTop.mp (eventual_populated_kernel_retention
    η (η/100) a hη hηU (by positivity) le_rfl ha)
  let L₀ := max 1000 (max Ls (max Lp (max Lt
    (max (B / (a/2)^2 + 1) (50 * (C + 1 + 4 * Real.log 4) + 1)))))
  have hpos : 0 < L₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1000) (le_max_left _ _)
  refine ⟨η, L₀, hη, hηU, hpos, ?_⟩
  intro L hL S T f g r s m h hm hmupper hred hcS hcT hS hT hsS hsT hsep hcardS hcardT
  dsimp only [L₀] at hL
  simp only [max_le_iff] at hL
  obtain ⟨hL, hLs, hLp, hLt, hLB, hLC⟩ := hL
  have hL' : 100 ≤ L := by linarith only [hL]
  have hL₁ : 1 ≤ L := by linarith only [hL]
  have hL₀ : 0 ≤ L := by linarith only [hL]
  have hB : B / (a/2)^2 < L := by linarith only [hLB]
  have hC : 50 * (C + 1 + 4 * Real.log 4) < L := by linarith only [hLC]
  obtain ⟨hQ, hq⟩ := kernelSplitCutoff_bounds η L hηU hL'
  have hQ₂ : 1 < kernelSplitCutoff η L := by
    by_contra! hle
    have hQ₁ : kernelSplitCutoff η L = 1 := by omega
    rw [hQ₁, Nat.cast_one, Real.log_one] at hq
    linarith only [hq,hL]
  have hU := hretain L hLt S f r m h hm hmupper hred hcS
    (fun x hx => (hS x hx).2.2) hsS hcardS
  have hV := hretain L hLt T g s m h hm hmupper hred hcT
    (fun y hy => (hT y hy).2.2) hsT hcardT
  obtain ⟨u,v,X,Y,hu,hv,hsf,hule,hvle,hpage,hXS,hYT,hx,hy,hrx,hry⟩ :=
    roots_select P (kernelConductorCutoff η L) (kernelSplitCutoff η L) L η a B
      S T f g r s m h hL₁ ha hB hQ₂ hm hmupper hred hS hT hsS hsT hsep hU hV
      (hdecay P _ L η hLp hηU)
  obtain ⟨hsize,hD0,hd,hDlog⟩ :=
    small_kernel_product_bounds η L m u v hm hu hv hL hηU hmupper hule hvle
  have hmass := hsupply L hLs (u*v) _ hsf (mul_ne_zero hu hv) hsize hD0 hd hDlog hpage
  have hdia := (naturalRootDiameter_bounds m L η hm hL₀ hmupper).1
  have hbudget := root_population_collision_budget m _ X.card Y.card L η hm hQ
    hL hηU hmupper hx hy
  have hxy : rootsSeparated X Y := fun p hp x hx' y hy' x' hx'' y' hy'' =>
    hsep p hp x (hXS hx') y (hYT hy') x' (hXS hx'') y' (hYT hy'')
  exact roots_population_assemble X Y r s m h u v L η C _ _ hm hu hv hrx hry
    (fun x ha y hb => hsS x (hXS ha) y (hXS hb))
    (fun x ha y hb => hsT x (hYT ha) y (hYT hb)) hxy hL₀ hηU hM hdia hQ hx hy
    (naturalRootDiameter_dominates m L u hm hu)
    (naturalRootDiameter_dominates m L v hm hv)
    (kernelSplitCutoff_log_lower η L hηU hL') hmass hbudget hC

end E432
