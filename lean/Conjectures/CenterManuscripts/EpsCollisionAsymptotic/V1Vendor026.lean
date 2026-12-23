import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.PSeries
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor025
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor024
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor006

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.RoughBoxCounts =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.HighFrequency.RoughBoxCounts with local module paths and explicit expressions.

namespace AllScalesEPSElliott.HighFrequency

open Finset
open scoped BigOperators

private theorem sum_three {R : Type*} [Fintype R] (F : (Fin 3 → R) → ℝ) :
    (∑ x, F x) = ∑ a : R, ∑ b : R, ∑ c : R, F ![a,b,c] := by
  classical
  let e : (R × R × R) ≃ (Fin 3 → R) :=
    { toFun := fun z => ![z.1,z.2.1,z.2.2]
      invFun := fun z => (z 0,z 1,z 2)
      left_inv := fun z => rfl
      right_inv := fun z => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp F, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

def fourBad {p : ℕ} (x : Fin 3 → ZMod p) : ℝ :=
  if x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0 ∨ x 0 + x 1 - x 2 = 0 then 1 else 0

noncomputable def fourDensity (p : ℕ) : ℝ := (4*(p:ℝ)^2-6*p+3)/(p:ℝ)^3

private theorem roughResidue_eq {p : ℕ} (x : ZMod p) :
    roughResidue x = if x = 0 then 0 else 1 := by
  change 1 - (if x=0 then (1:ℝ) else 0) = _
  split <;> simp_all

theorem sum_fourBad {p : ℕ} [NeZero p] :
    (∑ x : Fin 3 → ZMod p, fourBad x) = (p:ℝ)^3 * fourDensity p := by
  have e (x y z : ZMod p) : fourBad ![x,y,z] = 1 -
      roughResidue x * roughResidue y * roughResidue z * roughResidue (x+y-z) := by
    simp only [fourBad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      roughResidue_eq]
    by_cases hx : x=0 <;> by_cases hy : y=0 <;> by_cases hz : z=0 <;>
      by_cases hs : x+y-z=0 <;> simp_all
  rw [sum_three]
  simp_rw [e, sum_sub_distrib]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one, rough_four_form_local_mass]
  unfold fourDensity
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp
  ring

theorem fourBad_crt_mass {I : Type*} [Fintype I] (p : I → ℕ)
    [NeZero (∏ i, p i)] [∀ i, NeZero (p i)] (hc : Pairwise (fun i j => (p i).Coprime (p j))) :
    (∑ x : Fin 3 → ZMod (∏ i, p i), ∏ i, fourBad (fun j =>
      ZMod.castHom (dvd_prod_of_mem p (mem_univ i)) (ZMod (p i)) (x j))) =
      (((∏ i, p i : ℕ) : ℝ)^3) * ∏ i, fourDensity (p i) := by
  rw [residue_box_crt p hc]
  simp only [sum_fourBad, prod_mul_distrib, ← prod_pow, Nat.cast_prod]

theorem fourBad_box_intersection {I : Type*} [Fintype I] (p : I → ℕ)
    [NeZero (∏ i, p i)] [∀ i, NeZero (p i)] (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (b D : ℕ) (hD : 0 < D) :
    |(∑ x ∈ range D, ∑ y ∈ range D, ∑ z ∈ range D, ∏ i,
        fourBad (fun j => ((![b+x,b+y,b+z] j : ℕ) : ZMod (p i)))) -
      (D:ℝ)^3 * ∏ i, fourDensity (p i)| ≤ 3 * (D:ℝ)^2 * ((∏ i, p i : ℕ):ℝ) := by
  classical
  let R := ∏ i, p i
  let test (x : Fin 3 → ZMod R) := ∏ i, fourBad (fun j =>
      ZMod.castHom (dvd_prod_of_mem p (mem_univ i)) (ZMod (p i)) (x j))
  have hit (x) : test x ∈ Set.Icc 0 1 := by
    constructor
    · apply prod_nonneg
      intro i _
      dsimp [fourBad]; split <;> norm_num
    · apply prod_le_one₀ <;> intro i _ <;> dsimp [fourBad] <;> split <;> norm_num
  have hperiod := fourBad_crt_mass p hc
  change (∑ x : Fin 3 → ZMod R, test x) = (R:ℝ)^3 * _ at hperiod
  rw [sum_three] at hperiod
  have h := three_coord_discrepancy (r := R) hD (b : ZMod R) (fun x y z => test ![x,y,z])
    (fun x y z => hit _)
  have hRp : (R : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne R)
  have hDp : 0 < (D : ℝ) := by exact_mod_cast hD
  simp only [expect_eq_sum_div_card, card_range, card_univ, ZMod.card, div_eq_mul_inv, ← sum_mul] at h
  let U := ∑ x ∈ range D, ∑ y ∈ range D, ∑ z ∈ range D,
    test ![(b:ZMod R)+x,(b:ZMod R)+y,(b:ZMod R)+z]
  have he : |U/(D:ℝ)^3 - ∏ i, fourDensity (p i)| ≤ 3 * (R:ℝ) / D := by
    rw [hperiod] at h
    change |U*(D:ℝ)⁻¹*(D:ℝ)⁻¹*(D:ℝ)⁻¹ - (R:ℝ)^3*(∏ i, fourDensity (p i))*(R:ℝ)⁻¹*(R:ℝ)⁻¹*(R:ℝ)⁻¹| ≤ _ at h
    convert h using 1 <;> congr 1; field_simp
  have hs : |U - (D:ℝ)^3 * ∏ i, fourDensity (p i)| ≤ 3*(D:ℝ)^2*R := by
    have h' := mul_le_mul_of_nonneg_left he (pow_nonneg hDp.le 3)
    rwa [← abs_of_nonneg (pow_nonneg hDp.le 3), ← abs_mul, abs_of_nonneg (pow_nonneg hDp.le 3),
      mul_sub, show (D:ℝ)^3*(U/(D:ℝ)^3) = U by field_simp,
      show (D:ℝ)^3*(3*R/D) = 3*(D:ℝ)^2*R by field_simp] at h'
  convert hs using 1
  congr 2
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  apply prod_congr rfl
  intro i _
  congr 1
  funext j
  have castAt (a : ℕ) : ((b+a : ℕ) : ZMod (p i)) =
      ZMod.castHom (dvd_prod_of_mem p (mem_univ i)) _ ((b:ZMod R)+a) := by
    rw [Nat.cast_add, map_add, map_natCast, map_natCast]
  fin_cases j <;> first | exact castAt x | exact castAt y | exact castAt z

def cube (D : ℕ) : Finset (ℕ × ℕ × ℕ) := range D ×ˢ (range D ×ˢ range D)

noncomputable def cubeBadPrimes (P : Finset ℕ) (b : ℕ) (x : ℕ × ℕ × ℕ) : Finset ℕ :=
  P.filter fun p => fourBad (fun j => ((![b+x.1,b+x.2.1,b+x.2.2] j : ℕ) : ZMod p)) = 1

private theorem fourDensity_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ fourDensity p := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  apply div_nonneg _ (by positivity)
  nlinarith only [h, sq_nonneg ((p:ℝ)-1)]

theorem rough_cube_sieve (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (b D r : ℕ) (hD : 0 < D)
    (y : ℝ) (hy : 1 ≤ y) (hcap : ∀ p ∈ P, (p:ℝ) ≤ y) :
    (∑ x ∈ cube D, if cubeBadPrimes P b x = ∅ then (1:ℝ) else 0) ≤
      (D:ℝ)^3*((∏ p ∈ P, (1-fourDensity p)) +
        ((2:ℝ)^(2*r))⁻¹ * ∏ p ∈ P, (1+2*fourDensity p)) +
      ((P.powerset.filter (fun t => t.card ≤ 2*r)).card : ℝ) * (3*(D:ℝ)^2*y^(2*r)) := by
  classical
  have cardC : ((cube D).card : ℝ) = (D:ℝ)^3 := by simp [cube]; ring
  have sub (x) (_ : x ∈ cube D) : cubeBadPrimes P b x ⊆ P := filter_subset .. 
  rw [← cardC]
  apply finite_box_euler_bound P (cube D) (cubeBadPrimes P b) sub fourDensity
    (fun p hh => fourDensity_nonneg (hp p hh)) r
  intro t ht hc
  let p (i : ↥t) := i.val
  have hi (i : ↥t) : (p i).Prime := hp _ (ht i.property)
  have inst (i : ↥t) : NeZero (p i) := ⟨(hi i).ne_zero⟩
  have hp0 : NeZero (∏ i, p i) := ⟨prod_ne_zero_iff.mpr (fun i _ => (hi i).ne_zero)⟩
  have cop : Pairwise (fun i j => (p i).Coprime (p j)) :=
    fun i j hij => (Nat.coprime_primes (hi i) (hi j)).mpr (fun h => hij (Subtype.ext h))
  have hbox := fourBad_box_intersection p cop b D hD
  let bad (x : ℕ × ℕ × ℕ) (i : ↥t) :=
    fourBad (fun j => ((![b+x.1,b+x.2.1,b+x.2.2] j : ℕ) : ZMod (p i)))
  have hprod (x) : (if t ⊆ cubeBadPrimes P b x then (1:ℝ) else 0) = ∏ i, bad x i := by
    split
    next h =>
      symm
      apply prod_eq_one
      intro i _
      exact (mem_filter.mp (h i.property)).2
    next h =>
      obtain ⟨a, ha, hb⟩ := not_subset.mp h
      have hne : bad x ⟨a,ha⟩ ≠ 1 := fun h1 => hb (mem_filter.mpr ⟨ht ha,h1⟩)
      apply Eq.symm
      apply prod_eq_zero (mem_univ (⟨a,ha⟩ : ↥t))
      have dich {q : ℕ} (v : Fin 3 → ZMod q) : fourBad v = 0 ∨ fourBad v = 1 := by
        unfold fourBad
        split <;> simp
      exact (dich _).resolve_right hne
  have hcount : (((cube D).filter (fun x => t ⊆ cubeBadPrimes P b x)).card : ℝ) =
      ∑ x ∈ cube D, ∏ i, bad x i := by simp_rw [← hprod]; simp
  rw [hcount, cardC, cube, sum_product]
  simp_rw [sum_product]
  have he (F : ℕ → ℝ) : ∏ i : ↥t, F (p i) = ∏ i ∈ t, F i := prod_attach _ _
  have hpN : ((∏ i, p i : ℕ) : ℝ) ≤ y^(2*r) := by
    rw [Nat.cast_prod, he (fun n => (n:ℝ))]
    calc
      _ ≤ ∏ _i ∈ t, y := prod_le_prod₀ (fun i _ => Nat.cast_nonneg i)
        (fun i hi => hcap i (ht hi))
      _ ≤ _ := by simpa using (pow_le_pow_right₀ hy hc)
  rw [← he fourDensity]
  exact hbox.trans (mul_le_mul_of_nonneg_left hpN (by positivity))

theorem rough_energy_le_box (s P : Finset ℕ) (D : ℕ) (hs : s ⊆ Ico D (2*D))
    (hr : ∀ z ∈ s, ∀ p ∈ P, ¬p ∣ z) :
    (shiftEnergy s : ℝ) ≤ ∑ x ∈ cube D, if cubeBadPrimes P D x = ∅ then (1:ℝ) else 0 := by
  classical
  let t := s ×ˢ s
  let quad := (t ×ˢ t).filter (fun q => q.1.1+q.1.2=q.2.1+q.2.2)
  let good := (cube D).filter (fun x => cubeBadPrimes P D x = ∅)
  have hN : quad.card = shiftEnergy s := by
    simp only [quad, t, shiftEnergy, card_eq_sum_ones, sum_filter, sum_product]
  rw [← hN, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  suffices quad.card ≤ good.card by exact_mod_cast this
  apply card_le_card_of_injOn (fun q => (q.1.1-D,q.1.2-D,q.2.1-D))
  · intro q hq
    obtain ⟨hmem, hsum⟩ := mem_filter.mp hq
    obtain ⟨hab,hcd⟩ := mem_product.mp hmem
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    have ha' := mem_Ico.mp (hs ha)
    have hb' := mem_Ico.mp (hs hb)
    have hc' := mem_Ico.mp (hs hc)
    apply mem_filter.mpr
    refine ⟨by simp [cube]; omega, ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro p hm
    obtain ⟨hp,hbad⟩ := mem_filter.mp hm
    have hn (z : ℕ) (hz : z ∈ s) : (z : ZMod p) ≠ 0 :=
      fun h => hr z hz p hp ((ZMod.natCast_eq_zero_iff ..).mp h)
    have rel : (q.1.1 : ZMod p)+q.1.2-q.2.1 = q.2.2 := by
      apply sub_eq_iff_eq_add.mpr
      rw [add_comm (q.2.2 : ZMod p), ← Nat.cast_add, ← Nat.cast_add, hsum]
    simp [fourBad, Nat.add_sub_of_le ha'.1, Nat.add_sub_of_le hb'.1, Nat.add_sub_of_le hc'.1,
      hn _ ha, hn _ hb, hn _ hc, rel, hn _ hd] at hbad
  · rintro ⟨⟨a,b⟩,c,d⟩ hq ⟨⟨a',b'⟩,c',d'⟩ hq' h
    simp only [quad, t, mem_coe, mem_filter, mem_product] at hq hq'
    have hA := (mem_Ico.mp (hs hq.1.1.1)).1
    have hB := (mem_Ico.mp (hs hq.1.1.2)).1
    have hC := (mem_Ico.mp (hs hq.1.2.1)).1
    have hA' := (mem_Ico.mp (hs hq'.1.1.1)).1
    have hB' := (mem_Ico.mp (hs hq'.1.1.2)).1
    have hC' := (mem_Ico.mp (hs hq'.1.2.1)).1
    simp only [Prod.mk.injEq] at h ⊢
    omega

theorem sieve_truncation_card {P : Type*} (s : Finset P) (m : ℕ) :
    (s.powerset.filter (fun u => u.card ≤ m)).card ≤ (m+1)*(s.card+1)^m := by
  classical
  let a := s.powerset.filter (fun u => u.card ≤ m)
  have hmap (u : Finset P) (hu : u ∈ a) : u.card ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hu).2)
  change a.card ≤ _
  rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _j ∈ range (m+1), (s.card+1)^m := by
      apply sum_le_sum
      intro j hj
      simp only [sum_const, nsmul_eq_mul, mul_one]
      have hsub : a.filter (fun t => t.card = j) ⊆ s.powersetCard j :=
        fun _ ht => mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp (mem_filter.mp ht).1).1,
          (mem_filter.mp ht).2⟩
      apply (card_le_card hsub).trans
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) j).trans
        (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hj))))
    _ = _ := by simp

end AllScalesEPSElliott.HighFrequency

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.RoughEnergyScales =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.HighFrequency.RoughEnergyScales with local module paths and explicit expressions.

namespace AllScalesEPSElliott.HighFrequency

open Finset Real Filter
open scoped BigOperators

noncomputable section

private def sqMass := ∑' n : ℕ, ((n:ℝ)⁻¹)^2

private theorem fourDensity_bounds {p : ℕ} (hp : p.Prime) :
    0 ≤ fourDensity p ∧ fourDensity p ≤ 1 ∧
    4*(p:ℝ)⁻¹-6*((p:ℝ)⁻¹)^2 ≤ fourDensity p ∧ fourDensity p ≤ 4*(p:ℝ)⁻¹ := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hpos : 0 < (p:ℝ) := by positivity
  have hn : 0 ≤ ((p:ℝ)-1)*(((p:ℝ)-2)^2+p-1) :=
    mul_nonneg (by linarith) (by nlinarith only [sq_nonneg ((p:ℝ)-2),h])
  unfold fourDensity
  refine ⟨div_nonneg (by nlinarith only [sq_nonneg ((p:ℝ)-1),h]) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith only [hn]), ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    field_simp
    linarith only [hpos]
  · rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith only [h]

private theorem euler_products (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1-fourDensity p)) ≤ exp (-4*primeMass P+6*sqMass) ∧
    (∏ p ∈ P, (1+2*fourDensity p)) ≤ exp (8*primeMass P) := by
  have h (p : ℕ) (h : p ∈ P) := fourDensity_bounds (hp p h)
  have hSq : (∑ p ∈ P, ((p:ℝ)⁻¹)^2) ≤ sqMass := by
    have hS : Summable (fun p : ℕ => ((p:ℝ)⁻¹)^2) := by
      simpa only [inv_pow] using (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
    exact hS.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  constructor
  · calc
      _ ≤ ∏ p ∈ P, exp (-fourDensity p) := prod_le_prod₀ (fun p hh => sub_nonneg.mpr (h p hh).2.1)
        (fun p _ => one_sub_le_exp_neg _)
      _ ≤ _ := by
        rw [← exp_sum, exp_le_exp]
        have hh := sum_le_sum fun p (ht : p ∈ P) => (h p ht).2.2.1
        simp only [sum_neg_distrib, sum_sub_distrib, ← mul_sum] at hh ⊢
        dsimp [primeMass]
        linarith only [hh,hSq]
  · calc
      _ ≤ ∏ p ∈ P, exp (2*fourDensity p) := prod_le_prod₀ (fun p hh => by
          linarith only [(h p hh).1]) (fun p _ => by simpa [add_comm] using add_one_le_exp (2*fourDensity p))
      _ ≤ _ := by
        rw [← exp_sum, exp_le_exp, ← mul_sum]
        have hh := sum_le_sum fun p (ht : p ∈ P) => (h p ht).2.2.2
        rw [← mul_sum] at hh
        dsimp [primeMass]
        linarith only [hh]

private theorem card_primes_cap {y : ℝ} (hy : 0 ≤ y) :
    ((primesTo y).card : ℝ) ≤ y := by
  have hs : primesTo y ⊆ Icc 1 ⌊y⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(mem_primesTo.mp hp).1.one_le, Nat.le_floor (mem_primesTo.mp hp).2⟩
  have h' : (primesTo y).card ≤ ⌊y⌋₊ := by simpa using card_le_card hs
  exact (by exact_mod_cast h' : ((primesTo y).card : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le hy)

private theorem trunc_count_bound (P : Finset ℕ) (r : ℕ) (y : ℝ) (hy : 1 ≤ log y)
    (hP : (P.card : ℝ) ≤ y) (hyp : 0 < y) :
    ((P.powerset.filter (fun t => t.card ≤ r)).card : ℝ)*y^r ≤
      exp (4*((r:ℝ)+1)*log y) := by
  have hcard := sieve_truncation_card P r
  have hc : ((P.powerset.filter (fun t => t.card ≤ r)).card : ℝ) ≤
      ((r:ℝ)+1)*((P.card:ℝ)+1)^r := by exact_mod_cast hcard
  have hB : (P.card:ℝ)+1 ≤ exp (2*log y) := by
    rw [two_mul, exp_add, exp_log hyp]
    have : 2 ≤ y := by
      calc
        _ ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
        _ ≤ y := (exp_le_exp.mpr hy).trans_eq (exp_log hyp)
    nlinarith only [this,hP, mul_nonneg (show 0 ≤ y-2 by linarith) hyp.le]
  calc
    _ ≤ ((((r:ℝ)+1)*(exp (2*log y))^r))*y^r :=
      mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hB r) (by positivity))) (pow_nonneg hyp.le _)
    _ ≤ (exp (((r:ℝ)+1)*log y)*(exp (2*log y))^r)*y^r := by
      gcongr
      exact (show (r:ℝ)+1 ≤ exp r from add_one_le_exp _).trans (exp_le_exp.mpr
        (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sub_nonneg.mpr hy),hy]))
    _ = exp ((((r:ℝ)+1)*log y)+(r:ℝ)*(2*log y)+(r:ℝ)*log y) := by
      rw [exp_add, exp_add, Real.exp_nat_mul, Real.exp_nat_mul, exp_log hyp]
    _ ≤ _ := by rw [exp_le_exp]; linarith only [hy]

private theorem mass_on_rough_scale (hM : MertensInput) :
    ∃ C ≥ (0:ℝ), ∀ᶠ v : ℝ in atTop,
      |primeMass (primesTo (exp (exp ((99/100)*v)))) - (99/100)*v| ≤ C := by
  obtain ⟨M,B,_,hm⟩ := hM.estimate
  have hv := tendsto_id.const_mul_atTop (show (0:ℝ) < 99/100 by norm_num)
  have he := tendsto_exp_atTop.comp hv
  refine ⟨|M|+1, by positivity, ?_⟩
  filter_upwards [(tendsto_exp_atTop.comp he).eventually hm, he.eventually_ge_atTop B]
    with v h1 h2
  change |primeMass (primesTo (exp (exp ((99/100)*v)))) -
    log (log (exp (exp ((99/100)*v)))) - M| ≤ B / log (exp (exp ((99/100)*v))) at h1
  simp only [log_exp] at h1
  have h3 := h1.trans ((div_le_one (exp_pos _)).mpr h2)
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h3).1, neg_abs_le M],
    by linarith only [(abs_le.mp h3).2, le_abs_self M]⟩

theorem rough_energy_log_scale (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ᶠ v : ℝ in atTop, ∀ (D : ℕ) (s : Finset ℕ),
      exp (exp ((199/200)*v))/2 ≤ (D:ℝ) → s ⊆ Ico D (2*D) →
      (∀ z ∈ s, ∀ p ∈ primesTo (exp (exp ((99/100)*v))), ¬p ∣ z) →
      (shiftEnergy s : ℝ) ≤ C * (D:ℝ)^3 * exp (-(396/100)*v) := by
  obtain ⟨H,hH,hmass⟩ := mass_on_rough_scale hM
  refine ⟨exp (4*H+6*sqMass)+exp (8*H)+6, by positivity, ?_⟩
  have hg := (tendsto_exp_mul_div_rpow_atTop 1 (1/200) (by norm_num)).eventually_ge_atTop 4000
  filter_upwards [hmass, hg, eventually_ge_atTop (2:ℝ)] with v hm hg hv
  intro D s hD hs hrough
  have hvp : 0 < v := by linarith
  have hdR : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hD
  have hd : 0 < D := by exact_mod_cast hdR
  let A := exp ((99/100)*v)
  let B := exp ((199/200)*v)
  let y := exp A
  let P := primesTo y
  let r := ⌈100*v⌉₊
  have hrlo : 100*v ≤ (r:ℝ) := Nat.le_ceil _
  have hrhi : (r:ℝ) ≤ 100*v+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 100*v)).le
  have hA : 1 ≤ A := one_le_exp (by positivity)
  have hE : 4000*v ≤ exp ((1/200)*v) := by
    simpa only [rpow_one, le_div_iff₀ hvp] using hg
  have hB : B = exp ((1/200)*v)*A := by
    dsimp [A,B]; rw [← exp_add]; congr 1; ring
  have hbig : 4*((2*r : ℕ)+1 : ℝ)*A ≤ B/2 := by
    rw [hB]
    have hb : 4*((2*r : ℕ)+1 : ℝ) ≤ exp ((1/200)*v)/2 := by
      push_cast; linarith only [hE,hrhi,hv]
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ A from exp_nonneg _)]
  have hdec : (396/100)*v ≤ B/2 := by
    rw [hB]
    linarith only [hE,le_mul_of_one_le_right (exp_nonneg ((1/200)*v)) hA,hv]
  have hP (p : ℕ) (hh : p ∈ P) := mem_primesTo.mp hh
  have hprod := euler_products P (fun p hh => (hP p hh).1)
  change |primeMass P - (99/100)*v| ≤ H at hm
  have hmain : (∏ p ∈ P, (1-fourDensity p)) ≤ exp (4*H+6*sqMass)*exp (-(396/100)*v) := by
    rw [← exp_add]
    exact hprod.1.trans (exp_le_exp.mpr (by linarith only [(abs_le.mp hm).1]))
  have htail : ((2:ℝ)^(2*r))⁻¹ * (∏ p ∈ P, (1+2*fourDensity p)) ≤
      exp (8*H)*exp (-(396/100)*v) := by
    calc
      _ ≤ ((2:ℝ)^(2*r))⁻¹ * exp (8*primeMass P) := by gcongr; exact hprod.2
      _ = exp (-((2*r:ℕ):ℝ)*log 2 + 8*primeMass P) := by
        rw [exp_add, neg_mul, exp_neg, exp_nat_mul, exp_log (by norm_num)]
      _ ≤ _ := by
        rw [← exp_add, exp_le_exp]
        have hlog : (1/2:ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
        have hcut := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (r:ℝ) by positivity)
        push_cast
        linarith only [hcut,hrlo,(abs_le.mp hm).2,hv]
  let N := (P.powerset.filter (fun t => t.card ≤ 2*r)).card
  have hboundary : (N:ℝ) * (3*(D:ℝ)^2*y^(2*r)) ≤ 6*(D:ℝ)^3 * exp (-(396/100)*v) := by
    have htc := trunc_count_bound P (2*r) y (by simpa [y] using hA)
      (card_primes_cap (exp_nonneg _)) (exp_pos _)
    have hne : (N:ℝ)*y^(2*r) ≤ exp (B/2) := by
      exact htc.trans (exp_le_exp.mpr (by simpa [y] using hbig))
    have hsmall : exp (B/2) ≤ (2*(D:ℝ))*exp (-(396/100)*v) := by
      calc
        _ ≤ exp (B-(396/100)*v) := exp_le_exp.mpr (by linarith only [hdec])
        _ = exp B * exp (-(396/100)*v) := by rw [← exp_add]; congr 1; ring
        _ ≤ _ := by gcongr; change exp B/2 ≤ (D:ℝ) at hD; linarith only [hD]
    linarith only [mul_le_mul_of_nonneg_left (hne.trans hsmall) (show 0 ≤ 3*(D:ℝ)^2 by positivity)]
  apply (rough_energy_le_box s P D hs hrough).trans
  apply (rough_cube_sieve P (fun p hh => (hP p hh).1) D D r hd y
    (one_le_exp (exp_nonneg _)) (fun p hh => (hP p hh).2)).trans
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hmain htail) (pow_nonneg hdR.le 3),
    hboundary]

private theorem cardinal_from_energy (s : Finset ℕ) (D : ℕ) (hs : s ⊆ Ico D (2*D)) :
    s.card^4 ≤ (4*D)*shiftEnergy s := by
  let t := s ×ˢ s
  have hh : s.addEnergy s = shiftEnergy s := by
    rw [Finset.addEnergy_eq_card_filter]
    simp only [shiftEnergy, card_eq_sum_ones, sum_filter, sum_product]
  have h := Finset.card_sq_le_card_mul_addEnergy s s (range (4*D))
  rw [filter_eq_self.mpr, card_range, card_product, hh] at h
  · simpa [pow_succ, mul_assoc] using h
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have h₁ := (mem_Ico.mp (hs ha)).2
    have h₂ := (mem_Ico.mp (hs hb)).2
    exact mem_range.mpr (by omega)

theorem weighted_rough_fourier (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (D : ℕ) (s : Finset ℕ) (h : ℤ) (a : ℕ → ℂ),
      h ≠ 0 → exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → s ⊆ Ico D (2*D) →
      (∀ z ∈ s, ∀ p ∈ primesTo (exp (L^(99/100:ℝ))), ¬p ∣ z) → (∀ z ∈ s, ‖a z‖ ≤ 1) →
      (∀ θ : AddCircle (1:ℝ), ‖trigSum s (fun z => h*z) (fun z => a z/z) θ‖ ≤
        C * L^(-(99/100):ℝ)) ∧
      (∫ θ, ‖trigSum s (fun z => h*z) (fun z => a z/z) θ‖^4 ∂(@AddCircle.haarAddCircle 1 inferInstance))
        ≤ C / D * L ^ (-(396/100):ℝ) := by
  obtain ⟨C,hC,he⟩ := rough_energy_log_scale hM
  let K := 4*C+1
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨K,by linarith,?_⟩
  filter_upwards [tendsto_log_atTop.eventually he, eventually_ge_atTop (1:ℝ)]
    with L hE hL
  intro D s h a hh hD hs hr ha
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have ex (c:ℝ) : exp (c*log L) = L^c := by rw [mul_comm, ← rpow_def_of_pos hLp]
  simp only [ex] at hE
  have hdR : (0:ℝ) < D := lt_of_lt_of_le (by positivity) hD
  have hd : 0 < D := by exact_mod_cast hdR
  have henergy := hE D s hD hs hr
  have hl (z : ℕ) (hz : z ∈ s) : D ≤ z := (mem_Ico.mp (hs hz)).1
  have hcardN : (s.card:ℝ)^4 ≤ 4*(D:ℝ)*(shiftEnergy s : ℝ) := by
    exact_mod_cast cardinal_from_energy s D hs
  constructor
  · intro θ
    have hb (z : ℕ) (hz : z ∈ s) :
        ‖(a z/(z:ℂ))*fourier (h*(z:ℤ)) θ‖ ≤ (D:ℝ)⁻¹ := by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, norm_div, Complex.norm_natCast, div_eq_mul_inv]
      exact (mul_le_of_le_one_left (by positivity) (ha z hz)).trans
        (inv_anti₀ hdR (by exact_mod_cast hl z hz))
    have hsup : ‖trigSum s (fun z => h*z) (fun z => a z/z) θ‖ ≤ (s.card:ℝ)/D := by
      simp only [trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
      apply (norm_sum_le _ _).trans
      simpa [div_eq_mul_inv] using sum_le_sum hb
    apply hsup.trans
    have hp4 : (L^(-(99/100):ℝ))^4 = L^(-(396/100):ℝ) := by
      rw [← rpow_natCast _ 4, ← rpow_mul hLp.le]
      norm_num
    have hk4 : 4*C ≤ K^4 := by
      calc
        4*C ≤ K := by dsimp [K]; linarith
        _ ≤ K^4 := le_self_pow₀ hK (by decide)
    apply (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (by linarith) (rpow_nonneg hLp.le _))
      (by decide : (4:ℕ) ≠ 0)).mp
    rw [mul_pow, hp4, div_pow, div_le_iff₀ (pow_pos hdR 4)]
    apply hcardN.trans
    calc
      _ ≤ 4*(D:ℝ)*(C*D^3*L^(-(396/100):ℝ)) := by gcongr
      _ = (4*C * L^(-(396/100):ℝ))*D^4 := by ring
      _ ≤ _ := by gcongr
  · apply (weighted_rough_fourth_moment s a h hh D hd hl ha).trans
    calc
      _ ≤ (C*(D:ℝ)^3*L^(-(396/100):ℝ))*((D:ℝ)⁻¹)^4 := by gcongr
      _ = C/D * L^(-(396/100):ℝ) := by field_simp
      _ ≤ _ := by gcongr; dsimp [K]; linarith

end

end AllScalesEPSElliott.HighFrequency
