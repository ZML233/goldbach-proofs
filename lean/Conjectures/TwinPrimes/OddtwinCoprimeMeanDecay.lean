import Mathlib
import Conjectures.TwinPrimes.OddmarkProductMean
import Conjectures.TwinPrimes.OddpairCoprimeMean
import Conjectures.TwinPrimes.OddtwinJointSupportBudget

open Polynomial Finset

namespace EET2CMD

lemma cop_iff_unit {F : Type} [Field F] (g a : Polynomial F) :
    IsCoprime a g ↔ IsUnit (AdjoinRoot.mk g a) := by
  constructor
  · rintro ⟨u, v, h⟩
    refine IsUnit.of_mul_eq_one (AdjoinRoot.mk g u) ?_
    have h1 : AdjoinRoot.mk g (u * a + v * g) = 1 := by rw [h, map_one]
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero] at h1
    rw [mul_comm]; exact h1
  · rintro ⟨w, hw⟩
    obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (g := g) (w⁻¹ : (AdjoinRoot g)ˣ).val
    have h1 : AdjoinRoot.mk g (a * b - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hb, ← hw, Units.mul_inv, sub_self]
    obtain ⟨c, hc⟩ := AdjoinRoot.mk_eq_zero.mp h1
    exact ⟨b, -c, by linear_combination hc⟩

lemma basis_symm {F : Type} [Field F] (g : Polynomial F) (hg : g.Monic)
    (r : Fin (AdjoinRoot.powerBasis' hg).dim → F) :
    (AdjoinRoot.powerBasis' hg).basis.equivFun.symm r =
      AdjoinRoot.mk g (∑ i : Fin (AdjoinRoot.powerBasis' hg).dim, C (r i) * X ^ (i : ℕ)) := by
  rw [Module.Basis.equivFun_symm_apply]
  simp [PowerBasis.coe_basis, map_sum, Algebra.smul_def, AdjoinRoot.algebraMap_eq]

open Classical in
lemma phi_eq_units {F : Type} [Field F] [Fintype F] (g : Polynomial F) (hg : g.Monic) :
    ((Finset.univ : Finset (Fin g.natDegree → F)).filter (fun r : Fin g.natDegree → F =>
        IsCoprime (∑ i : Fin g.natDegree, C (r i) * X ^ (i : ℕ)) g)).card =
      Nat.card {x : AdjoinRoot g // IsUnit x} := by
  classical
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  let e : (Fin g.natDegree → F) ≃ AdjoinRoot g :=
    (AdjoinRoot.powerBasis' hg).basis.equivFun.symm.toEquiv
  refine Nat.card_congr (Equiv.subtypeEquiv e (fun r => ?_))
  have : e r = AdjoinRoot.mk g (∑ i : Fin g.natDegree, C (r i) * X ^ (i : ℕ)) :=
    basis_symm g hg r
  rw [this]
  exact cop_iff_unit g _

lemma finite_adj {F : Type} [Field F] [Fintype F] (g : Polynomial F) (hg : g.Monic) :
    Finite (AdjoinRoot g) :=
  Finite.of_equiv _ (AdjoinRoot.powerBasis' hg).basis.equivFun.symm.toEquiv

lemma units_mul {F : Type} [Field F] (p h : Polynomial F) (hc : IsCoprime p h) :
    Nat.card {x : AdjoinRoot (p * h) // IsUnit x} =
      Nat.card {x : AdjoinRoot p // IsUnit x} * Nat.card {x : AdjoinRoot h // IsUnit x} := by
  have hI : Ideal.span {p * h} = Ideal.span {p} * Ideal.span {h} :=
    (Ideal.span_singleton_mul_span_singleton p h).symm
  have hc' : IsCoprime (Ideal.span {p}) (Ideal.span {h}) :=
    (Ideal.isCoprime_span_singleton_iff p h).mpr hc
  let e : AdjoinRoot (p * h) ≃+* AdjoinRoot p × AdjoinRoot h :=
    (Ideal.quotEquivOfEq hI).trans (Ideal.quotientMulEquivQuotientProd _ _ hc')
  rw [← Nat.card_prod]
  refine Nat.card_congr ((Equiv.subtypeEquiv e.toEquiv (fun x => ?_)).trans
    (Equiv.subtypeProdEquivProd))
  change IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2
  rw [← Prod.isUnit_iff, isUnit_map_iff e x]

open Classical in
lemma irr_bound {F : Type} [Field F] [Fintype F] (p : Polynomial F) (hpm : p.Monic)
    (hpi : Irreducible p) :
    (Fintype.card F - 1) ^ p.natDegree ≤
      ((Finset.univ : Finset (Fin p.natDegree → F)).filter (fun r : Fin p.natDegree → F =>
        IsCoprime (∑ i : Fin p.natDegree, C (r i) * X ^ (i : ℕ)) p)).card := by
  classical
  have hsub : (Finset.univ : Finset (Fin p.natDegree → F)).erase 0 ⊆
      (Finset.univ : Finset (Fin p.natDegree → F)).filter (fun r : Fin p.natDegree → F =>
        IsCoprime (∑ i : Fin p.natDegree, C (r i) * X ^ (i : ℕ)) p) := by
    intro r hr
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply IsCoprime.symm
    rw [hpi.coprime_iff_not_dvd]
    intro hd
    have hne : (∑ i : Fin p.natDegree, C (r i) * X ^ (i : ℕ)) ≠ 0 := by
      intro h0
      apply hr0
      funext i
      have := congrArg (fun P : Polynomial F => P.coeff (i : ℕ)) h0
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single i] at this
      · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using this
      · intro j _ hj
        have : (i : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h).symm
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this]
      · simp
    have hlt := Polynomial.degree_sum_fin_lt (fun i : Fin p.natDegree => r i)
    have h1 := Polynomial.natDegree_le_of_dvd hd hne
    have h2 : (∑ i : Fin p.natDegree, C (r i) * X ^ (i : ℕ)).natDegree < p.natDegree :=
      (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hlt
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin] at hcard
  refine le_trans ?_ hcard
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hd : p.natDegree ≠ 0 := (Irreducible.natDegree_pos hpi).ne'
  have : (Fintype.card F - 1) ^ p.natDegree < Fintype.card F ^ p.natDegree :=
    Nat.pow_lt_pow_left (by omega) hd
  omega

lemma units_lower {F : Type} [Field F] [Fintype F] : ∀ (n : ℕ) (g : Polynomial F),
    g.natDegree = n → g.Monic → Squarefree g →
    (Fintype.card F - 1) ^ g.natDegree ≤ Nat.card {x : AdjoinRoot g // IsUnit x} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn hg hsq
  by_cases hu : IsUnit g
  · rw [Polynomial.natDegree_eq_zero_of_isUnit hu, pow_zero]
    have := finite_adj g hg
    have : Nonempty {x : AdjoinRoot g // IsUnit x} := ⟨⟨1, isUnit_one⟩⟩
    exact Nat.card_pos
  · obtain ⟨p, hpm, hpi, hpd⟩ := Polynomial.exists_monic_irreducible_factor g hu
    obtain ⟨h, rfl⟩ := hpd
    have hhm : h.Monic := hpm.of_mul_monic_left hg
    have hdeg : (p * h).natDegree = p.natDegree + h.natDegree := hpm.natDegree_mul hhm
    have hp0 : 0 < p.natDegree := Irreducible.natDegree_pos hpi
    have hsqh : Squarefree h := hsq.of_mul_right
    have hcop : IsCoprime p h := by
      rw [hpi.coprime_iff_not_dvd]
      rintro ⟨c, rfl⟩
      exact hpi.not_isUnit (hsq p ⟨c, by ring⟩)
    have ihh := ih h.natDegree (by omega) h rfl hhm hsqh
    rw [units_mul p h hcop, hdeg, pow_add]
    refine Nat.mul_le_mul ?_ ihh
    rw [← phi_eq_units p hpm]
    exact irr_bound p hpm hpi

open Classical in
lemma phi_lower {F : Type} [Field F] [Fintype F] (m : ℕ) (g : Polynomial F) (hg : g.Monic)
    (hsq : Squarefree g) (hm : g.natDegree = m) :
    (Fintype.card F - 1) ^ m ≤
      ((Finset.univ : Finset (Fin m → F)).filter (fun r : Fin m → F =>
        IsCoprime (∑ i : Fin m, C (r i) * X ^ (i : ℕ)) g)).card := by
  subst hm
  rw [phi_eq_units g hg]
  exact units_lower _ g rfl hg hsq

end EET2CMD

theorem Conjectures.TwinPrimes.OddtwinCoprimeMeanDecay : (
by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], Odd (Fintype.card F) → (1087 ≤ Fintype.card F ∨ Fintype.card F = 625) →
    let q : ℝ := Fintype.card F
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let budget := fun n : ℕ =>
      let box := (Finset.range (2*n+1)).biUnion (fun i => (Finset.univ : Finset (Fin i → F)).image (enc i))
      let A := box.sup (fun T => (box.filter (fun K => K ∣ T^K.natDegree)).card)
      let B := box.sup (fun Z => (box.filter (fun K => K ∣ Z)).card)
      ((1+A : ℕ) : ℝ) * ((1+B : ℕ) : ℝ)
    let μ := fun Y : Polynomial F => UniqueFactorizationMonoid.moebius Y
    let mean := fun (N m d : ℕ) (g : Polynomial F) =>
      let wt := fun Y : Polynomial F =>
        ∑ x : Fin (N-d) → F, if enc _ x ∣ Y then (μ (enc _ x):ℝ) else 0
      let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter (fun r =>
        IsCoprime (∑ i : Fin m, Polynomial.C (r i) * Polynomial.X^(i:ℕ)) g)).card
      let avg := ∑ x : Fin N → F, if IsCoprime (enc _ x) g then wt (enc _ x) else 0
      |avg / phi| / q^(N-m)
    let mass := fun (K : ℝ) (b n : ℕ) (η : ℝ) =>
      K*((n:ℝ)+1)^b*q^(η*(n:ℝ))*budget n
    ∀ (K : ℝ) (b : ℕ) (ε : ℝ), 0 < K → 0 < ε →
      ∀ᶠ n in Filter.atTop, ∀ (N m d : ℕ) (g : Polynomial F),
        0 < N → N ≤ n → n ≤ 2*N → 2 ≤ m → m ≤ N → 2*d ≤ N →
        g.Monic → Squarefree g → g.natDegree=m →
        mass K b n (1/100) * mean N m d g ≤ ε) := by
  classical
  intro F _ _ hodd hq625 q enc budget μ mean mass K b ε hK hε
  have hcard : 625 ≤ Fintype.card F := by rcases hq625 with h | h <;> omega
  have hq : (625:ℝ) ≤ q := by
    change (625:ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast hcard
  have hqpos : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have h2 : (2 : F) ≠ 0 := by
    apply Ring.two_ne_zero
    intro h
    have h' := (FiniteField.even_card_iff_char_two (F := F)).mp h
    have := Nat.odd_iff.mp hodd
    omega
  obtain ⟨C₁, hC₁, hS⟩ := Conjectures.TwinPrimes.OddpairCoprimeMean F hodd (1/100) (by norm_num)
  obtain ⟨C₂, hC₂, hB⟩ := Conjectures.TwinPrimes.OddtwinJointSupportBudget F h2 (1/100)
    (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = q ^ (-(4:ℝ)/75) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos hqpos _
  have hr1 : r < 1 := by
    rw [hr]; exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have hlim : Filter.Tendsto (fun n : ℕ => K * C₁ * C₂ * (((n:ℝ)+1)^b * r^n))
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one b (r := r)
      (by rw [abs_of_pos hr0]; exact hr1)
    have h1 := ((Filter.tendsto_add_atTop_iff_nat 1).mpr h0).div_const r
    have h3 : Filter.Tendsto (fun n : ℕ => ((n:ℝ)+1)^b * r^n) Filter.atTop (nhds 0) := by
      have h4 := h1.congr (f₂ := fun n : ℕ => ((n:ℝ)+1)^b * r^n) (fun n => by
        simp only [Nat.cast_add, Nat.cast_one, pow_succ]
        field_simp)
      simpa using h4
    simpa using h3.const_mul (K * C₁ * C₂)
  have hev := hlim.eventually (Iic_mem_nhds hε)
  filter_upwards [hev] with n hn
  intro N m d g hN0 hNn hn2 hm2 hmN hdN hgm hgsq hgdeg
  refine le_trans ?_ (Set.mem_Iic.mp hn)
  have hd : d ≤ N := by omega
  have hPM := Conjectures.TwinPrimes.OddmarkProductMean F hodd N d g hd
  have hSb := hS n (N - d) g hgm (by omega) (by omega)
  have hBn := hB n
  have hphi := EET2CMD.phi_lower m g hgm hgsq hgdeg
  have c1 : (2:ℝ) * d ≤ N := by exact_mod_cast hdN
  have c2 : (m:ℝ) ≤ N := by exact_mod_cast hmN
  have c3 : (n:ℝ) ≤ 2 * N := by exact_mod_cast hn2
  have hq1' : 0 < q - 1 := by linarith
  have h23 : q ^ ((2:ℝ)/3) ≤ q - 1 := by
    have h3 : (q ^ ((2:ℝ)/3)) ^ 3 ≤ (q - 1) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
      have : (2:ℝ)/3 * ((3:ℕ):ℝ) = ((2:ℕ):ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hq1'.le h3
  have hm23 : q ^ ((2:ℝ)/3 * m) ≤ (q - 1) ^ m := by
    rw [Real.rpow_mul hqpos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) h23 m
  have hNm : q ^ ((N:ℝ) - m) = q ^ (N - m) := by
    rw [← Nat.cast_sub hmN, Real.rpow_natCast]
  have hT : q ^ d / ((q - 1) ^ m * q ^ (N - m)) ≤ q ^ (-(n:ℝ)/12) := by
    rw [div_le_iff₀ (mul_pos (pow_pos hq1' m) (pow_pos hqpos _))]
    calc q ^ d = q ^ (d:ℝ) := (Real.rpow_natCast q d).symm
      _ ≤ q ^ (-(n:ℝ)/12 + ((2:ℝ)/3 * m + ((N:ℝ) - m))) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ = q ^ (-(n:ℝ)/12) * (q ^ ((2:ℝ)/3 * m) * q ^ (N - m)) := by
          rw [Real.rpow_add hqpos, Real.rpow_add hqpos, hNm]
      _ ≤ q ^ (-(n:ℝ)/12) * ((q - 1) ^ m * q ^ (N - m)) := by
          gcongr
  have hEEE : q ^ ((1/100:ℝ) * n) * q ^ ((1/100:ℝ) * n) * q ^ ((1/100:ℝ) * n) *
      q ^ (-(n:ℝ)/12) = r ^ n := by
    rw [hr, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos,
      ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
    congr 1
    ring
  have core : ∀ (A S cnt P Bu : ℝ), A = S * cnt → |S| ≤ C₁ * q ^ ((1/100:ℝ) * n) →
      0 ≤ cnt → cnt ≤ q ^ d → (q - 1) ^ m ≤ P → 0 ≤ Bu → Bu ≤ C₂ * q ^ ((1/100:ℝ) * n) →
      K * ((n:ℝ)+1)^b * q ^ ((1/100:ℝ) * (n:ℝ)) * Bu * (|A / P| / q ^ (N - m)) ≤
        K * C₁ * C₂ * (((n:ℝ)+1)^b * r^n) := by
    intro A S cnt P Bu hA hS' hc0 hc1 hP hB0 hB1
    have hPpos : 0 < P := lt_of_lt_of_le (pow_pos hq1' m) hP
    have hE0 : 0 < q ^ ((1/100:ℝ) * n) := Real.rpow_pos_of_pos hqpos _
    have hmean_le : |A / P| / q ^ (N - m) ≤ C₁ * q ^ ((1/100:ℝ) * n) * q ^ (-(n:ℝ)/12) := by
      rw [hA, abs_div, abs_mul, abs_of_nonneg hc0, abs_of_pos hPpos]
      calc |S| * cnt / P / q ^ (N - m)
          ≤ (C₁ * q ^ ((1/100:ℝ) * n)) * q ^ d / (q - 1) ^ m / q ^ (N - m) := by
            apply div_le_div_of_nonneg_right _ (pow_pos hqpos _).le
            exact div_le_div₀ (by positivity) (mul_le_mul hS' hc1 hc0 (by positivity))
              (pow_pos hq1' m) hP
        _ = C₁ * q ^ ((1/100:ℝ) * n) * (q ^ d / ((q - 1) ^ m * q ^ (N - m))) := by ring
        _ ≤ C₁ * q ^ ((1/100:ℝ) * n) * q ^ (-(n:ℝ)/12) := by
            exact mul_le_mul_of_nonneg_left hT (by positivity)
    have hmean0 : 0 ≤ |A / P| / q ^ (N - m) := by positivity
    calc K * ((n:ℝ)+1)^b * q ^ ((1/100:ℝ) * (n:ℝ)) * Bu * (|A / P| / q ^ (N - m))
        ≤ K * ((n:ℝ)+1)^b * q ^ ((1/100:ℝ) * (n:ℝ)) * (C₂ * q ^ ((1/100:ℝ) * n)) *
            (C₁ * q ^ ((1/100:ℝ) * n) * q ^ (-(n:ℝ)/12)) := by
          apply mul_le_mul _ hmean_le hmean0 (by positivity)
          exact mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ = K * C₁ * C₂ * (((n:ℝ)+1)^b * (q ^ ((1/100:ℝ) * n) * q ^ ((1/100:ℝ) * n) *
            q ^ ((1/100:ℝ) * n) * q ^ (-(n:ℝ)/12))) := by ring
      _ = K * C₁ * C₂ * (((n:ℝ)+1)^b * r^n) := by rw [hEEE]
  have hcnt : (((Finset.univ : Finset (Fin d → F)).filter
      (fun B => IsCoprime (enc _ B) g)).card : ℝ) ≤ q ^ d := by
    have : ((Finset.univ : Finset (Fin d → F)).filter
        (fun B => IsCoprime (enc _ B) g)).card ≤ Fintype.card F ^ d := by
      calc _ ≤ (Finset.univ : Finset (Fin d → F)).card := Finset.card_filter_le _ _
        _ = Fintype.card F ^ d := by simp
    change _ ≤ (Fintype.card F : ℝ) ^ d
    exact_mod_cast this
  have hBu0 : 0 ≤ budget n := by
    show 0 ≤ ((1 + _ : ℕ) : ℝ) * ((1 + _ : ℕ) : ℝ)
    positivity
  have hphiR : (q - 1) ^ m ≤ (((Finset.univ : Finset (Fin m → F)).filter (fun r =>
        IsCoprime (∑ i : Fin m, Polynomial.C (r i) * Polynomial.X^(i:ℕ)) g)).card : ℝ) := by
    have h1 : ((Fintype.card F - 1 : ℕ) : ℝ) = q - 1 := by
      rw [Nat.cast_sub (by omega)]
      rfl
    rw [← h1]
    exact_mod_cast hphi
  exact core _ _ _ _ _ hPM hSb (Nat.cast_nonneg _) hcnt hphiR hBu0 hBn
