import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FSRectangle

noncomputable section

namespace Conjectures.Goldbach.RoughFixedRadiusSieveRectangleProof

open Finset Filter Real ChenG3SwitchedUpper ConvBV PrimeSimplex PrimeSimplex.Upper
open scoped Classical Topology

lemma fixed_radius_coeff {g ε : ℝ} (hg : 0 < g) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      price x ≤ (1 / g + ε) * selbergG (2 * x) (radius g (2 * x)) := by
  let C' : ℝ := 1 / g + ε
  have hC0 : 0 < C' := by positivity
  have hgi : 1 / C' < g := by
    rw [div_lt_iff₀ hC0]
    have hmul : C' * g = 1 + ε * g := by
      dsimp only [C']
      field_simp [hg.ne']
    nlinarith
  let δ : ℝ := (g - 1 / C') / (2 * g)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hgi) (by positivity)
  have hδ' : δ < 1 := by
    dsimp only [δ]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * g)]
    linarith [show (0 : ℝ) < 1 / C' by positivity]
  have hfit : 1 ≤ C' * ((1 - δ) ^ 2 * g) := by
    rw [mul_comm, ← div_le_iff₀ hC0]
    have hh : δ * (2 * g) = g - 1 / C' := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hh, mul_nonneg (sq_nonneg δ) hg.le]
  have ht : Tendsto (fun x : ℕ => 2 * x) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by decide : (0 : ℕ) < 2)) tendsto_id
  filter_upwards [ht.eventually (large_G hg hδ hδ'), eventually_ge_atTop 1] with x hh hx
  have hG := hh (even_two_mul x)
  have hx' : 0 ≤ Real.log (2 * (x : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * x by omega))
  have hu := uf_pos
  have hd : 0 < divisorFactor (2 * x) := zero_lt_one.trans_le (divisor_one_le _)
  push_cast at hG
  unfold price
  apply le_trans _ (mul_le_mul_of_nonneg_left hG hC0.le)
  rw [series_eq]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hfit hx']

lemma slot_le_even {x : ℕ} (hl1 : 1 ≤ Real.log (x : ℝ))
    (hl20 : 20 * Real.log 2 ≤ Real.log (x : ℝ)) :
    slot x ≤ ((2 * x : ℕ) : ℝ) / (Real.log ((2 * x : ℕ) : ℝ)) ^ 12 := by
  have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    by_contra hle
    have h0 : Real.log (x : ℝ) ≤ 0 := by
      have hx0 : (x : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) x]
      simp [hx0]
    linarith
  have hcast : ((2 * x : ℕ) : ℝ) = 2 * (x : ℝ) := by push_cast; ring
  have hlog2x : Real.log ((2 * x : ℕ) : ℝ) = Real.log 2 + Real.log (x : ℝ) := by
    rw [hcast, Real.log_mul (by norm_num) hx_pos.ne']
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2x_pos : 0 < Real.log ((2 * x : ℕ) : ℝ) := by linarith
  have hlog2x_le : Real.log ((2 * x : ℕ) : ℝ) ≤ (21 / 20 : ℝ) * Real.log (x : ℝ) := by
    linarith
  have hpow12 : (Real.log ((2 * x : ℕ) : ℝ)) ^ 12 ≤ 2 * (Real.log (x : ℝ)) ^ 12 := by
    calc
      (Real.log ((2 * x : ℕ) : ℝ)) ^ 12
        ≤ ((21 / 20 : ℝ) * Real.log (x : ℝ)) ^ 12 :=
          pow_le_pow_left₀ hlog2x_pos.le hlog2x_le 12
      _ = (21 / 20 : ℝ) ^ 12 * (Real.log (x : ℝ)) ^ 12 := mul_pow _ _ 12
      _ ≤ 2 * (Real.log (x : ℝ)) ^ 12 :=
          mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hlog_pos.le 12)
  unfold slot
  rw [div_le_div_iff₀ (pow_pos hlog_pos 12) (pow_pos hlog2x_pos 12)]
  rw [hcast] at hpow12 ⊢
  nlinarith [hx_pos.le]

lemma fixed_radius_rectangular {a g ε : ℝ} (ha : 0 < a)
    (hg : 0 < g) (hg' : g < 1 / 4) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      2 ≤ x ∧ (2 : ℝ) ≤ (x : ℝ) ^ (a / 2) ∧
      1 ≤ Real.log (x : ℝ) ∧ 20 * Real.log 2 ≤ Real.log (x : ℝ) ∧
      Rectangular x (radius g (2 * x)) (a / 2) (1 / g + ε) := by
  let η : ℝ := a / 2
  have hη : 0 < η := by positivity
  obtain ⟨σ, hs, hu⟩ := exists_between (show 2 * g < 1 / 2 by linarith)
  obtain ⟨B, hB, hbv⟩ := rectangular_conv_bv η σ 2 1 hη hu (by norm_num)
    (by norm_num) 2 16 (by norm_num)
  have hpow_inf : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ (x : ℝ) ^ η :=
    ((tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [
    fixed_radius_coeff hg hε,
    hbv,
    radius_ok hg hs hu,
    residual_size hη hB,
    cheap,
    eventually_ge_atTop 2,
    hpow_inf,
    Boundary.log_inf.eventually_ge_atTop 1,
    Boundary.log_inf.eventually_ge_atTop (20 * Real.log 2)
  ] with x hC' h hr hb hlog hx hx_pow hl1 hl20
  let R := radius g (2 * x)
  obtain ⟨hr₁, hr₂, hr₃, hr₄⟩ := hr
  refine ⟨hx, hx_pow, hl1, hl20, hr₁, hr₂, ?_⟩
  intro D K L M hD
  have hx' : 1 ≤ x := by omega
  have hm := hD.lower.trans (Nat.cast_le.mpr hD.order)
  have hv : (x : ℝ) ^ (1 - η) ≤ 2 * (x : ℝ) ^ (1 - η) :=
    le_mul_of_one_le_left (by positivity) (by norm_num)
  have hvb := h L M M K (flag D) le_rfl (Or.inr hD.lower) hm (hD.top.trans hv)
    hD.large (hD.height.trans hv) hD.area (fun d _ => by simp [flag]; split <;> norm_num)
  have hsum : (∑ n ∈ Icc 1 (R ^ 2), (n.divisors.card : ℝ) ^ 2 * delta D K L M n) ≤
      B * x * (Real.log x) ^ (-(16 : ℝ)) := by
    apply le_trans _ hvb
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hr₃)
      (fun n _ _ => mul_nonneg (sq_nonneg _) (convAPError_nonneg _ _ _ _))
  have he := bill_bound x hD.prime_rows hD.rows (by positivity) (hr₃.trans hr₄) hx'
  have hm' : bill x R (prim L M ×ˢ D) ≤
      B * x * (Real.log x) ^ (-(16 : ℝ)) + 2 * (1 + Real.log x) ^ 9 * (4 * x / (x : ℝ) ^ η) := by
    apply he.trans
    exact add_le_add hsum (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by linarith only [hD.area]) (by positivity)) (by positivity))
  have hfee : price x * bill x R (prim L M ×ˢ D) ≤ slot x := by
    have hnn : 0 ≤ bill x R (prim L M ×ˢ D) := sum_nonneg (fun _ _ => by positivity)
    exact (mul_le_mul hlog hm' hnn (sq_nonneg _)).trans hb
  have hraw := square_upper hx' hr₁ hC' (prim L M ×ˢ D)
  rw [sum_product, sum_comm, card_product, Nat.cast_mul] at hraw
  rw [sum_const, nsmul_eq_mul, mul_comm (D.card : ℝ)]
  have hraw' :
      (∑ y ∈ D, ∑ x_1 ∈ prim L M, pay x R (x_1 * y)) ≤
        (1 / g + ε) * ((prim L M).card * D.card) + slot x :=
    hraw.trans (add_le_add le_rfl hfee)
  refine le_trans ?_ hraw'
  apply le_of_eq
  refine sum_congr rfl fun d _ => ?_
  exact sum_congr rfl (fun q _ => by rw [mul_comm d q])

end Conjectures.Goldbach.RoughFixedRadiusSieveRectangleProof

open Conjectures.Goldbach.RoughFixedRadiusSieveRectangleProof

theorem Conjectures.Goldbach.RoughFixedRadiusSieveRectangle : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    let D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
    let Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
    let H := fun (g : ℝ) (N m : ℕ) =>
      let R := ⌊(N:ℝ)^g⌋₊
      let c := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
        ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
      (∑ d ∈ (D N R).filter (fun d => d ∣ m), c d)^2
    let box := fun (a : ℝ) (N d : ℕ) => (N:ℝ)^a ≤ d ∧ (d:ℝ) ≤ (N:ℝ)^(1-a)
    let row := fun (a : ℝ) (N d : ℕ) => box a N d ∧ (N:ℝ)^a ≤ (d.minFac:ℝ)
    ∀ a g : ℝ, 0 < a → a < 1/4 → 0 < g → g < 1/4 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
    ∀ (F : Finset ℕ) (K l h : ℕ), box a N K → box a N l → box a N h → l ≤ h →
      K*h ≤ N → (∀ d ∈ F, row a N d ∧ d ≤ K) →
      let Q := (Finset.Ioc l h).filter Nat.Prime
      Real.log N / S N * (∑ d ∈ F, ∑ q ∈ Q, H g N (N-d*q)) ≤
        (1/g+ε)*F.card*Q.card + (N:ℝ)/(Real.log N)^12) := by
  dsimp only
  intro a g ha _ha' hg hg' ε hε
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (fixed_radius_rectangular ha hg hg' hε)
  refine ⟨2 * X₀, ?_⟩
  intro N hMN hEven F K l h hboxK hboxl hboxh hlh hKh hF
  obtain ⟨x, hNx⟩ := even_iff_two_dvd.mp hEven
  subst hNx
  have hx_ge : X₀ ≤ x := by omega
  obtain ⟨hx2, hx_pow, hl1, hl20, hRect⟩ := hX₀ x hx_ge
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hx_nn : (0 : ℝ) ≤ (x : ℝ) := hx_pos.le
  have hcast2x : ((2 * x : ℕ) : ℝ) = 2 * (x : ℝ) := by push_cast; ring
  have hpow_lo : (x : ℝ) ^ (a / 2) ≤ ((2 * x : ℕ) : ℝ) ^ a := by
    calc
      (x : ℝ) ^ (a / 2) ≤ (x : ℝ) ^ a :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ (2 * (x : ℝ)) ^ a :=
        Real.rpow_le_rpow hx_nn (by linarith) ha.le
      _ = ((2 * x : ℕ) : ℝ) ^ a := by rw [hcast2x]
  have hpow_hi : ((2 * x : ℕ) : ℝ) ^ (1 - a) ≤ (x : ℝ) ^ (1 - a / 2) := by
    have h2pow : (2 : ℝ) ^ (1 - a) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_one] at h2pow
    calc
      ((2 * x : ℕ) : ℝ) ^ (1 - a) = (2 * (x : ℝ)) ^ (1 - a) := by rw [hcast2x]
      _ = (2 : ℝ) ^ (1 - a) * (x : ℝ) ^ (1 - a) :=
          Real.mul_rpow (by norm_num) hx_nn
      _ ≤ (x : ℝ) ^ (a / 2) * (x : ℝ) ^ (1 - a) :=
          mul_le_mul_of_nonneg_right (h2pow.trans hx_pow) (Real.rpow_nonneg hx_nn _)
      _ = (x : ℝ) ^ (1 - a / 2) := by
          rw [← Real.rpow_add hx_pos]
          congr 1
          ring
  have hBlock : PrimeSimplex.Upper.Block x (a / 2) F K l h := by
    refine ⟨hlh, hpow_lo.trans hboxl.1, hpow_lo.trans hboxK.1,
      hboxh.2.trans hpow_hi, hboxK.2.trans hpow_hi, ?_, ?_⟩
    · have hmul : h * K ≤ 2 * x := by
        rw [Nat.mul_comm]
        exact hKh
      exact_mod_cast hmul
    · refine ⟨?_, ?_⟩
      · intro d hd
        have hd_info := hF d hd
        have hd_ge_real : (1 : ℝ) ≤ (d : ℝ) := by
          have h2le : (2 : ℝ) ≤ (d : ℝ) := hx_pow.trans (hpow_lo.trans hd_info.1.1.1)
          linarith
        have hd1 : 1 ≤ d := by exact_mod_cast hd_ge_real
        exact Finset.mem_Icc.mpr ⟨hd1, hd_info.2⟩
      · intro d hd p hp hdvd
        have hd_info := hF d hd
        have hmin : d.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hdvd
        exact hpow_lo.trans (hd_info.1.2.trans (Nat.cast_le.mpr hmin))
  have hMain := hRect.2.2 F K l h hBlock
  rw [Finset.sum_const, nsmul_eq_mul] at hMain
  have hSlot := slot_le_even hl1 hl20
  let R : ℕ := PrimeSimplex.radius g (2 * x)
  have hLHS_eq :
      Real.log ((2 * x : ℕ) : ℝ) / PrimeSimplex.series (2 * x) *
        (∑ d ∈ F, ∑ q ∈ (Finset.Ioc l h).filter Nat.Prime,
          (∑ t ∈ ((Finset.Icc 1 ⌊((2 * x : ℕ) : ℝ) ^ g⌋₊).filter
              (fun t => Squarefree t ∧ t.Coprime (2 * x))).filter
              (fun t => t ∣ 2 * x - d * q),
            ChenG3SwitchedUpper.lambda (2 * x) R t) ^ 2) =
      ∑ d ∈ F, ∑ q ∈ PrimeSimplex.Upper.prim l h,
        PrimeSimplex.Upper.pay x R (d * q) := by
    have hprice :
        Real.log ((2 * x : ℕ) : ℝ) / PrimeSimplex.series (2 * x) =
          PrimeSimplex.Upper.price x := by
      unfold PrimeSimplex.Upper.price
      rw [hcast2x]
    rw [hprice, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [Finset.mul_sum]
    have hQ : (Finset.Ioc l h).filter Nat.Prime = PrimeSimplex.Upper.prim l h := by
      ext q
      simp [PrimeSimplex.Upper.prim]
    rw [hQ]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hd_le : d ≤ K := (hF d hd).2
    have hq_le : q ≤ h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
    have hdq_le : d * q ≤ 2 * x := (Nat.mul_le_mul hd_le hq_le).trans hKh
    unfold PrimeSimplex.Upper.pay
    congr 1
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [Finset.mem_filter, ChenG3SwitchedUpper.Dset, PrimeSimplex.radius, R,
      Nat.modEq_iff_dvd' hdq_le]
  calc
    Real.log ((2 * x : ℕ) : ℝ) / PrimeSimplex.series (2 * x) *
        (∑ d ∈ F, ∑ q ∈ (Finset.Ioc l h).filter Nat.Prime,
          (∑ t ∈ ((Finset.Icc 1 ⌊((2 * x : ℕ) : ℝ) ^ g⌋₊).filter
              (fun t => Squarefree t ∧ t.Coprime (2 * x))).filter
              (fun t => t ∣ 2 * x - d * q),
            ChenG3SwitchedUpper.lambda (2 * x) R t) ^ 2)
      = ∑ d ∈ F, ∑ q ∈ PrimeSimplex.Upper.prim l h,
          PrimeSimplex.Upper.pay x R (d * q) := hLHS_eq
    _ ≤ (1 / g + ε) * ((F.card : ℝ) * (((Finset.Ioc l h).filter Nat.Prime).card : ℝ)) +
          PrimeSimplex.Upper.slot x := by
        have hcardQ :
            (PrimeSimplex.Upper.prim l h).card =
              ((Finset.Ioc l h).filter Nat.Prime).card := by
          apply congrArg Finset.card
          ext q
          simp [PrimeSimplex.Upper.prim]
        simpa only [hcardQ] using hMain
    _ ≤ (1 / g + ε) * (F.card : ℝ) * (((Finset.Ioc l h).filter Nat.Prime).card : ℝ) +
          ((2 * x : ℕ) : ℝ) / (Real.log ((2 * x : ℕ) : ℝ)) ^ 12 := by
        linarith [hSlot]
end
