import Mathlib

/-! The private normalizer lower bound is adapted from the verified
`Conjectures.Bsd.ClosureErNormalizerLower` in the Goldbach-Proofs repository
at b19f0786f7967ca6d33055b6408186dd60f00599 (Apache-2.0). It is included
for the frozen Mathlib-only dependency list. The elementary withDensity
comparisons use the same argument as the local WindAngularMassBlock proof. -/
namespace HousingGoodcellLocal
open Set MeasureTheory in
private theorem normerLower : (by classical exact
  let rootTau : ℝ := Real.sqrt (2 * Real.pi)
  let normalizer : ℕ → ℝ := fun n =>
    (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((r / rootTau) ^ n * ((rootTau⁻¹) ^ n * Real.exp (-((r / rootTau) ^ 2 / 2))))).toReal
  ∀ (n : ℕ), (1 / 10 : ℝ) ^ (n + 1) ≤ (normalizer n)) := by
  intro c normer n
  have cp : 0 < c := by unfold c; positivity
  have sq : c^2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have lo : 6 ≤ c^2 := by linarith [Real.pi_gt_three]
  have hi : c^2 ≤ 10 := by linarith [Real.pi_lt_four]
  let F := fun x : ℝ => (x/c)^n * (c⁻¹^n * Real.exp (-((x/c)^2/2)))
  have hf : IntegrableOn F (Ioi 0) := by
    have aux := integrableOn_rpow_mul_exp_neg_mul_sq
      (show 0 < 1/(2*c^2) by positivity) (show (-1:ℝ) < (n:ℝ) by linarith [(Nat.cast_nonneg (α:=ℝ) n)])
    have he : F = fun x : ℝ => c⁻¹^n * c⁻¹^n *
        (x^(n:ℝ) * Real.exp (-(1/(2*c^2))*x^2)) := by
      funext x
      have hr : -((x/c)^2/2) = -(1/(2*c^2))*x^2 := by ring
      dsimp [F]
      rw [hr,Real.rpow_natCast,div_eq_mul_inv,mul_pow]
      ring
    rw [he]
    exact aux.const_mul _
  have nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] F := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    change 0 < x at hx
    change 0 ≤ F x
    unfold F; positivity
  have sub : Icc (1:ℝ) 2 ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le zero_lt_one hx.1
  change _ ≤ (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (F x)).toReal
  rw [← integral_eq_lintegral_of_nonneg_ae nn hf.aestronglyMeasurable]
  refine le_trans ?_ (setIntegral_mono_set hf nn (Filter.Eventually.of_forall sub))
  let b := (1/10:ℝ)^(n+1)
  have h : b = ∫ _ in Icc (1:ℝ) 2, b := by
    rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
    norm_num
  change b ≤ _
  rw [h]
  refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) (hf.mono_set sub)
    measurableSet_Icc ?_
  intro x hx
  obtain ⟨h₁,h₂⟩ := hx
  have pw : 1/10 ≤ x/c^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have t : (x/c)^2 ≤ 1 := by
    rw [div_pow,div_le_one (by positivity)]
    nlinarith
  have bd : 1/10 ≤ Real.exp (-((x/c)^2/2)) := by
    linarith [Real.add_one_le_exp (-((x/c)^2/2))]
  dsimp [F,b]
  rw [← mul_assoc,← mul_pow,show (x/c)*c⁻¹ = x/c^2 by ring,pow_succ]
  gcongr


open MeasureTheory Set

private theorem box_volume {ι : Type*} [Fintype ι] (c w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    let rect : Set (ι → ℝ) := {x | ∀ i, |x i - c i| ≤ w i / 2}
    MeasurableSet rect ∧ volume rect ≠ ⊤ ∧ volume.real rect = ∏ i, w i := by
  intro rect
  let a := fun i => c i - w i / 2
  let b := fun i => c i + w i / 2
  have he : rect = Icc a b := by
    ext x
    change (∀ i, |x i - c i| ≤ w i / 2) ↔ (a ≤ x ∧ x ≤ b)
    constructor
    · intro h
      constructor <;> intro i <;> have hi := abs_le.mp (h i) <;>
        dsimp [a, b] <;> linarith
    · rintro ⟨ha, hb⟩ i
      apply abs_le.mpr
      have h1 := ha i
      have h2 := hb i
      dsimp [a, b] at h1 h2
      constructor <;> linarith
  rw [he]
  refine ⟨measurableSet_Icc, ?_, ?_⟩
  · rw [Real.volume_Icc_pi]
    exact ENNReal.prod_ne_top (by intros; exact ENNReal.ofReal_ne_top)
  · change (volume (Icc a b)).toReal = _
    rw [Real.volume_Icc_pi_toReal (show a ≤ b by
      intro i; dsimp [a,b]; linarith [hw i])]
    congr 1
    funext i
    dsimp [a,b]
    ring

set_option maxRecDepth 30000 in
private theorem radius_bound (d : ℕ) (s z eps : ℝ) (tag : Fin 6 → ℝ) (c w : Fin d → ℝ)
    (hd : (1000 : ℝ) ≤ d) (hs : 0 < s) (hs1 : s ≤ 1) (hsd : (d : ℝ)^2*s ≤ 1)
    (hzp : 1 ≤ z * s^1000) (heps : eps ≤ 1)
    (htag : ∀ i, |tag i| ≤ (d : ℝ))
    (hc : ∀ i, |c i - z| ≤ s ^ 1000) (hw : ∀ i, w i ≤ s ^ 1000) :
    let rad : (Option (Fin d ⊕ Fin 6) → ℝ) → ℝ := fun p =>
      ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Option (Fin d ⊕ Fin 6)))‖
    let dir : ((Fin d ⊕ Fin 6) → ℝ) → Option (Fin d ⊕ Fin 6) → ℝ := fun x =>
      fun | none => 1 | some i => x i
    ∀ x : (Fin d ⊕ Fin 6) → ℝ,
      (∀ i, |x i - Sum.elim c tag i| ≤ Sum.elim w (fun _ => eps) i / 2) →
      |rad (dir x) - Real.sqrt (d:ℝ) * z| ≤ s ^ 500 * (Real.sqrt (d:ℝ) * z) := by
  intro rad dir x hx
  have hdn : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
  have hdp : 0 < (d:ℝ) := by linarith
  have hz : 0 ≤ z := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn.le (pow_nonneg hs.le 1000)
    linarith
  have ht1 : s ^ 1000 ≤ 1 := pow_le_one₀ hs.le hs1
  let v : Option (Fin d ⊕ Fin 6) → ℝ :=
    fun | some (Sum.inl _) => z | _ => 0
  let u := dir x - v
  have hv : rad v = Real.sqrt (d:ℝ) * z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hz)).mp
    change ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Option (Fin d ⊕ Fin 6)))‖ ^ 2
      = (Real.sqrt (d:ℝ)*z)^2
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hdn,
      Fintype.sum_option, Fintype.sum_sum_type]
    have h1 : (∑ i : Fin d, v (some (.inl i)) ^ 2) = (d : ℝ) * z ^ 2 := by simp [v]
    simp [v, h1]
  have hu (i : Option (Fin d ⊕ Fin 6)) : |u i| ≤ 2 * (d:ℝ) := by
    rcases i with _ | (i | i)
    · change |(1 : ℝ) - 0| ≤ _
      rw [sub_zero, abs_one]
      linarith
    · change |x (.inl i) - z| ≤ _
      calc
        _ ≤ |x (.inl i) - c i| + |c i - z| := abs_sub_le _ _ _
        _ ≤ w i / 2 + s ^ 1000 := add_le_add (hx (.inl i)) (hc i)
        _ ≤ _ := by linarith [hw i]
    · change |x (.inr i) - 0| ≤ _
      calc
        _ ≤ |x (.inr i) - tag i| + |tag i - 0| := abs_sub_le _ _ _
        _ ≤ eps/2 + (d:ℝ) := add_le_add (hx (.inr i)) (by simpa using htag i)
        _ ≤ _ := by linarith
  have hu2 : rad u ≤ 4*(d:ℝ)*Real.sqrt (d:ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Option (Fin d ⊕ Fin 6)))‖ ^ 2 ≤ _
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      (∑ i, u i ^ 2) ≤ ∑ _ : Option (Fin d ⊕ Fin 6), (2*(d:ℝ))^2 :=
        Finset.sum_le_sum fun i _ => by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 2*(d:ℝ) by positivity)).mpr (hu i)
      _ = ((d:ℝ) + 7) * (2*(d:ℝ)) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_option,
          Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        ring
      _ ≤ (4*(d:ℝ)) * (2*(d:ℝ))^2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by rw [mul_pow (4*(d:ℝ)) (Real.sqrt (d:ℝ)), Real.sq_sqrt hdn]; ring
  have hdiff : |rad (dir x) - rad v| ≤ rad u := by
    simpa only [rad, u, ← WithLp.toLp_sub] using abs_norm_sub_norm_le
      (WithLp.toLp 2 (dir x) : EuclideanSpace ℝ (Option (Fin d ⊕ Fin 6)))
      (WithLp.toLp 2 v : EuclideanSpace ℝ (Option (Fin d ⊕ Fin 6)))
  have hsd' : (4:ℝ) * d * s ≤ 1 := by
    calc
      _ ≤ (d:ℝ)^2*s := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((d:ℝ)-4)]) hs.le
      _ ≤ _ := hsd
  have he : 4*(d:ℝ) ≤ s^500 * z := by
    have h5 : s ^ 500 ≤ s := by
      simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs1 (show 1 ≤ 500 by decide)
    have h' : (4 : ℝ)*d * s^500 ≤ 1 :=
      (mul_le_mul_of_nonneg_left h5 (by positivity)).trans hsd'
    refine le_of_mul_le_mul_right (a := s^500) ?_ (pow_pos hs 500)
    calc
      4*(d:ℝ) * s^500 ≤ 1 := h'
      _ ≤ (s^500 * z) * s^500 := by
        rw [show (s^500 * z)*s^500 = z*s^1000 by
          calc
            (s^500*z)*s^500 = z*(s^500*s^500) := by ac_rfl
            _ = z*s^1000 := congrArg (z * ·) (pow_add s 500 500).symm]
        exact hzp
  rw [← hv]
  exact hdiff.trans (hu2.trans (by
    rw [hv, show s^500 * (Real.sqrt (d:ℝ) * z) = (s^500*z)*Real.sqrt (d:ℝ) by ring]
    exact mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)))

private theorem relative_power (q : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hq : 2*(q:ℝ)*ρ ≤ 1) :
    1 - (q:ℝ)*ρ ≤ ((1+ρ)^q)⁻¹ ∧ ((1-ρ)^q)⁻¹ ≤ 1+2*(q:ℝ)*ρ := by
  have hqn : 0 ≤ (q:ℝ)*ρ := mul_nonneg (Nat.cast_nonneg _) hρ
  have hqp : 0 < 1 - (q:ℝ)*ρ := by linarith
  have hb := one_add_mul_le_pow (a := -ρ) (by linarith) q
  have hb' : 1 - (q:ℝ)*ρ ≤ (1-ρ)^q := by
    simpa [sub_eq_add_neg, mul_neg] using hb
  constructor
  · apply hb'.trans
    rw [← inv_pow]
    apply pow_le_pow_left₀ (by linarith) _ q
    rw [← one_div]
    apply (le_div_iff₀ (by linarith)).2
    nlinarith [sq_nonneg ρ]
  · refine (inv_le_inv₀ (pow_pos (by linarith) _) hqp).mpr hb' |>.trans ?_
    rw [← one_div]
    apply (div_le_iff₀ hqp).2
    nlinarith [mul_nonneg hqn (show 0 ≤ 1-2*((q:ℝ)*ρ) by linarith)]

private theorem measure_sandwich {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (B : Set X)
    (hm : MeasurableSet B) (hfin : μ B ≠ ⊤) (l u : ℝ)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hp : ∀ x ∈ B, l ≤ f x ∧ f x ≤ u) :
    l * μ.real B ≤ (μ.withDensity fun x => ENNReal.ofReal (f x)).real B ∧
    (μ.withDensity fun x => ENNReal.ofReal (f x)).real B ≤ u * μ.real B := by
  let ν := μ.withDensity fun x => ENNReal.ofReal (f x)
  have hconst (a : ENNReal) : (∫⁻ _ in B, a ∂μ) = a * μ B := by
    rw [lintegral_const, Measure.restrict_apply_univ]
  have hlo : ENNReal.ofReal l * μ B ≤ ν B := by
    rw [show ν B = _ from withDensity_apply _ hm, ← hconst]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := μ) hm] with x hx
    exact ENNReal.ofReal_le_ofReal (hp x hx).1
  have hhi : ν B ≤ ENNReal.ofReal u * μ B := by
    rw [show ν B = _ from withDensity_apply _ hm, ← hconst]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := μ) hm] with x hx
    exact ENNReal.ofReal_le_ofReal (hp x hx).2
  have ht := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin (a := ENNReal.ofReal u)
  have hν := ne_top_of_le_ne_top ht hhi
  exact ⟨by simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hl]
    using ENNReal.toReal_mono hν hlo,
    by simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hu]
    using ENNReal.toReal_mono ht hhi⟩

end HousingGoodcellLocal

set_option maxRecDepth 30000 in
open MeasureTheory Set HousingGoodcellLocal in
theorem Conjectures.Bsd.ClosureHousingGoodcellMassBlock : (by
  classical
  exact
    ∀ (d : ℕ) (s zmin M eps z : ℝ) (tag : Fin 6 → ℝ) (c w : Fin d → ℝ),
          (1000 : ℝ) ≤ (d : ℝ) → 0 < s → (d : ℝ) ^ 2 * s ≤ 1 →
          1 / s ^ 1000 ≤ zmin → zmin ≤ M → 0 < eps → eps * M ^ 10 ≤ 1 →
          zmin ≤ z → z ≤ M → (∀ i, |tag i| ≤ (d : ℝ)) →
          (∀ i, |c i - z| ≤ s ^ 1000) → (∀ i, 1 / M ≤ w i) → (∀ i, w i ≤ s ^ 1000) →
          let rootTau : ℝ := Real.sqrt (2 * Real.pi)
          let normalizer : ℕ → ℝ := fun n =>
            (∫⁻ r in Set.Ioi (0 : ℝ),
              ENNReal.ofReal ((r / rootTau) ^ n *
                ((rootTau⁻¹) ^ n * Real.exp (-((r / rootTau) ^ 2 / 2))))).toReal
          let dir : ((Fin d ⊕ Fin 6) → ℝ) → Option (Fin d ⊕ Fin 6) → ℝ := fun x =>
            fun | none => 1 | some i => x i
          let radius : (Option (Fin d ⊕ Fin 6) → ℝ) → ℝ := fun p =>
            ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Option (Fin d ⊕ Fin 6)))‖
          let dim : ℕ := Fintype.card (Option (Fin d ⊕ Fin 6))
          let dens : ℝ → ℝ := fun r => normalizer dim / r ^ (dim + 1)
          let angular : MeasureTheory.Measure ((Fin d ⊕ Fin 6) → ℝ) :=
            (MeasureTheory.volume : MeasureTheory.Measure ((Fin d ⊕ Fin 6) → ℝ)).withDensity
              (fun x => ENNReal.ofReal (dens (radius (dir x))))
          let rect : Set ((Fin d ⊕ Fin 6) → ℝ) :=
            {x | ∀ i, |x i - Sum.elim c tag i| ≤ Sum.elim w (fun _ => eps) i / 2}
          let mass : ℝ := (angular).real rect
          let factor : ℝ := dens (Real.sqrt (d : ℝ)) * eps ^ 6
          let payload : ℝ := (∏ i, w i) / z ^ (d + 8)
          MeasureTheory.volume.real rect = (∏ i, w i) * eps ^ 6 ∧
          (∀ q : (Fin d ⊕ Fin 6) → ℝ,
            (∀ i, |q i - Sum.elim c tag i| ≤ Sum.elim w (fun _ => eps) i / 2) →
            |radius (dir q) - Real.sqrt (d : ℝ) * z| ≤ s ^ 500 * (Real.sqrt (d : ℝ) * z)) ∧
          |mass - factor * payload| ≤ s ^ 490 * (factor * payload) ∧
          (M ^ (100000 * d) ≤ eps⁻¹ → eps ^ 100 ≤ mass)) := by
  classical
  intro d s zmin M eps z tag c w hd hs hds hzmin hzminM heps hepsM hzzmin hzM
    htag hc hwlo hwhi rootTau normalizer dir radius dim dens angular rect mass factor payload
  have hdn : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
  have hd1 : 1 ≤ (d:ℝ) := by linarith
  have hdle : (d:ℝ) ≤ (d:ℝ)^2 := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hd1 hdn
  have hs1 : s ≤ 1 :=
    (by simpa using mul_le_mul_of_nonneg_right (hd1.trans hdle) hs.le :
      s ≤ (d:ℝ)^2 * s).trans hds
  have hsmall (x : ℝ) (hx : x ≤ (d:ℝ)^2) : x * s ≤ 1 :=
    (mul_le_mul_of_nonneg_right hx hs.le).trans hds
  have hpow (n : ℕ) (hn : 1 ≤ n) : s^n ≤ s := by
    simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs1 hn
  have htgen (n : ℕ) : 0 < s^n := pow_pos hs n
  have ht : (0 : ℝ) < s^(1000 : ℕ) := htgen (1000 : ℕ)
  have hzpow := (div_le_iff₀ ht).1 (hzmin.trans hzzmin)
  have hdZ : (d:ℝ) ≤ z := le_of_mul_le_mul_right
    (((mul_le_mul_of_nonneg_left (hpow 1000 (by decide)) hdn).trans
      (hsmall _ hdle)).trans hzpow) ht
  have hzp : 0 < z := (by linarith : 0 < (d:ℝ)).trans_le hdZ
  have hM10 : 10 ≤ M := by linarith [hdZ.trans hzM]
  have hM1 : 1 ≤ M := by linarith
  have hMp : 0 < M := by linarith
  have heps1 : eps ≤ 1 := by
    calc
      _ = eps * 1 := by ring
      _ ≤ eps * M ^ 10 := mul_le_mul_of_nonneg_left (one_le_pow₀ hM1) heps.le
      _ ≤ _ := hepsM
  have hwp (i : Fin d) : 0 < w i := (one_div_pos.mpr hMp).trans_le (hwlo i)
  let V := (∏ i, w i) * eps^6
  have hV : 0 ≤ V := mul_nonneg (Finset.prod_nonneg fun i _ => (hwp i).le) (pow_nonneg heps.le _)
  obtain ⟨hrectMeas, hrectFin, hrectVol⟩ :=
    box_volume (Sum.elim c tag) (Sum.elim w (fun _ : Fin 6 => eps))
      (fun i => by cases i with | inl i => exact (hwp i).le | inr i => exact heps.le)
  change MeasurableSet rect at hrectMeas
  change volume rect ≠ ⊤ at hrectFin
  have hvol : volume.real rect = V := by
    rw [hrectVol, Fintype.prod_sum_type]
    simp [V]
  have hdR := radius_bound d s z eps tag c w hd hs hs1 hds hzpow heps1 htag hc hwhi
  let L := Real.sqrt (d:ℝ) * z
  let ρ := s^500
  let q : ℕ := d+8
  have hqdef : dim + 1 = q := by simp [dim,q,Fintype.card_sum]
  have hq' : (q:ℝ) = (d:ℝ) + 8 := by simp [q]
  have hρ : 0 ≤ ρ := pow_nonneg hs.le _
  have hsp : s ≤ 1/2 := by linarith [hsmall 2 (by linarith [hdle])]
  have hρ1 : ρ < 1 := ((hpow 500 (by decide)).trans hsp).trans_lt (by norm_num)
  have hLp : 0 < L := mul_pos (Real.sqrt_pos.2 (by linarith)) hzp
  have hRminus : 0 < L*(1-ρ) := mul_pos hLp (sub_pos.mpr hρ1)
  have hRplus : 0 < L*(1+ρ) := mul_pos hLp (by linarith)
  have hnorm : (1/10:ℝ)^q ≤ normalizer dim := by
    rw [← hqdef]
    exact normerLower dim
  have hnormp : 0 < normalizer dim := (by positivity : 0 < (1/10:ℝ)^q).trans_le hnorm
  have heD (R : ℝ) : dens R = normalizer dim / R ^ q := by
    change normalizer dim / R ^ (dim+1) = _
    rw [hqdef]
  have hDp (R : ℝ) (hR : 0 < R) : 0 < dens R := by rw [heD]; positivity
  have hDm (R1 R2 : ℝ) (h1 : 0 < R1) (h12 : R1 ≤ R2) : dens R2 ≤ dens R1 := by
    rw [heD, heD]
    exact div_le_div_of_nonneg_left hnormp.le (pow_pos h1 _) (pow_le_pow_left₀ h1.le h12 _)
  have hm :
      dens (L*(1+ρ)) * V ≤ mass ∧ mass ≤ dens (L*(1-ρ)) * V := by
    rw [← hvol]
    apply measure_sandwich volume _ rect hrectMeas hrectFin _ _
      (hDp _ hRplus).le (hDp _ hRminus).le
    intro x hx
    have hh : |radius (dir x) - L| ≤ ρ*L := hdR x hx
    have lo : L * (1-ρ) ≤ radius (dir x) := by linarith [(abs_le.mp hh).1]
    have hi : radius (dir x) ≤ L * (1+ρ) := by linarith [(abs_le.mp hh).2]
    exact ⟨hDm _ _ (hRminus.trans_le lo) hi, hDm _ _ hRminus lo⟩
  have hscale (R t : ℝ) : dens (R*t) = dens R / t^q := by
    rw [heD, heD, mul_pow, div_div]
  let T := dens L * V
  have hT : 0 ≤ T := mul_nonneg (hDp _ hLp).le hV
  have hTf : T = factor * payload := by
    change dens (Real.sqrt (d:ℝ) * z) * ((∏ i, w i)*eps^6) =
      (dens (Real.sqrt (d:ℝ))*eps^6) * ((∏ i, w i)/z^(d+8))
    rw [hscale]
    change dens (Real.sqrt (d:ℝ)) / z^(d+8) * ((∏ i, w i)*eps^6) = _
    ring
  have hsρ : 2*(q:ℝ)*ρ ≤ s^490 := by
    have h10 : s^10 ≤ s := hpow 10 (by decide)
    have hh : 2*(q:ℝ)*s ≤ 1 :=
      hsmall _ (by rw [hq']; nlinarith [mul_nonneg hdn (show 0 ≤ (d:ℝ)-3 by linarith)])
    have ht' : 2*(q:ℝ)*s^10 ≤ 1 :=
      (mul_le_mul_of_nonneg_left h10 (by positivity)).trans hh
    dsimp only [ρ]
    rw [show s^500 = s^10*s^490 from pow_add s 10 490, ← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg hs.le _) ht'
  have hrp := relative_power q ρ hρ hρ1
    (hsρ.trans (pow_le_one₀ hs.le hs1))
  have hrL : (1-s^490)*T ≤ mass := by
    calc
      _ ≤ (1-(q:ℝ)*ρ)*T :=
        mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hρ]) hT
      _ ≤ ((1+ρ)^q)⁻¹ * T := mul_le_mul_of_nonneg_right hrp.1 hT
      _ = dens (L*(1+ρ))*V := by rw [hscale]; simp [T, div_eq_mul_inv]; ring
      _ ≤ _ := hm.1
  have hrU : mass ≤ (1+s^490)*T := by
    calc
      _ ≤ dens (L*(1-ρ))*V := hm.2
      _ = ((1-ρ)^q)⁻¹*T := by rw [hscale]; simp [T, div_eq_mul_inv]; ring
      _ ≤ (1+2*(q:ℝ)*ρ)*T := mul_le_mul_of_nonneg_right hrp.2 hT
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hT
  refine ⟨hvol, hdR, ?_, ?_⟩
  · rw [← hTf]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hbig
    have hroot : Real.sqrt (d:ℝ) ≤ M := by
      apply Real.sqrt_le_iff.mpr
      have ha := mul_le_mul_of_nonneg_left hM1 hMp.le
      rw [mul_one, ← pow_two] at ha
      exact ⟨hMp.le, (hdZ.trans hzM).trans ha⟩
    have hRbig : L*(1+ρ) ≤ M^3 := by
      calc
        _ ≤ (M*M)*2 := by
          apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
          exact mul_le_mul hroot hzM hzp.le hMp.le
        _ ≤ _ := by
          rw [pow_succ, pow_two]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hnM : (M⁻¹)^q ≤ normalizer dim :=
      (pow_le_pow_left₀ (inv_nonneg.2 hMp.le)
        (by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hM10) q).trans hnorm
    have hdM : (M⁻¹)^(4*q) ≤ dens (L*(1+ρ)) := by
      rw [heD]
      calc
        _ = (M⁻¹)^q / ((M^3)^q) := by
          rw [div_eq_mul_inv, ← inv_pow (M^3) q, ← inv_pow M 3, ← pow_mul (M⁻¹) 3 q, ← pow_add,
            show 4*q = q + 3*q by omega]
        _ ≤ normalizer dim / ((M^3)^q) := div_le_div_of_nonneg_right hnM (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left hnormp.le (pow_pos hRplus _)
          (pow_le_pow_left₀ hRplus.le hRbig _)
    have hprod : M⁻¹ ^ d ≤ (∏ i, w i) := by
      rw [← Fin.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.2 hMp.le)
        (fun i _ => by simpa only [one_div] using hwlo i)
    have hmass : eps^6 * (M⁻¹)^(5*d+32) ≤ mass := by
      calc
        _ = (M⁻¹)^(4*q) * (M⁻¹^d*eps^6) := by
          rw [← mul_assoc, ← pow_add, show 4*q+d = 5*d+32 by dsimp [q]; omega]
          ring
        _ ≤ dens (L*(1+ρ)) * V :=
          mul_le_mul hdM (mul_le_mul_of_nonneg_right hprod (by positivity))
            (by positivity) (hDp _ hRplus).le
        _ ≤ _ := hm.1
    have hsmallM : eps ≤ (M⁻¹)^(5*d+32) := by
      have he : M^(5*d+32) ≤ eps⁻¹ := (pow_le_pow_right₀ hM1
        (show 5*d+32≤100000*d by
          have hd' : 1000 ≤ d := by exact_mod_cast hd
          omega)).trans hbig
      rw [inv_pow M (5*d+32)]
      simpa using (inv_le_inv₀ (inv_pos.mpr heps)
        (pow_pos hMp (5*d+32))).mpr he
    calc
      eps^100 ≤ eps^7 := pow_le_pow_of_le_one heps.le heps1 (by decide)
      _ = eps^6*eps := by rw [← pow_succ]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsmallM (by positivity)).trans hmass
