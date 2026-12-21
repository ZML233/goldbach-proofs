import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part007

/- SPDX-License-Identifier: Apache-2.0
   Weighted prime intervals above the rough cutoff. The level change follows
   Goldbach-Proofs contributors, WeakChenUnrestrictedComplementMass.ChenHighTwist
   at d48a8dcf. The interval bound and Abel estimate are from
   Dyadic2kLitHighModulusGhClosure.Part007. -/
noncomputable section
namespace L4Edge
open Filter Finset Goldbach.Dyadic2k.HighModulus
open scoped Classical
open private Dyadic2k.P3star.norm_abel_sum_le from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part007

private theorem sqrt_log_saving {H Q X V C : ℝ} (U : ℕ)
    (hH : 2 ≤ H) (hQ : 1 ≤ Q) (hQ' : Q ≤ H ^ 4)
    (hX : 1 ≤ X) (hXV : X ≤ V) (hV : V ≤ H) (hC : 0 < C)
    (hbig : (432 * C * Real.log H ^ (U + 3)) ^ 2 ≤ V) :
    C * Real.sqrt X * Real.log (2 * Q * X) ^ 2 ≤ V / (12 * Real.log H ^ (U + 1)) := by
  have hL : 0 < Real.log H := Real.log_pos (by linarith)
  have hz : 1 ≤ 2*Q*X :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hQ) hX
  have hm := Real.log_nonneg hz
  have hH0 : 0 < H := by linarith
  have hQ0 : 0 < Q := by linarith
  have hX0 : 0 < X := by linarith
  have hV0 : 0 < V := hX0.trans_le hXV
  have hXH := hXV.trans hV
  have hl : Real.log (2*Q*X) ≤ 6*Real.log H := by
    calc
      _ ≤ Real.log (H^6) := by
        apply Real.log_le_log (by positivity)
        calc
          _ ≤ H * H^4 * H := by gcongr
          _ = _ := by ring
      _ = _ := by rw [Real.log_pow]; norm_num
  have hs : 432*C*Real.log H^(U+3) ≤ Real.sqrt V := by
    exact (Real.le_sqrt (by positivity) hV0.le).mpr hbig
  rw [le_div_iff₀ (by positivity : 0 < 12*Real.log H^(U+1))]
  have hXV' := Real.sqrt_le_sqrt hXV
  calc
    _ ≤ C * Real.sqrt V * (6*Real.log H)^2 * (12*Real.log H^(U+1)) := by gcongr
    _ = Real.sqrt V * (432*C*Real.log H^(U+3)) := by ring
    _ ≤ Real.sqrt V * Real.sqrt V := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = V := Real.mul_self_sqrt hV0.le

private theorem abel_interval_weight (u v : ℕ) (f : ℕ → ℂ) (g : ℕ → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hg : Antitone g) (hg' : ∀ i, 0 ≤ g i ∧ g i ≤ 2)
    (hf : ∀ i : ℕ, u ≤ i → i ≤ v → ‖∑ p ∈ (Icc u i).filter Nat.Prime, f p‖ ≤ M) :
    ‖∑ p ∈ (Icc u v).filter Nat.Prime, ((g p - 1 : ℝ) : ℂ) * f p‖ ≤ 3 * M := by
  let F (p : ℕ) := if u ≤ p ∧ p.Prime then f p else 0
  have restrict_sum (i : ℕ) (w : ℕ → ℂ) :
      ∑ p ∈ range (i+1), w p * F p = ∑ p ∈ (Icc u i).filter Nat.Prime, w p * f p := by
    have eq : ((range (i+1)).filter fun p => u ≤ p ∧ p.Prime) =
        (Icc u i).filter Nat.Prime := by
      ext p
      simp only [mem_filter,mem_range,mem_Icc,Nat.lt_succ_iff]
      tauto
    rw [← eq, sum_filter]
    apply sum_congr rfl
    intro p _
    simp [F, mul_ite]
  have hp : ∀ i ≤ v, ‖∑ j ∈ range (i+1), F j‖ ≤ M := by
    intro i hi
    have hr := restrict_sum i (fun _ => 1)
    simp only [one_mul] at hr
    rw [hr]
    by_cases h : u ≤ i
    · exact hf i h hi
    · simpa [Icc_eq_empty_of_lt (not_le.mp h)] using hM
  have hab := Dyadic2k.P3star.norm_abel_sum_le F g v hg (fun i => (hg' i).1) hp
  have he : (∑ p ∈ (Icc u v).filter Nat.Prime, ((g p - 1 : ℝ) : ℂ) * f p) =
      (∑ p ∈ range (v+1), g p • F p) - ∑ p ∈ range (v+1), F p := by
    rw [← restrict_sum v (fun p => ((g p - 1 : ℝ) : ℂ)),← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    simp [Complex.real_smul,sub_mul]
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  nlinarith [hp v le_rfl,(hg' 0).2]

theorem twist (hgrh : DirichletGRH) (U : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → (q:ℝ) ≤ (Real.log H)^U →
    ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (H:ℝ)^3 →
    let ψ := χ.changeLevel (dvd_mul_right q b)
    ∀ u v : ℕ, ablRoughPrimeBound (H:ℝ) < u → u ≤ v → v ≤ H →
    ∀ g : ℕ → ℝ, Antitone g → (∀ r, 0 ≤ g r ∧ g r ≤ 2) →
    ‖∑ p ∈ (Icc u v).filter Nat.Prime, ((g p - 1 : ℝ):ℂ) * ψ (p : ZMod (q*b))‖ ≤
      (v:ℝ)/(4*Real.log H^(U+1)) := by
  obtain ⟨C,hC,hprime⟩ := Dyadic2k.P3star.grh_prime_interval_nonprincipal hgrh
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 2, ht.eventually
      (abl_eventually_logPower_mul_le_rpow U (show (0:ℝ)<1 by norm_num)
        (show (0:ℝ)<1 by norm_num)),
    ht.eventually (abl_eventually_logPower_le_roughCutoff ((U+3)*2)
      (show 0 < (432*C)^2 by positivity)),
    ht.eventually (abl_eventually_logPower_le_roughCutoff 0
      (show (0:ℝ) < 3 by norm_num))]
    with H hH hqH hs h3
  rw [one_mul,Real.rpow_one] at hqH
  rw [pow_zero,mul_one] at h3
  have hH' : (2:ℝ) ≤ H := by exact_mod_cast hH
  have hl := Real.log_pos (show (1:ℝ)<H by linarith)
  intro q _ χ hχ hq b hb hb'
  have : NeZero b := ⟨hb.ne'⟩
  intro ψ
  have hψ : ψ ≠ 1 := fun e =>
    hχ (DirichletCharacter.changeLevel_injective (dvd_mul_right q b)
      (e.trans (DirichletCharacter.changeLevel_one _).symm))
  have hd : ((q*b:ℕ):ℝ) ≤ (H:ℝ)^4 := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (H:ℝ) * (H:ℝ)^3 := mul_le_mul (hq.trans hqH) hb' (by positivity) (by positivity)
      _ = _ := by ring
  intro u v hu huv hv g hg hg'
  have hu' : ablRoughCutoff (H:ℝ) < (u:ℝ) := Nat.lt_of_floor_lt hu
  have hu3 : 3 ≤ u := by exact_mod_cast (h3.trans hu'.le)
  have hbig : (432*C*Real.log H^(U+3))^2 ≤ (v:ℝ) := by
    rw [mul_pow,← pow_mul]
    exact hs.trans (hu'.le.trans (by exact_mod_cast huv))
  have hd1 : (1:ℝ) ≤ ((q*b:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ q*b from NeZero.pos (q*b))
  have hmain := abel_interval_weight u v (fun p => ψ (p : ZMod (q*b))) g
    (M := (v:ℝ)/(12*Real.log H^(U+1))) (by positivity) hg hg'
  refine le_trans (hmain ?_) ?_
  · intro j hj hjv
    have he : (Icc u j).filter Nat.Prime = Dyadic2k.P3star.primeInterval (u-1) j := by
      ext p
      simp only [Dyadic2k.P3star.primeInterval,mem_filter,mem_Icc,mem_Ioc]
      rw [show u-1 < p ↔ u ≤ p by omega]
    rw [he]
    refine (hprime (q*b) ψ hψ (u-1) j (by omega) (by omega)).trans ?_
    exact sqrt_log_saving U hH' hd1 hd
      (by exact_mod_cast (show 1 ≤ j by omega)) (by exact_mod_cast hjv)
      (by exact_mod_cast hv) hC hbig
  · apply le_of_eq
    ring

end L4Edge
end
