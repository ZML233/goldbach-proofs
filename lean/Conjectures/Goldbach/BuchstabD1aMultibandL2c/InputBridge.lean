import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Requested
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.TagBounds

section
/- The logarithmic count keeps exactly the prime inputs that survive at
   the original cutoff. Odd primes cannot fall on the cutoff for even N. -/
noncomputable section
namespace L2cAlt
open Finset Filter WangSieve L2cCurve
open Dyadic2k.RI (sieveSetIndicator)
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Classical
variable {N p : ℕ} {l : Box} {g : ℝ} {up : Bool}

theorem ordered_scale (N : ℕ) : L2c07.Ordered.scale N = base N := rfl

theorem base_positive (hn : 1 < N) : 0 < base N := by
  have hs : 0 < sing N := lt_of_lt_of_le (by norm_num) (sing_half N)
  have hl := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < N)
  exact div_pos (mul_pos hs (by positivity)) hl

theorem survived_iff (hev : Even N) (hp : p < N) :
    L2c07.hasSurvived N (N-p) ↔ ∀ q ∈ primeSet (7/100) N, ¬q ∣ N-p := by
  constructor
  · intro h q hq hd
    obtain ⟨hq,ho,hN,hu⟩ := primeSet_mem.mp hq
    have ht : 2 < q := lt_of_le_of_ne hq.two_le (by
      rintro rfl
      exact (by decide : ¬ Odd (2:ℕ)) ho)
    have hqN := (Nat.le_of_dvd (Nat.sub_pos_of_lt hp) hd).trans (Nat.sub_le N p)
    have ha : q ∈ L2c07.allowed N :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),hq,ht,hN⟩
    exact h q ha (lt_of_le_of_ne hu (odd_ne_rpow hev ho)) hd
  intro h q hq hx
  obtain ⟨_,hq,ht,hN⟩ := mem_filter.mp hq
  have ho : Odd q := hq.eq_two_or_odd'.resolve_left (by omega)
  exact h q (primeSet_mem.mpr ⟨hq,ho,hN,hx.le⟩)

theorem inputs_eq (N : ℕ) :
    L2c07.inputs N = (primeInputs N).filter (fun p => L2c07.hasSurvived N (N-p)) := by
  ext p
  simp only [L2c07.inputs,L2c07.live,L2c07.primeInputs,primeInputs,mem_filter]
  tauto

theorem average_sifted (hev : Even N) (F : ℕ → ℕ → ℝ) :
    L2c07.Ordered.avg N (F N) = sifted primeInputs F N / base N := by
  rw [L2c07.Ordered.avg,ordered_scale,inputs_eq,sum_filter,sifted]
  refine congrArg (· / base N) (sum_congr rfl ?_)
  intro p hp
  have he := survived_iff hev (mem_range.mp (mem_filter.mp hp).1)
  unfold sieveSetIndicator
  by_cases h : L2c07.hasSurvived N (N-p)
  · rw [ite_eq_left h,ite_eq_left (he.mp h),mul_one]
  rw [ite_eq_right h,ite_eq_right (mt he.mpr h),mul_zero]

theorem root_eq (hev : Even N) :
    L2c07.Ordered.root N = sifted primeInputs (fun _ _ => 1) N / base N :=
  average_sifted hev (fun _ _ => 1)

theorem count_eq (hev : Even N) (l : Box) :
    L2c07.Ordered.count N l = sifted primeInputs (L2c07.Ordered.T l) N / base N :=
  average_sifted hev (L2c07.Ordered.T l)

theorem pool_subset (N : ℕ) : BB.Count.pool N ⊆ primeInputs N := by
  intro p hp
  obtain ⟨⟨_,ht⟩,hp,hc⟩ := BB.Count.mem_pool.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hp.coprime_iff_not_dvd.mp hc.symm⟩

theorem sifted_split (N : ℕ) (T : ℕ → ℕ → ℝ) :
    sifted primeInputs T N = sifted BB.Count.pool T N + sifted remainder T N := by
  unfold sifted remainder
  rw [add_comm]
  exact (sum_sdiff (pool_subset N)).symm

theorem sifted_nonneg (hn : 1 < N) (X : ℕ → Finset ℕ) (l : Box) :
    0 ≤ sifted X (L2c07.Ordered.T l) N / base N := by
  refine div_nonneg (sum_nonneg fun p _ => ?_) (base_positive hn).le
  refine mul_nonneg (mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) ?_
  unfold sieveSetIndicator
  split <;> norm_num

private theorem center_nonneg (h : Admissible l) : 0 ≤ center l := by
  apply List.sum_nonneg
  intro t ht
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hl,hu,_⟩ := h.2.2 _ hw
  linarith

private theorem residual_bound (hh : Leaf l g up true)
    (h : ValidR (0.49478 - center l) up →
      Estimate remainder (L2c07.Ordered.T l) 0.00101 (vol l) (0.49478 - center l) up)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      Along up (sifted remainder (L2c07.Ordered.T l) N / base N)
        (changed up (0.00101 * vol l *
          lowFee (0.49478 - center l) suzukiLowerSieveAmplitude
            suzukiProposition118SourceTMinus suzukiProposition118SourceTPlus up) ε) := by
  have hb : 0.49478 - center l ≤ 56/100 := by linarith [center_nonneg hh.adm]
  cases up
  · by_cases hlo : 0.14 ≤ 0.49478 - center l
    · simp only [lowFee,Bool.false_eq_true,ite_false,ite_eq_left hlo]
      exact h ⟨hh.lowPos,hb,fun _ => by linarith⟩ ε he
    filter_upwards [eventually_gt_atTop 1] with N hn _
    simp only [Along,changed,lowFee,Bool.false_eq_true,ite_false,ite_eq_right hlo,mul_zero]
    exact le_trans (by linarith : 0 - ε ≤ 0) (sifted_nonneg hn remainder l)
  exact h ⟨hh.lowPos,hb,by simp⟩ ε he

theorem cell_input (h : Requested) :
    CellInput L2c07.Ordered.count suzukiLowerSieveAmplitude
      suzukiProposition118SourceTMinus suzukiProposition118SourceTPlus := by
  refine ⟨?_,L2c07.Ordered.count_split,?_⟩
  · intro N hN l
    exact L2c07.Ordered.count_nn N (by rw [ordered_scale];exact base_positive hN) l
  intro l g up mix hleaf ε he
  specialize h l g up mix hleaf
  cases mix
  · simp only [Bool.false_eq_true,ite_false] at h
    filter_upwards [h ε he] with N hN hev
    rw [count_eq hev]
    specialize hN hev
    rw [one_mul,mul_comm (vol l)] at hN
    exact hN
  simp only [ite_true] at h
  have hε : 0 < ε/2 := by linarith
  filter_upwards [h.1 _ hε,residual_bound hleaf h.2 hε] with N h₁ h₂ hev
  rw [count_eq hev,sifted_split,add_div]
  have he' := along_add (h₁ hev) (h₂ hev)
  convert he' using 1
  cases up <;> simp only [localFee,feeR,changed,Bool.false_eq_true,ite_true,ite_false] <;> ring

end L2cAlt
end
end
