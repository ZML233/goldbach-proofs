import Conjectures.Erdos.P114.M2793
import Conjectures.Erdos.P114.M2796
section
noncomputable section
open Polynomial MeasureTheory Set Finset
open scoped ENNReal
namespace EHP
def pairedSectorCount (p : ℂ[X]) (m : ℕ) (t h : ℝ) : ℝ≥0∞ :=
  ∑ k ∈ range m, (missingSlicePair p (t+(k:ℝ)*(Real.pi/m)) h +
    missingSlicePair p (t+(k:ℝ)*(Real.pi/m)) (-h))
private theorem integral_ge_grid_sum (F : ℝ → ℝ≥0∞) (step : ℝ) (hs : 0 ≤ step)
    (N : ℕ) (a : ℕ → ℝ) (ha : ∀ i < N, 0 ≤ a i)
    (bound : ∀ i < N, ∀ x ∈ Ioo ((i:ℝ)*step) (((i+1:ℕ):ℝ)*step),
      ENNReal.ofReal (a i) ≤ F x) :
    ENNReal.ofReal (step * ∑ i ∈ range N, a i) ≤
      ∫⁻ x in Icc (0:ℝ) ((N:ℝ)*step), F x := by
  rw [lintegral_Icc_integer_multiple F step hs N, mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg hs (ha i (mem_range.mp hi)))]
  apply sum_le_sum
  intro i hi
  calc
    ENNReal.ofReal (step * a i) =
        ∫⁻ x in Ioo (0:ℝ) step, ENNReal.ofReal (a i) := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul hs, mul_comm]
    _ ≤ ∫⁻ x in Ioo (0:ℝ) step, F (x+(i:ℝ)*step) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro x hx
      apply bound i (mem_range.mp hi)
      simp only [Set.mem_Ioo, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hx ⊢
      exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    _ = _ := by rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
theorem lineDeficit_ge_sector_grid (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (m : ℕ) (hm : 0 < m)
    (N H : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cover : (N:ℝ)*a = Real.pi/m) (counts : ℕ → ℕ → ℕ)
    (cell : ∀ i < N, ∀ j < H,
      ∀ t ∈ Ioo ((i:ℝ)*a) (((i+1:ℕ):ℝ)*a),
      ∀ h ∈ Ioo ((j:ℝ)*b) (((j+1:ℕ):ℝ)*b),
        (counts i j : ℝ≥0∞) ≤ pairedSectorCount p m t h) :
    a * ∑ i ∈ range N, (b * ∑ j ∈ range H, (counts i j : ℝ)) ≤ lineDeficit p := by
  let W (t : ℝ) := ∫⁻ h in Ioi (0:ℝ), pairedSectorCount p m t h
  have height (i : ℕ) (hi : i < N) (t : ℝ)
      (ht : t ∈ Ioo ((i:ℝ)*a) (((i+1:ℕ):ℝ)*a)) :
      ENNReal.ofReal (b * ∑ j ∈ range H, (counts i j : ℝ)) ≤ W t := by
    have sub := integral_ge_grid_sum (pairedSectorCount p m t) b hb H
      (fun j => (counts i j : ℝ)) (fun _ _ => Nat.cast_nonneg _) (by
        intro j hj h hh
        simpa only [ENNReal.ofReal_natCast] using cell i hi j hj t ht h hh)
    apply sub.trans
    unfold W
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact lintegral_mono_set Ioc_subset_Ioi_self
  have angular := integral_ge_grid_sum W a ha N _ (fun i _ =>
    mul_nonneg hb (sum_nonneg (fun j _ => Nat.cast_nonneg (counts i j)))) height
  rw [cover] at angular
  have total := lineDeficit_ge_paired_sector p hp hn hc m hm (pairedSectorCount p m)
    (fun _ _ _ _ => le_rfl)
  exact (ENNReal.ofReal_le_ofReal_iff (lineDeficit_nonneg p hp (by omega))).mp
    (angular.trans total)
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set
open scoped ENNReal
namespace EHP
structure HeightPairCertificate (p : ℂ[X]) (θ h : ℝ) (both one : Bool) : Prop where
  two : both = true → missingSlicePair p θ h = 1 ∧ missingSlicePair p θ (-h) = 1
  someSign : one = true → missingSlicePair p θ h = 1 ∨ missingSlicePair p θ (-h) = 1
theorem HeightPairCertificate.combine {p : ℂ[X]} {θ h : ℝ} {b₁ o₁ b₂ o₂ : Bool}
    (c₁ : HeightPairCertificate p θ h b₁ o₁) (c₂ : HeightPairCertificate p θ h b₂ o₂) :
    HeightPairCertificate p θ h (b₁ || b₂) (o₁ || o₂) := by
  constructor
  · intro he
    exact (Bool.or_eq_true_iff.mp he).elim c₁.two c₂.two
  · intro he
    exact (Bool.or_eq_true_iff.mp he).elim c₁.someSign c₂.someSign
theorem HeightPairCertificate.count_le {p : ℂ[X]} {θ h : ℝ} {b o : Bool}
    (c : HeightPairCertificate p θ h b o) :
    ((b.toNat + o.toNat : ℕ) : ℝ≥0∞) ≤ missingSlicePair p θ h + missingSlicePair p θ (-h) := by
  cases b <;> cases o
  · simp
  · rcases c.someSign rfl with h₁ | h₂
    · simp [h₁]
    · simp [h₂]
  · obtain ⟨h₁,h₂⟩ := c.two rfl
    norm_num [h₁,h₂]
  · obtain ⟨h₁,h₂⟩ := c.two rfl
    norm_num [h₁,h₂]
theorem heightPairCertificate_of_hasse {p : ℂ[X]} {d : ℕ} (hd : d+2 ≤ p.natDegree)
    (θ h : ℝ) (b o : Bool)
    (two : b = true → ∀ t ∈ ({h,-h} : Set ℝ),
      ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) t).Splits)
    (one : o = true → ∃ t ∈ ({h,-h} : Set ℝ),
      ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) t).Splits) :
    HeightPairCertificate p θ h b o := by
  have hit (t : ℝ) (ht : ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) t).Splits) :=
    missingSlicePair_of_nonsplit p θ t ⟨d,hd,ht⟩
  constructor
  · intro yes
    exact ⟨hit _ (two yes _ (by simp)), hit _ (two yes _ (by simp))⟩
  · intro yes
    obtain ⟨t,ht,hbad⟩ := one yes
    rcases Set.mem_insert_iff.mp ht with e | e
    · exact Or.inl (e ▸ hit t hbad)
    · exact Or.inr ((Set.mem_singleton_iff.mp e) ▸ hit t hbad)
theorem paired_quadratic_bounds (e y r w E Y l u v V anchor : ℝ)
    (hE : E ≤ e) (hY : 0 ≤ Y) (hy : Y ≤ |y|)
    (hl : 0 ≤ l) (hr : l ≤ |r|) (hu : |r| ≤ u)
    (hv : 0 ≤ v) (hw : v ≤ |w|) (hV : |w| ≤ V) :
    E + min ((2*Y^2*anchor-V)*l) ((2*Y^2*anchor-V)*u) - (Y*anchor)^2 ≤
        e + (r*y)^2 - |r*w| ∧
    E + (l*Y)^2 + l*v ≤ e + (r*y)^2 + |r*w| := by
  have hy₂ : (|r| * Y)^2 ≤ (r*y)^2 := by
    rw [←sq_abs (r*y),abs_mul]
    gcongr
  have hl₂ : (l*Y)^2 ≤ (r*y)^2 := by
    refine le_trans ?_ hy₂
    gcongr
  have hmin : min ((2*Y^2*anchor-V)*l) ((2*Y^2*anchor-V)*u) ≤
      (2*Y^2*anchor-V) * |r| := by
    by_cases hc : 0 ≤ 2*Y^2*anchor-V
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left hr hc)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left hu (le_of_not_ge hc))
  have upper : |r*w| ≤ |r| * V := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hV (abs_nonneg _)
  have lower : l*v ≤ |r*w| := by rw [abs_mul]; exact mul_le_mul hr hw hv (abs_nonneg _)
  constructor
  · nlinarith only [hE,hmin,hy₂,upper,sq_nonneg (Y*(|r| - anchor))]
  · linarith only [hE,hl₂,lower]
theorem heightPairCertificate_of_cubic {p : ℂ[X]} (hp : p.Monic) (hn : 3 ≤ p.natDegree)
    (hc : IsCentered p) (θ h e w y r : ℝ) (b o : Bool)
    (plus : cubicLineTest p 1 θ h = e + (r*y)^2 + r*w)
    (minus : cubicLineTest p 1 θ (-h) = e + (r*y)^2 - r*w)
    (both : b = true → 0 < e + (r*y)^2 - |r*w|)
    (one : o = true → 0 < e + (r*y)^2 + |r*w|) :
    HeightPairCertificate p θ h b o := by
  have hit := missingSlicePair_of_cubicLineTest p hp hn hc θ
  constructor
  · intro yes
    constructor
    · apply hit
      rw [plus]
      linarith only [both yes,neg_abs_le (r*w)]
    · apply hit
      rw [minus]
      linarith only [both yes,le_abs_self (r*w)]
  · intro yes
    rcases le_total 0 (r*w) with hw | hw
    · left
      apply hit
      rw [plus]
      simpa only [abs_of_nonneg hw] using one yes
    · right
      apply hit
      rw [minus]
      simpa only [abs_of_nonpos hw,sub_eq_add_neg] using one yes
end EHP
end
end
