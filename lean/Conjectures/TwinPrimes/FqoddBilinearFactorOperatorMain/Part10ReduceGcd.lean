import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part09Twist
-- SPDX-License-Identifier: Apache-2.0

-- ReduceGcd
namespace ShiftFactor
open Polynomial ExtractAux UniqueFactorizationMonoid
open Finset hiding normalize_gcd
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {D G W F : K[X]} {j l : ℕ}

lemma monic_reduce (hG : G.Monic) (hD : D.Monic) :
    ∃ g H E : K[X], g.Monic ∧ H.Monic ∧ E.Monic ∧ G = g*H ∧ D = g*E ∧ IsCoprime H E := by
  let g := GCDMonoid.gcd G D
  have hne : g ≠ 0 := gcd_ne_zero_of_right hD.ne_zero
  have hm : g.Monic := by simpa only [g,normalize_gcd] using monic_normalize hne
  have hp : g*(G/g) = G := EuclideanDomain.mul_div_cancel' hne (gcd_dvd_left G D)
  have hq : g*(D/g) = D := EuclideanDomain.mul_div_cancel' hne (gcd_dvd_right G D)
  exact ⟨g,G/g,D/g,hm,hm.of_mul_monic_left (hp.symm ▸ hG),
    hm.of_mul_monic_left (hq.symm ▸ hD),hp.symm,hq.symm,isCoprime_div_gcd_div_gcd hD.ne_zero⟩

def kept (lam : Bool) (W F : K[X]) : ℂ :=
  if IsCoprime F W then (value lam F : ℂ) else 0

lemma kept_mul {g : K[X]} (hg : g.Monic) (hf : F.Monic) (lam : Bool) :
    (value lam (g*F) : ℂ) = (value lam g:ℂ) * kept lam (if lam then 1 else g) F := by
  cases lam
  · simp only [kept,Bool.false_eq_true,ite_false]
    split
    · rename_i hc
      rw [value_mul hg.ne_zero hf.ne_zero hc.symm,Complex.ofReal_mul]
    rename_i hc
    have hn : ¬Squarefree (g*F) := fun hs => hc (squarefree_mul_iff.mp hs).1.isCoprime.symm
    simp [value,hn]
  simp [kept,isCoprime_one_right,value,normalizedFactors_mul hg.ne_zero hf.ne_zero,pow_add]

variable [Fintype K]

omit [Fintype K] in
lemma kept_twist (χ : Char D l) (lam : Bool) (W F : K[X]) :
    kept lam W F * ray χ F = twist χ W lam F := by
  unfold kept twist restricted
  split <;> simp

lemma class_mul {g : K[X]} (hg : g.Monic) (hd : g.natDegree ≤ j) :
    classSet (g*D) (g*G) j l = (classSet D G (j-g.natDegree) l).image (g*·) := by
  ext f
  simp only [classSet,mem_filter,mem_image]
  constructor
  · rintro ⟨hf,he⟩
    have hdv : g ∣ f := (dvd_sub_left (dvd_mul_right g G)).mp
      ((dvd_mul_right g D).trans he.1)
    have h : f ∈ (monics K j).filter (g ∣ ·) := mem_filter.mpr ⟨hf,hdv⟩
    rw [monic_mul_filter hg hd] at h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact ⟨y,⟨hy,(Agree.mul hg.ne_zero).mp he⟩,rfl⟩
  rintro ⟨y,⟨hy,he⟩,rfl⟩
  exact ⟨mon_product (mem_monics.mpr ⟨hg,rfl⟩) hy (Nat.add_sub_of_le hd),
    (Agree.mul hg.ne_zero).mpr he⟩

end
end ShiftFactor

-- Progression
namespace ShiftFactor
open Finset Polynomial ExtractAux Filter
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {D G W E H g : K[X]} {n j l : ℕ}

def charBudget (K : Type) [Fintype K] (n : ℕ) (T : ℝ) :=
  (n+1:ℝ)*((1+(Fintype.card K:ℝ))*T^n * (Real.sqrt (Fintype.card K)*T^2)^n)

lemma class_unwind (hg : g.Monic) (hd : g.natDegree ≤ n) (lam : Bool) :
    (∑ F ∈ classSet (g*E) (g*H) n l, (value lam F:ℂ)) =
      (value lam g:ℂ)*∑ F ∈ classSet E H (n-g.natDegree) l,
        kept lam (if lam then 1 else g) F := by
  rw [class_mul hg hd,sum_image (mul_right_injective₀ hg.ne_zero).injOn,mul_sum]
  exact sum_congr rfl fun F hf => kept_mul hg (mem_monics.mp (mem_filter.mp hf).1).1 lam

theorem progression (K : Type) [Field K] [Fintype K] [DecidableEq K] {T : ℝ} (ht : 1 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ (D G : K[X]) (l : ℕ) (lam : Bool),
      D.Monic → G ∈ monics K n → D.natDegree+l ≤ 3*n →
      ‖∑ F ∈ classSet D G n l, (value lam F:ℂ)‖ ≤ charBudget K n T := by
  filter_upwards [sign_bound K (C:=3) (by norm_num) ht] with n hn D G l lam hd hf hc
  obtain ⟨hm,hj⟩ := mem_monics.mp hf
  obtain ⟨g,H,E,hg,hh,he,rfl,rfl,hco⟩ := monic_reduce hm hd
  rw [natDegree_mul hg.ne_zero hh.ne_zero] at hj
  rw [natDegree_mul hg.ne_zero he.ne_zero] at hc
  rw [class_unwind hg (by omega),norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (value_le lam g)).trans ?_
  refine class_bound he (mem_monics.mpr ⟨hh,by omega⟩) hco ?_
  intro χ
  let W : K[X] := if lam then 1 else g
  have hw : W ≠ 0 := by unfold W; split; exact one_ne_zero; exact hg.ne_zero
  have hw' : W.natDegree ≤ g.natDegree := by unfold W; split <;> simp
  have hu := hn E W l χ lam he hw (by exact_mod_cast (show E.natDegree+W.natDegree+l ≤ 3*n by omega))
    (n-g.natDegree)
  simp_rw [kept_twist]
  refine hu.trans (mul_le_mul (by gcongr; exact Nat.sub_le ..) ?_ (by positivity) (by positivity))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (one_le_mul_of_one_le_of_one_le (rad_le K) (one_le_pow₀ ht.le)) (Nat.sub_le ..)) (by positivity)

end
end ShiftFactor
