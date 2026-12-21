import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Columns
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
namespace L4Edge
open Finset
open scoped Classical

structure Cancellation (H z U : ℕ) (ψ : ℕ → ℂ) : Prop where
  mult : ∀ x y, ψ (x*y) = ψ x * ψ y
  unit : ∀ x, ‖ψ x‖ ≤ 1
  interval : ∀ u v : ℕ, z < u → u ≤ v → v ≤ H →
    ∀ g : ℕ → ℝ, Antitone g → (∀ r, 0 ≤ g r ∧ g r ≤ 2) →
    ‖∑ p ∈ (Icc u v).filter Nat.Prime, ((g p - 1 : ℝ):ℂ) * ψ p‖ ≤
      (v:ℝ)/(4*Real.log H^(U+1))

variable {H N D U n d z : ℕ} {a : Ar} {ψ : ℕ → ℂ} {m : ℝ}

theorem column_bound (hlog : 1 ≤ Real.log H)
    (ha : Regular a) (hc : ∀ n : ℕ, a n ≠ 0 → Clean z n ∧ n ≤ 2*D)
    (hψ : Cancellation H z U ψ) (hd : 0 < d) :
    ‖∑ p ∈ column H d a, (a (p*d):ℂ)*ψ (p*d)‖ ≤
      (D:ℝ) / (2*Real.log H^(U+1)) * (d:ℝ)⁻¹ := by
  have hl := zero_lt_one.trans_le hlog
  by_cases he : (column H d a).Nonempty
  · let u := (column H d a).min' he
    let v := (column H d a).max' he
    have hu : u ∈ column H d a := min'_mem _ _
    have hv : v ∈ column H d a := max'_mem _ _
    obtain ⟨_,hu₁,hu₂⟩ := mem_filter.mp hu
    obtain ⟨hv₀,_,hv₂⟩ := mem_filter.mp hv
    have hz := (hc _ hu₂).1 u (hu₁.1.mem_primeFactors (dvd_mul_right _ _)
      (Nat.mul_pos hu₁.1.pos hd).ne')
    obtain ⟨c,g,hc',hg,hg',hg''⟩ := column_interval hd ha he ψ hψ.mult
    rw [hg'',norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hu' := (mul_le_of_le_one_right (abs_nonneg c) (hψ.unit d)).trans hc'
    refine (mul_le_of_le_one_left (norm_nonneg _) hu').trans
      ((hψ.interval u v hz (min'_le _ _ hv) (mem_Icc.mp hv₀).2 g hg hg').trans ?_)
    have ht : (v:ℝ)*d ≤ 2*D := by exact_mod_cast (hc _ hv₂).2
    rw [show (D:ℝ)/(2*Real.log H^(U+1)) * (d:ℝ)⁻¹ =
        (2*D:ℝ)/d/(4*Real.log H^(U+1)) by ring]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < (d:ℝ))).mpr ht)
      (by positivity)
  rw [not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero]
  positivity

theorem column_total (hlog : 1 ≤ Real.log H) (hsize : 2*D ≤ H)
    (ha : Regular a) (hc : ∀ n : ℕ, a n ≠ 0 → 1 < n ∧ Clean z n ∧ n ≤ 2*D)
    (hψ : Cancellation H z U ψ) :
    ‖∑ n ∈ (Icc 1 H).filter (fun n => a n ≠ 0), (a n:ℂ)*ψ n‖ ≤
      (D:ℝ)/Real.log H^U := by
  have hl := zero_lt_one.trans_le hlog
  have hs : ∀ n, a n ≠ 0 → 1 < n ∧ n ≤ H :=
    fun n hn => ⟨(hc n hn).1,(hc n hn).2.2.trans hsize⟩
  rw [column_sum hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun d hd => column_bound hlog ha (fun _ hw => (hc _ hw).2) hψ (mem_Icc.mp hd).1)).trans ?_)
  have ht := harmonic_le_one_add_log H
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ht
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (ht.trans
    (show 1 + Real.log H ≤ 2*Real.log H by linarith)) (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp

theorem moment (hlog : 1 ≤ Real.log H) (hsize : 2*D ≤ H)
    (ha : Regular a) (hc : ∀ n : ℕ, a n ≠ 0 → 1 < n ∧ Clean z n ∧ n ≤ 2*D)
    (hψ : Cancellation H z U ψ) (x y : ℕ) :
    ‖∑ n ∈ Ioc x y, (a n:ℂ)*ψ n‖ ≤ (D:ℝ)/Real.log H^U := by
  let T (n : ℕ) := n ∈ Ioc x y
  have hT : Segment T := by
    intro p q r hp hr h₁ h₂
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp h₁).1.trans_le hp,hr.trans (mem_Ioc.mp h₂).2⟩
  let b := clip a T
  have hb : ∀ n, b n ≠ 0 → 1 < n ∧ Clean z n ∧ n ≤ 2*D :=
    fun n hn => hc n (clip_active hn).2
  have he : ∑ n ∈ (Icc 1 H).filter (fun n => b n ≠ 0), (b n:ℂ)*ψ n =
      ∑ n ∈ Ioc x y, (a n:ℂ)*ψ n := by
    calc
      _ = ∑ n ∈ (Icc 1 H).filter (fun n => b n ≠ 0), (a n:ℂ)*ψ n := by
        apply sum_congr rfl
        intro n hn
        rw [show b n = a n by rw [show b = clip a T by rfl,clip_eq,
          ite_eq_left (clip_active (mem_filter.mp hn).2).1]]
      _ = _ := by
        apply sum_subset (fun _ hn => (clip_active (mem_filter.mp hn).2).1)
        intro n hn ht
        have hz : a n = 0 := by
          by_contra hv
          exact ht (mem_filter.mpr ⟨mem_Icc.mpr ⟨(hc _ hv).1.le,(hc _ hv).2.2.trans hsize⟩,
            by show clip a T n ≠ 0;rw [clip_eq,ite_eq_left (show T n from hn)];exact hv⟩)
        simp [hz]
  rw [← he]
  exact column_total hlog hsize (ha.clip hT) hb hψ

theorem Row.short (h : Row N m z a) (T : ℕ → Prop) (ht : Segment T)
    (hsize : ∀ n : ℕ, T n → expo N n ≤ 0.55) :
    Regular (clip a T) := by
  have he : clip a T = clip (clip a (fun n => expo N n ≤ 0.55)) T := by
    ext n
    rw [clip_eq,clip_eq,clip_eq]
    by_cases hn : T n
    · simp [hn,hsize n hn]
    simp [hn]
  rw [he]
  exact h.smooth.clip ht

end L4Edge
end
