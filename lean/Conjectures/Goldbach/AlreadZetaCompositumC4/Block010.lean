import Conjectures.Goldbach.AlreadZetaCompositumC4.Block009
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block007
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block008
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block001
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

section FileTriangleTickets
/-!
# 把单标签试验中的两个对数和恢复成有理数的整数次幂

左侧按有理素数、幂次和 Frobenius 标签列项。右侧按区间列项。
完全保留重叠长、分母和各素数上方的分摊。网格的步长暂不限制。
-/

noncomputable section
namespace Goldbach.Triangle.Phase.Tickets
open NumberField ArtinLSeries IsDedekindDomain Goldbach.Quotient.Window
open ArtinLSeries.GalIsDedekindDomainTheory
open Goldbach.Triangle.Products Goldbach.Triangle.Phase.Contact
open scoped Classical

variable {G : Type} [Group G]
variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]

def dyad (n : ℕ) (k : ℕ → ℕ) (b : ℕ) : ℚ := (k b : ℚ) / 2^n

def factor (b : ℕ) : ℚ := 2^(b/2+1)

def sectionMass (m n : ℕ) (k : ℕ → ℕ) : ℚ :=
  ∑ b ∈ Finset.range m, factor b * (dyad n k b - ((2:ℚ)^(b+1))⁻¹)

def multiplier (n : ℕ) (k : ℕ → ℕ) (b : ℕ) : ℚ := 2^(b+1) * dyad n k b

def fee (N m n : ℕ) (k : ℕ → ℕ) (b : ℕ) : ℚ :=
  factor b * sectionMass m n k / (N:ℚ)

def commonLength (n : ℕ) (k : ℕ → ℕ) (q : ℚ) (d b : ℕ) : ℚ :=
  max (min (dyad n k b) (dyad n k d / q) -
    max ((2:ℚ)^(b+1))⁻¹ (((2:ℚ)^(d+1))⁻¹ / q)) 0

def pairing (m n : ℕ) (t : ℕ → G) (k : ℕ → ℕ) (g : G) (q : ℚ) : ℚ :=
  ∑ d ∈ Finset.range m, ∑ b ∈ Finset.range m,
    if g * t d = t b then factor d * factor b * commonLength n k q d b else 0

def portion (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (g : Gal(F/ℚ)) (p : ℕ) : ℚ :=
  if p.Prime ∧ ¬ (p : ℤ) ∣ discr F then
    (Nat.card {Q : Ideal (𝓞 F) // Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) ∧
      IsArithFrobAt ℤ g Q} : ℚ) /
      Nat.card {Q : Ideal (𝓞 F) // Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)}
  else 0

def base (i : Sample F) : ℚ := i.1.1

def bill (m n : ℕ) (t : ℕ → Gal(F/ℚ)) (k : ℕ → ℕ) (i : Sample F) : ℚ :=
  portion F i.2 i.1.1 * pairing m n t k (rotate i) (base i ^ i.1.2)

def Account (K m n L : ℕ) (t : ℕ → Gal(F/ℚ)) (k : ℕ → ℕ) : Prop :=
  Compare (samples F K m) (Finset.range m) base (bill m n t k)
    (multiplier n k) (fee (Fintype.card Gal(F/ℚ)) m n k) L m

theorem cast_dyad (n : ℕ) (k : ℕ → ℕ) (b : ℕ) :
    (dyad n k b : ℝ) = grid n k b := by
  simp only [dyad,grid,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]

theorem cast_factor (b : ℕ) : (factor b : ℝ) = height b := by
  simp only [factor,height,Rat.cast_pow,Rat.cast_ofNat]

theorem cast_mass (m n : ℕ) (k : ℕ → ℕ) :
    (sectionMass m n k : ℝ) = zMass1 m (grid n k) := by
  simp only [sectionMass,zMass1,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,Rat.cast_inv,
    Rat.cast_pow,Rat.cast_ofNat,cast_dyad,cast_factor]

theorem cast_portion (g : Gal(F/ℚ)) (p : ℕ) :
    (portion F g p : ℝ) = primeShare F g p := by
  unfold portion primeShare
  split <;> simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_zero]

theorem cast_pairing (m n : ℕ) (t : ℕ → G) (k : ℕ → ℕ) (g : G)
    {q : ℚ} {v : ℝ} (hq : (q:ℝ) = Real.exp v) :
    (pairing m n t k g q : ℝ) = zValue m t (grid n k) g v := by
  simp only [pairing,zValue,Rat.cast_sum]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
  split
  · simp only [commonLength,zOverlap,Rat.cast_mul,Rat.cast_max,Rat.cast_min,Rat.cast_sub,
      Rat.cast_div,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_zero,cast_dyad,cast_factor,hq]
  · exact Rat.cast_zero

theorem exp_power (i : Sample F) (hp : i.1.1.Prime) :
    ((base i ^ i.1.2 : ℚ) : ℝ) = Real.exp (lag i) := by
  have h : (0:ℝ) < i.1.1 := Nat.cast_pos.mpr hp.pos
  rw [base,Rat.cast_pow,Rat.cast_natCast,lag,distance,Real.exp_nat_mul,Real.exp_log h]

theorem weighted_price (K m n : ℕ) (t : ℕ → Gal(F/ℚ)) (k : ℕ → ℕ) :
    weighted (samples F K m) base (bill m n t k) =
      ∑ i ∈ samples F K m, price i * zValue m t (grid n k) (rotate i) (lag i) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hp := (mem_powers.mp (Finset.mem_product.mp hi).1).1
  rw [bill,Rat.cast_mul,cast_pairing _ _ _ _ _ (exp_power i hp),cast_portion,price,
    base,Rat.cast_natCast]
  ring

theorem weighted_mass (N m n : ℕ) (k : ℕ → ℕ) :
    weighted (Finset.range m) (multiplier n k) (fee N m n k) =
      zMass0 m (grid n k) * zMass1 m (grid n k) / (N:ℝ) := by
  rw [weighted,zMass0,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [multiplier,fee,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_natCast,cast_factor,cast_mass,cast_dyad]
  ring

theorem account_iff {K m n L : ℕ} {k : ℕ → ℕ} (t : ℕ → Gal(F/ℚ))
    (hk : Mesh m n k) :
    Account K m n L t k ↔
      zObjective (samples F K m) price lag rotate m t (grid n k) ≤ (L:ℝ)*Real.log 2*m := by
  have hp : ∀ i ∈ samples F K m, 0 < base i := by
    intro i hi
    exact Nat.cast_pos.mpr (mem_powers.mp (Finset.mem_product.mp hi).1).1.pos
  have hr : ∀ b ∈ Finset.range m, 0 < multiplier n k b := by
    intro b hb
    have h : 0 < k b :=
      (pow_pos (by decide : (0:ℕ) < 2) _).trans_le (hk _ (Finset.mem_range.mp hb)).1
    unfold multiplier dyad
    positivity
  rw [Account,compare_iff hp hr,weighted_price,weighted_mass,zObjective]

end Goldbach.Triangle.Phase.Tickets
end
end FileTriangleTickets

section FileTriangleFinish
/-!
# 固定块数后的纯有理数测试

素数与幂次、每格标签和每格端点全部有显式有限范围。常数仍须
对所有块数统一。这里不给出该算术估计，只证明其与标量上界等价。
-/

noncomputable section
namespace Goldbach.Triangle.Phase.Tickets
open NumberField Goldbach.Quotient.Window Goldbach.Quotient
open Goldbach.Compositum.Continuation
open Goldbach.Triangle.Products Goldbach.Triangle.Phase.Contact
open ArtinLSeries.GalIsDedekindDomainTheory.InfinitePlaceIsDedekindDomainTheory
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {m K L : ℕ}
variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]

def table (K m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2^m+1)) ×ˢ Finset.range (m+1)).filter fun q =>
    q.1.Prime ∧ K < q.1 ∧ 1 ≤ q.2 ∧ q.1^q.2 ≤ 2^m

theorem exact_lag {q : ℕ × ℕ} (hq : q.1.Prime) (m : ℕ) :
    distance q ≤ spanEnd m ↔ q.1^q.2 ≤ 2^m := by
  have h : 0 < (q.1:ℝ) := Nat.cast_pos.mpr hq.pos
  rw [distance,spanEnd,← Real.log_pow,← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity)]
  norm_cast

theorem table_eq (K m : ℕ) : table K m = powers K (spanEnd m) := by
  ext q
  rw [table,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range,mem_powers]
  constructor
  · rintro ⟨_,hp,hK,hj,ht⟩
    exact ⟨hp,hK,hj,(exact_lag hp m).mpr ht⟩
  · rintro ⟨hp,hK,hj,ht⟩
    have h := (exact_lag hp m).mp ht
    have hpj : q.1 ≤ q.1^q.2 := by
      simpa only [pow_one] using (Nat.pow_le_pow_iff_right hp.one_lt).mpr hj
    have hjm := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp
      ((Nat.pow_le_pow_left hp.two_le q.2).trans h)
    exact ⟨⟨Nat.lt_succ_of_le (hpj.trans h),Nat.lt_succ_of_le hjm⟩,hp,hK,hj,h⟩

def tag (a : Fin m → G) (b : ℕ) : G := if h : b < m then a ⟨b,h⟩ else 1

abbrev Digits (m : ℕ) := Fin m → Fin (2^(4*m)+1)

def point (a : Digits m) (b : ℕ) : ℕ :=
  if h : b < m then (a ⟨b,h⟩).val else 0

def FiniteBound (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (K m L : ℕ) : Prop :=
  ∀ (a : Fin m → Gal(F/ℚ)) (d : Digits m), Mesh m (4*m) (point d) →
    Compare (table K m ×ˢ (Finset.univ : Finset (Gal(F/ℚ)))) (Finset.range m)
      base (bill m (4*m) (tag a) (point d)) (multiplier (4*m) (point d))
      (fee (Fintype.card Gal(F/ℚ)) m (4*m) (point d)) L m

theorem objective_prefix {ι : Type} (s : Finset ι) (w x : ι → ℝ) (σ : ι → G)
    {t t' : ℕ → G} {z z' : ℕ → ℝ}
    (ht : ∀ b < m, t b = t' b) (hz : ∀ b < m, z b = z' b) :
    zObjective s w x σ m t z = zObjective s w x σ m t' z' := by
  have he (g : G) (v : ℝ) : zValue m t z g v = zValue m t' z' g v := by
    unfold zValue
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun b hb => ?_
    have hd' := Finset.mem_range.mp hd
    have hb' := Finset.mem_range.mp hb
    rw [ht _ hd',ht _ hb',zOverlap,zOverlap,hz _ hb',hz _ hd']
  have h0 : zMass0 m z = zMass0 m z' := by
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hz b (Finset.mem_range.mp hb)]
  have h1 : zMass1 m z = zMass1 m z' := by
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hz b (Finset.mem_range.mp hb)]
  simp only [zObjective,he,h0,h1]

theorem finite_iff :
    FiniteBound F K m L ↔
      OneGrid (samples F K m) price lag rotate m ((L:ℝ) * Real.log 2) := by
  unfold FiniteBound
  rw [table_eq]
  constructor
  · intro h t k hk
    let a (i : Fin m) := t i.val
    have cap (i : Fin m) : k i.val ≤ 2^(4*m) :=
      (hk i.val i.isLt).2.trans
        ((Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mpr (Nat.sub_le _ _))
    let d : Digits m := fun i => ⟨k i.val,Nat.lt_succ_of_le (cap i)⟩
    have ht (b : ℕ) (hb : b < m) : t b = tag a b := by simp [tag,hb,a]
    have he (b : ℕ) (hb : b < m) : k b = point d b := by simp [point,hb,d]
    have hd : Mesh m (4*m) (point d) := by
      intro b hb
      rw [← he _ hb]
      exact hk b hb
    have hz (b : ℕ) (hb : b < m) : grid (4*m) k b = grid (4*m) (point d) b := by
      rw [grid,grid,he _ hb]
    rw [objective_prefix _ _ _ _ ht hz]
    exact (account_iff (K := K) (L := L) (tag a) hd).mp (h a d hd)
  · intro h a d hd
    exact (account_iff (K := K) (L := L) (tag a) hd).mpr (h _ _ hd)

def Uniform : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [IsTotallyComplex F],
    ∃ K L : ℕ, threshold F ≤ K ∧ ∀ m : ℕ, 1 ≤ m → FiniteBound F K m L

theorem uniform_iff : Uniform ↔ ScalarUpper := by
  constructor
  · intro h E _ _ _ _
    obtain ⟨K,L,hK,hL⟩ := h E
    refine ⟨K,(L:ℝ)*Real.log 2+2,hK,add_nonneg
      (mul_nonneg (Nat.cast_nonneg L) log_two_pos.le) (by norm_num),?_⟩
    intro m hm
    exact simple_bound_iff.mpr (of_one_grid (fun _ hi => (sample_data hi).1)
      (finite_iff.mp (hL m hm)))
  · intro h E _ _ _ _
    obtain ⟨K,C,hK,_,hC⟩ := h E
    obtain ⟨L,hL⟩ := exists_nat_gt (C / Real.log 2)
    refine ⟨K,L,hK,fun m hm => finite_iff.mpr ?_⟩
    have hgrid : GridBound (samples E K m) price lag rotate m C :=
      simple_grid_iff.mp (hC m hm)
    intro t k hk
    exact (hgrid (4*m) (by omega) t k hk).trans
      (mul_le_mul_of_nonneg_right ((div_lt_iff₀ log_two_pos).mp hL).le (Nat.cast_nonneg m))

theorem joint (supply : Supply) (h : Uniform) :
    continuationStatement ∧ compositumStatement ∧
      ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        EntireDivides (dedekindZeta k) (dedekindZeta K) :=
  joint_of_upper supply (uniform_iff.mp h)

end Goldbach.Triangle.Phase.Tickets
end
end FileTriangleFinish

section FileZeroThetaDecay
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 正半轴上的连续性和指数衰减

一致高斯界允许先去掉原点，再逐项积分，并验证弱函数方程的两侧衰减。

移植自 Alpöge、匿名合作者与 Claude 的 project-zeros，按声明依赖提取。
题源、原符号和行号见 zeros/complete_map.tsv，署名与许可见 zeros/NOTICE、zeros/LICENSE。
-/

/- P.M23078 · 9 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma aux4651_cexpEqExp_18 (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (Y : InfinitePlace K → ℝ) :
    ‖thetaTerm A a Y‖ = (∏ v ∈ A, v.1 a) *
      Real.exp (-(Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * Y v * v a ^ 2)) := by
  rw [thetaTerm, norm_mul, norm_prod, Complex.norm_exp]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Complex.norm_real, norm_embedding_of_isReal]

/-- 增大各坐标尺度只会减小高斯项的模。 -/
theorem thetaTerm_antitone (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (Y Y' : InfinitePlace K → ℝ) (hY : ∀ v, Y v ≤ Y' v) :
    ‖thetaTerm A a Y'‖ ≤ ‖thetaTerm A a Y‖ := by
  rw [aux4651_cexpEqExp_18, aux4651_cexpEqExp_18]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun v _ ↦ ?_) Real.pi_pos.le))) (Finset.prod_nonneg fun v _ ↦ by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hY v) (Nat.cast_nonneg _))
    (sq_nonneg _)

open scoped Classical in
private lemma aux4653_cexpLeMixedEmbedding (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (Y : InfinitePlace K → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hY : ∀ v, δ ≤ Y v) :
    ‖thetaTerm A a Y‖ ≤ ‖mixedEmbedding K a‖ ^ A.card *
      Real.exp (-(Real.pi * δ * ‖mixedEmbedding K a‖ ^ 2)) := by
  classical
  have hle : ∀ w : InfinitePlace K, w a ≤ ‖mixedEmbedding K a‖ := fun w ↦ by
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    exact (mixedEmbedding.normAtPlace_apply w a).symm.le.trans
      (Finset.le_sup' (fun w ↦ mixedEmbedding.normAtPlace w (mixedEmbedding K a))
        (Finset.mem_univ w))
  obtain ⟨w₀, -, hw₀⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    (H := Finset.univ_nonempty) (fun w ↦ mixedEmbedding.normAtPlace w (mixedEmbedding K a))
  have hn : ‖mixedEmbedding K a‖ = w₀ a := by
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace, hw₀, mixedEmbedding.normAtPlace_apply]
  rw [aux4651_cexpEqExp_18]
  have auxStep1 : ∏ v ∈ A, v.1 a ≤ ‖mixedEmbedding K a‖ ^ A.card := by
    calc ∏ v ∈ A, v.1 a ≤ ∏ v ∈ A, ‖mixedEmbedding K a‖ :=
          Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ hle v.1
      _ = _ := Finset.prod_const _
  have auxStep2 : Real.exp (-(Real.pi * ∑ v : InfinitePlace K, (v.mult : ℝ) * Y v * v a ^ 2)) ≤
      Real.exp (-(Real.pi * δ * ‖mixedEmbedding K a‖ ^ 2)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    have auxStep3 : ∀ v ∈ (Finset.univ : Finset (InfinitePlace K)),
        0 ≤ (v.mult : ℝ) * Y v * v a ^ 2 := fun v _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hδ.trans (hY v))) (sq_nonneg _)
    calc δ * ‖mixedEmbedding K a‖ ^ 2 = (1 * δ) * w₀ a ^ 2 := by rw [hn, one_mul]
      _ ≤ ((w₀.mult : ℝ) * Y w₀) * w₀ a ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul one_le_mult (hY w₀) hδ (Nat.cast_nonneg _))
            (sq_nonneg _)
      _ ≤ _ := Finset.single_le_sum auxStep3 (Finset.mem_univ w₀)
  exact mul_le_mul auxStep1 auxStep2 (Real.exp_pos _).le (by positivity)

set_option maxHeartbeats 600000 in
private lemma aux4654_expStrictBound_21 (δ : ℝ) (hδ : 0 < δ) (k d : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, 0 < u →
      u ^ k * Real.exp (-(Real.pi * δ * u ^ 2)) ≤ C * u ^ (-((d : ℝ) + 1)) := by
  refine ⟨max 1 ((k + d + 1).factorial / (Real.pi * δ) ^ (k + d + 1)), fun u hu ↦ ?_⟩
  have hpd : 0 < Real.pi * δ := mul_pos Real.pi_pos hδ
  have hr : u ^ (-((d : ℝ) + 1)) = (u ^ (d + 1))⁻¹ := by
    rw [Real.rpow_neg hu.le, ← Nat.cast_succ, Real.rpow_natCast]
  rcases le_or_gt u 1 with h1 | h1
  · have hk : u ^ k ≤ 1 := pow_le_one₀ hu.le h1
    have he : Real.exp (-(Real.pi * δ * u ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hpd.le (sq_nonneg u)))
    have e1 : u ^ k * Real.exp (-(Real.pi * δ * u ^ 2)) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul hk he (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have e2 : 1 ≤ u ^ (-((d : ℝ) + 1)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu h1
        (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    calc _ ≤ 1 := e1
      _ ≤ u ^ (-((d : ℝ) + 1)) := e2
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · obtain ⟨x, auxStep4⟩ : ∃ x, x = Real.pi * δ * u ^ 2 := ⟨_, rfl⟩
    rw [← auxStep4]
    have hx : 0 < x := by rw [auxStep4]; positivity
    have h0 := Real.pow_div_factorial_le_exp x hx.le (k + d + 1)
    rw [div_le_iff₀ (by positivity)] at h0
    have auxStep2 : Real.exp (-x) * x ^ (k + d + 1) ≤ (k + d + 1).factorial := by
      calc Real.exp (-x) * x ^ (k + d + 1)
          ≤ Real.exp (-x) * (Real.exp x * (k + d + 1).factorial) :=
            mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
        _ = (k + d + 1).factorial := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hr, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have auxStep5 : u ^ k * u ^ (d + 1) ≤ u ^ (2 * (k + d + 1)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ h1.le (by omega)
    have hxm : x ^ (k + d + 1) = (Real.pi * δ) ^ (k + d + 1) * u ^ (2 * (k + d + 1)) := by
      rw [auxStep4, mul_pow, ← pow_mul]
    calc u ^ k * Real.exp (-x) * u ^ (d + 1) = Real.exp (-x) * (u ^ k * u ^ (d + 1)) := by ring
      _ ≤ Real.exp (-x) * u ^ (2 * (k + d + 1)) :=
          mul_le_mul_of_nonneg_left auxStep5 (Real.exp_pos _).le
      _ = Real.exp (-x) * x ^ (k + d + 1) / (Real.pi * δ) ^ (k + d + 1) := by
          rw [hxm]; field_simp
      _ ≤ (k + d + 1).factorial / (Real.pi * δ) ^ (k + d + 1) :=
          div_le_div_of_nonneg_right auxStep2 (by positivity)
      _ ≤ _ := le_max_right _ _

private lemma aux4655_summableExp_3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] (k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) :
    Summable (fun z : L ↦ ‖(z : E)‖ ^ k * Real.exp (-(Real.pi * δ * ‖(z : E)‖ ^ 2))) := by
  classical
  obtain ⟨C, hC⟩ := aux4654_expStrictBound_21 δ hδ k (Module.finrank ℤ L)
  have hr : -((Module.finrank ℤ L : ℝ) + 1) < -(Module.finrank ℤ L : ℝ) := by linarith
  have hs := ((ZLattice.summable_norm_rpow L _ hr).mul_left C).add
    (hasSum_ite_eq (0 : L) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun z ↦ by positivity) (fun z ↦ ?_) hs
  by_cases hz : z = 0
  · subst hz
    simp only [ZeroMemClass.coe_zero, norm_zero, ite_true]
    rw [Real.zero_rpow (by linarith)]
    rcases k with _ | k <;> simp
  · simp only [hz, ite_false, add_zero]
    have hz' : (z : E) ≠ 0 := by simpa using hz
    exact hC _ (norm_pos_iff.mpr hz')

open scoped Classical in
private lemma aux4656_summableMixedEmbedding (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (k : ℕ)
    (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun a : (S : Set K) ↦ ‖mixedEmbedding K (a : K)‖ ^ k *
      Real.exp (-(Real.pi * δ * ‖mixedEmbedding K (a : K)‖ ^ 2))) := by
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 S hS
  let φ : ↥(S : Set K) → mixedEmbedding.idealLattice K I := fun a ↦
    ⟨mixedEmbedding K a, (mixedEmbedding.mem_idealLattice K I).mpr ⟨a, by simp [I], rfl⟩⟩
  have hφ : Function.Injective φ := fun a b h ↦
    Subtype.ext (mixedEmbedding_injective K (congrArg Subtype.val h))
  have h := aux4655_summableExp_3 (mixedEmbedding.idealLattice K I) k δ hδ
  have h2 := h.comp_injective hφ
  exact h2

/-- 正尺度时格上的高斯项绝对可和。 -/
theorem summable_thetaTerm (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (Y : InfinitePlace K → ℝ) (hY : ∀ v, 0 < Y v) :
    Summable (fun a : (S : Set K) ↦ ‖thetaTerm A (a : K) Y‖) := by
  classical
  obtain ⟨δ, hδ, auxStep6⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ v, δ ≤ Y v :=
    ⟨Finset.univ.inf' Finset.univ_nonempty Y, (Finset.lt_inf'_iff _).mpr fun v _ ↦ hY v,
      fun v ↦ Finset.inf'_le _ (Finset.mem_univ v)⟩
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun a ↦ aux4653_cexpLeMixedEmbedding A a Y δ hδ.le auxStep6)
    (aux4656_summableMixedEmbedding S hS A.card δ hδ)

open scoped Classical in
private lemma aux4658_mixedEmbeddingBound (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : K, a ∈ S → a ≠ 0 → ε ≤ ‖mixedEmbedding K a‖ := by
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 S hS
  have hopen := isOpen_discrete ({0} : Set (mixedEmbedding.idealLattice K I))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 rfl
  refine ⟨ε, hε, fun a ha ha0 ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  let z : mixedEmbedding.idealLattice K I :=
    ⟨mixedEmbedding K a, (mixedEmbedding.mem_idealLattice K I).mpr ⟨a, by simpa [I] using ha, rfl⟩⟩
  have hz : z ∈ Metric.ball (0 : mixedEmbedding.idealLattice K I) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hlt
  have auxStep7 : z = 0 := hball hz
  apply ha0
  have h0 : mixedEmbedding K a = 0 := congrArg Subtype.val auxStep7
  exact mixedEmbedding_injective K (h0.trans (map_zero _).symm)

set_option maxHeartbeats 600000 in
/-- 去掉原点后取得指数衰减。 -/
theorem thetaTail_exponential (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ Y : InfinitePlace K → ℝ, (∀ v, δ ≤ Y v) → ∀ t : ℝ, 1 ≤ t →
      ∑' a : {b : K // b ∈ S ∧ b ≠ 0}, ‖thetaTerm A (a : K) (fun v ↦ t * Y v)‖ ≤ C * Real.exp (-c * t) := by
  classical
  obtain ⟨ε, hε, auxStep8⟩ := aux4658_mixedEmbeddingBound S hS
  obtain ⟨G, hG⟩ : ∃ G : {b : K // b ∈ S ∧ b ≠ 0} → ℝ, G = fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦
      ‖mixedEmbedding K (a : K)‖ ^ A.card *
        Real.exp (-(Real.pi * δ * ‖mixedEmbedding K (a : K)‖ ^ 2)) := ⟨_, rfl⟩
  have auxStep9 : Summable G := by
    have h := aux4656_summableMixedEmbedding S hS A.card δ hδ
    have h2 := h.comp_injective (i := fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦
      (⟨a.1, a.2.1⟩ : ↥(S : Set K))) (fun a b h ↦ by simpa [Subtype.ext_iff] using h)
    rw [hG]
    exact h2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.pi * δ * ε ^ 2 := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  refine ⟨Real.exp c * ∑' a, G a, c, hcpos, fun Y hY t ht ↦ ?_⟩
  have hbound : ∀ a : {b : K // b ∈ S ∧ b ≠ 0}, ‖thetaTerm A (a : K) (fun v ↦ t * Y v)‖ ≤
      Real.exp c * Real.exp (-c * t) * G a := by
    intro a
    have h1 := aux4653_cexpLeMixedEmbedding A (a : K) (fun v ↦ t * Y v) (t * δ)
      (mul_nonneg (by linarith) hδ.le) (fun v ↦ mul_le_mul_of_nonneg_left (hY v) (by linarith))
    refine h1.trans ?_
    have hu := auxStep8 a a.2.1 a.2.2
    rw [hG]
    dsimp only
    obtain ⟨u, auxStep10⟩ : ∃ u, u = ‖mixedEmbedding K (a : K)‖ := ⟨_, rfl⟩
    rw [← auxStep10] at hu ⊢
    rw [show Real.exp c * Real.exp (-c * t) * (u ^ A.card * Real.exp (-(Real.pi * δ * u ^ 2)))
        = u ^ A.card * Real.exp (c + -c * t + -(Real.pi * δ * u ^ 2)) by
      rw [Real.exp_add, Real.exp_add]; ring]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (hε.le.trans hu) _)
    have hε2 : ε ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hε.le hu 2
    have hpd : 0 < Real.pi * δ := mul_pos Real.pi_pos hδ
    have key : 0 ≤ (Real.pi * δ) * ((t - 1) * (u ^ 2 - ε ^ 2)) :=
      mul_nonneg hpd.le (mul_nonneg (by linarith) (by linarith))
    rw [hc]
    nlinarith [key]
  have hsum : Summable (fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦
      ‖thetaTerm A (a : K) (fun v ↦ t * Y v)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound (auxStep9.mul_left _)
  calc ∑' a : {b : K // b ∈ S ∧ b ≠ 0}, ‖thetaTerm A (a : K) (fun v ↦ t * Y v)‖
      ≤ ∑' a, Real.exp c * Real.exp (-c * t) * G a :=
        Summable.tsum_le_tsum hbound hsum (auxStep9.mul_left _)
    _ = Real.exp c * (∑' a, G a) * Real.exp (-c * t) := by rw [tsum_mul_left]; ring

end Completion

end Goldbach.Dedekind

/- P.M81346 · 15 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
private lemma aux4486_measurableSetLogSpace (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (unitDomain K) := by
  unfold unitDomain
  exact ZSpan.fundamentalDomain_measurableSet _

open scoped Classical in
private lemma aux4487_volumeLtTop_4 (K : Type*) [Field K] [NumberField K] :
    volume (unitDomain K) < ⊤ := by
  unfold unitDomain
  exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top

private lemma aux4488_continuousLogSpace_3 (A : Finset {v : InfinitePlace K // v.IsReal}) :
    Continuous fun y : logSpace K ↦ oddScale A y :=
  Complex.continuous_ofReal.comp
    (continuous_finsetProd _ fun v _ ↦ Real.continuous_exp.comp ((continuous_logScale v.1).div_const 2))

private lemma aux4489_continuousLogSpace_5 (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K) :
    Continuous fun p : ℝ × logSpace K ↦ thetaTerm A a (fun v ↦ p.1 * placeScale p.2 v) := by
  simp only [thetaTerm, placeScale]
  exact continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_finsetSum _ fun v _ ↦ (continuous_const.mul
      (continuous_fst.mul (Real.continuous_exp.comp ((continuous_logScale v).comp continuous_snd)))).mul
        continuous_const))).neg))

private lemma aux4490_polyLeExp (A : Finset {v : InfinitePlace K // v.IsReal}) (R : ℝ)
    (y : logSpace K) (hy : ∀ v, |logScale y v| ≤ R) :
    ‖oddScale A y‖ ≤ Real.exp (R / 2) ^ A.card := by
  rw [oddScale, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun v _ ↦
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hy v.1)).2])

private lemma aux4491_cexpBound_5 (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (a : K) (δ : ℝ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖w a * thetaTerm A a Y‖ ≤ B * ‖thetaTerm A a (fun _ ↦ δ)‖ := by
  rw [norm_mul]
  exact mul_le_mul (hw a) (thetaTerm_antitone A a _ _ hY) (norm_nonneg _)
    ((norm_nonneg _).trans (hw a))

private lemma aux4492_summableCexp (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    Summable fun a : (S : Set K) ↦ ‖w a * thetaTerm A (a : K) Y‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ aux4491_cexpBound_5 A w B hw a δ Y hY)
    ((summable_thetaTerm S hS A _ fun _ ↦ hδ).mul_left B)

private lemma aux4493_aevalIdentityLeCexp (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖weightedTheta (S : Set K) w A Y‖ ≤ B * ∑' a : (S : Set K), ‖thetaTerm A (a : K) (fun _ ↦ δ)‖ := by
  rw [weightedTheta_terms, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (aux4492_summableCexp S hS w B hw A δ hδ Y hY)).trans
    (Summable.tsum_le_tsum (fun a ↦ aux4491_cexpBound_5 A w B hw a δ Y hY)
      (aux4492_summableCexp S hS w B hw A δ hδ Y hY)
      ((summable_thetaTerm S hS A _ fun _ ↦ hδ).mul_left B))

private lemma aux4494_continuousOnLeExp (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) :
    ContinuousOn (fun p : ℝ × logSpace K ↦
        oddScale A p.2 * weightedTheta (S : Set K) w A (fun v ↦ p.1 * placeScale p.2 v))
      {p | ∀ v, δ ≤ p.1 * placeScale p.2 v} := by
  refine ((aux4488_continuousLogSpace_3 A).comp continuous_snd).continuousOn.mul ?_
  simp_rw [weightedTheta_terms]
  refine continuousOn_tsum (u := fun a : (S : Set K) ↦ B * ‖thetaTerm A (a : K) (fun _ ↦ δ)‖)
    (fun a ↦ (continuous_const.mul (aux4489_continuousLogSpace_5 A (a : K))).continuousOn)
    ((summable_thetaTerm S hS A _ fun _ ↦ hδ).mul_left B) ?_
  intro a p hp
  exact aux4491_cexpBound_5 A w B hw a δ _ hp

private lemma aux4495_polyIdentity_8 (w : K → ℂ) (y : logSpace K)
    (Y : InfinitePlace K → ℝ) :
    oddScale (∅ : Finset {v : InfinitePlace K // v.IsReal}) y * (w 0 * thetaTerm ∅ 0 Y) = w 0 := by
  simp [oddScale, thetaTerm]

private lemma aux4496_polyEqZero (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hA : A ≠ ∅) (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    oddScale A y * (w 0 * thetaTerm A 0 Y) = 0 := by
  obtain ⟨v, auxStep1⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  have h0 : (∏ v ∈ A, ((embedding_of_isReal v.2 (0 : K) : ℝ) : ℂ)) = 0 :=
    Finset.prod_eq_zero auxStep1 (by simp)
  simp [thetaTerm, h0, hA]

omit [NumberField K] in
private lemma aux4497_summableDistinct (S : FractionalIdeal (𝓞 K)⁰ K) (g : K → ℝ)
    (hg : Summable fun a : (S : Set K) ↦ g a) :
    Summable fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦ g a :=
  hg.comp_injective (i := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K)))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma aux4498_aevalIdentityEqCexp_2 (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (Y : InfinitePlace K → ℝ)
    (hsum : Summable fun a : (S : Set K) ↦ w a * thetaTerm A (a : K) Y) :
    weightedTheta (S : Set K) w A Y - w 0 * thetaTerm A 0 Y =
      ∑' a : {b : K // b ∈ S ∧ b ≠ 0}, w a * thetaTerm A (a : K) Y := by
  classical
  have h0 : (0 : K) ∈ (S : Set K) := S.zero_mem
  rw [weightedTheta_terms, hsum.tsum_eq_add_tsum_ite ⟨0, h0⟩, add_sub_cancel_left]
  have hi : Function.Injective
      (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K))) :=
    fun x y h ↦ Subtype.ext (Subtype.mk.inj h)
  rw [← hi.tsum_eq (f := fun n : (S : Set K) ↦
    if n = ⟨0, h0⟩ then 0 else w n * thetaTerm A (n : K) Y)]
  · refine tsum_congr fun b ↦ ?_
    rw [if_neg]
    intro h
    exact b.2.2 (congrArg Subtype.val h)
  · intro a ha
    by_cases h : a = ⟨0, h0⟩
    · simp [Function.mem_support, h] at ha
    · exact ⟨⟨a.1, a.2, fun h' ↦ h (Subtype.ext h')⟩, rfl⟩

set_option maxHeartbeats 600000 in
open scoped Classical in
/-- 正实轴上 theta 平均连续。 -/
theorem continuous_thetaAverage (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ContinuousOn (thetaAverage (S : Set K) w A) (Set.Ioi 0) := by
  obtain ⟨R, hR⟩ := logScale_bounded (K := K)
  have hF := aux4486_measurableSetLogSpace K
  have : IsFiniteMeasure (volume.restrict (unitDomain K)) :=
    isFiniteMeasure_restrict.mpr (aux4487_volumeLtTop_4 K).ne
  have auxStep2 : ∀ y ∈ unitDomain K, ∀ v, Real.exp (-R) ≤ placeScale y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  intro t₀ ht₀
  have auxStep3 : (0 : ℝ) < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  show ContinuousAt (fun t ↦ ∫ y in unitDomain K,
    oddScale A y * weightedTheta (S : Set K) w A (fun v ↦ t * placeScale y v)) t₀
  set δ := t₀ / 2 * Real.exp (-R) with auxStep4
  have hδ : 0 < δ := by positivity
  have hmem : ∀ t, t₀ / 2 < t → ∀ y ∈ unitDomain K,
      (t, y) ∈ {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * placeScale p.2 v} := by
    intro t ht y hy v
    exact mul_le_mul ht.le (auxStep2 y hy v) (Real.exp_pos _).le (by linarith)
  have hcont := aux4494_continuousOnLeExp S hS w B hw A δ hδ
  have hnhds : ∀ᶠ t in nhds t₀, t₀ / 2 < t := Ioi_mem_nhds (by linarith)
  apply continuousAt_of_dominated (bound := fun _ ↦ Real.exp (R / 2) ^ A.card *
    (B * ∑' a : (S : Set K), ‖thetaTerm A (a : K) (fun _ ↦ δ)‖))
  · filter_upwards [hnhds] with t ht
    refine ContinuousOn.aestronglyMeasurable ?_ hF
    have h2 : ContinuousOn (fun y : logSpace K ↦
        oddScale A y * weightedTheta (S : Set K) w A (fun v ↦ t * placeScale y v)) (unitDomain K) := by
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (unitDomain K)
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * placeScale p.2 v} := fun y hy ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h2
  · filter_upwards [hnhds] with t ht
    refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (aux4490_polyLeExp A R y (hR y hy))
      (aux4493_aevalIdentityLeCexp S hS w B hw A δ hδ _ (hmem t ht y hy)) (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    have h1 : ContinuousOn (fun t : ℝ ↦
        oddScale A y * weightedTheta (S : Set K) w A (fun v ↦ t * placeScale y v)) (Set.Ioi (t₀ / 2)) := by
      have hg : Continuous fun t : ℝ ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_id.prodMk continuous_const
      have hmaps : Set.MapsTo (fun t : ℝ ↦ ((t, y) : ℝ × logSpace K)) (Set.Ioi (t₀ / 2))
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * placeScale p.2 v} := fun t ht ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h1.continuousAt (Ioi_mem_nhds (by linarith))

set_option maxHeartbeats 600000 in
open scoped Classical in
/-- 大尺度下平均值减去原点贡献后指数衰减。 -/
theorem thetaAverage_decay (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      ‖thetaAverage (S : Set K) w A t - thetaConstant K w A‖ ≤ C * Real.exp (-c * t) := by
  obtain ⟨R, hR⟩ := logScale_bounded (K := K)
  have hF := aux4486_measurableSetLogSpace K
  have hvol := aux4487_volumeLtTop_4 K
  have : IsFiniteMeasure (volume.restrict (unitDomain K)) := isFiniteMeasure_restrict.mpr hvol.ne
  have auxStep2 : ∀ y ∈ unitDomain K, ∀ v, Real.exp (-R) ≤ placeScale y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  have hB : 0 ≤ B := (norm_nonneg _).trans (hw 0)
  obtain ⟨C, c, hc, hC⟩ := thetaTail_exponential S hS A (Real.exp (-R)) (Real.exp_pos _)
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℂ, (∀ y Y, oddScale A y * (w 0 * thetaTerm A 0 Y) = k) ∧
      thetaConstant K w A = ∫ _ in unitDomain K, k := by
    by_cases hA : A = ∅
    · subst hA
      refine ⟨w 0, fun y Y ↦ aux4495_polyIdentity_8 w y Y, ?_⟩
      rw [setIntegral_const, Complex.real_smul, Measure.real]
      simp [thetaConstant, mul_comm]
    · refine ⟨0, fun y Y ↦ aux4496_polyEqZero w A hA y Y, ?_⟩
      simp [thetaConstant, hA]
  refine ⟨Real.exp (R / 2) ^ A.card * (B * C) * volume.real (unitDomain K), c, hc, fun t ht ↦ ?_⟩
  have auxStep5 : (0 : ℝ) < t := by linarith
  have hmem : ∀ y ∈ unitDomain K, ∀ v, Real.exp (-R) ≤ t * placeScale y v := fun y hy v ↦ by
    have := auxStep2 y hy v
    nlinarith [Real.exp_pos (-R)]
  have hint : Integrable (fun y : logSpace K ↦
      oddScale A y * weightedTheta (S : Set K) w A (fun v ↦ t * placeScale y v))
      (volume.restrict (unitDomain K)) := by
    refine Integrable.of_bound ?_ (Real.exp (R / 2) ^ A.card *
      (B * ∑' a : (S : Set K), ‖thetaTerm A (a : K) (fun _ ↦ Real.exp (-R))‖)) ?_
    · have hcont := aux4494_continuousOnLeExp S hS w B hw A (Real.exp (-R)) (Real.exp_pos _)
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (unitDomain K)
          {p : ℝ × logSpace K | ∀ v, Real.exp (-R) ≤ p.1 * placeScale p.2 v} :=
        fun y hy ↦ hmem y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3.aestronglyMeasurable hF
    · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
      rw [norm_mul]
      exact mul_le_mul (aux4490_polyLeExp A R y (hR y hy))
        (aux4493_aevalIdentityLeCexp S hS w B hw A _ (Real.exp_pos _) _ (hmem y hy)) (norm_nonneg _)
        (by positivity)
  have auxStep6 : ∀ y ∈ unitDomain K,
      ‖oddScale A y * weightedTheta (S : Set K) w A (fun v ↦ t * placeScale y v) - k‖ ≤
        Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) := by
    intro y hy
    set Y : InfinitePlace K → ℝ := fun v ↦ t * placeScale y v with auxStep7
    have auxStep8 : ∀ v, 0 < Y v := fun v ↦ mul_pos auxStep5 (Real.exp_pos _)
    have hsN := aux4492_summableCexp S hS w B hw A _ (Real.exp_pos _) Y (hmem y hy)
    rw [← hk y Y, ← mul_sub, aux4498_aevalIdentityEqCexp_2 S w A Y hsN.of_norm, norm_mul]
    refine mul_le_mul (aux4490_polyLeExp A R y (hR y hy)) ?_ (norm_nonneg _) (by positivity)
    have hs1 := aux4497_summableDistinct S (fun a ↦ ‖w a * thetaTerm A a Y‖) hsN
    have auxStep9 := aux4497_summableDistinct S (fun a ↦ ‖thetaTerm A a Y‖)
      (summable_thetaTerm S hS A Y auxStep8)
    refine (norm_tsum_le_tsum_norm hs1).trans ?_
    refine (Summable.tsum_le_tsum (g := fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦
      B * ‖thetaTerm A (a : K) Y‖) (fun a ↦ ?_) hs1 (auxStep9.mul_left B)).trans ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hC (placeScale y) (auxStep2 y hy) t ht) hB
  have heq : thetaAverage (S : Set K) w A t - thetaConstant K w A = ∫ y in unitDomain K,
      (oddScale A y * weightedTheta (S : Set K) w A (fun v ↦ t * placeScale y v) - k) := by
    rw [hk', integral_sub hint (integrable_const k)]
    rfl
  rw [heq]
  calc _ ≤ Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) *
        volume.real (unitDomain K) := norm_setIntegral_le_of_norm_le_const hvol auxStep6
    _ = _ := by ring

end Completion

end Goldbach.Dedekind

/- P.M19948 · 1 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 600000 in
/-- 组装弱函数方程所需的连续性、反射和两端界。 -/
theorem theta_weakFE (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (auxStep1 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * signWeight A ((ε : 𝓞 K) : K) = w a) :
    ∃ P : WeakFEPair ℂ, P.f = thetaAverage (Λ : Set K) w A ∧
      P.g = thetaAverage (traceDualSet (M : Set K)) (residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A ∧
      P.k = reflectionWeight K A ∧ P.ε = ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ∧
      P.f₀ = thetaConstant K w A ∧ P.g₀ = thetaConstant K (residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A := by
  classical
  obtain ⟨M', auxStep2, hM'⟩ := dual_isFractionalIdeal M hM
  have auxStep3 : ∀ b, ‖residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup
      (M : Submodule (𝓞 K) K).toAddSubgroup w b‖ ≤ B := residueTransform_bounded Λ M w B hw
  have auxStep4 := continuous_thetaAverage Λ hΛ w B hw A
  have auxStep5 : ContinuousOn (thetaAverage (traceDualSet (M : Set K))
      (residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A)
      (Set.Ioi 0) := by
    rw [← hM']; exact continuous_thetaAverage M' auxStep2 _ B auxStep3 A
  have auxStep6 : ∀ (S : FractionalIdeal (𝓞 K)⁰ K), S ≠ 0 → ∀ (u : K → ℂ), (∀ a, ‖u a‖ ≤ B) →
      ∀ r : ℝ, (fun t ↦ thetaAverage (S : Set K) u A t - thetaConstant K u A) =O[Filter.atTop]
        (fun t : ℝ ↦ t ^ r) := by
    intro S hS u hu r
    obtain ⟨C, c, hc, hb⟩ := thetaAverage_decay S hS u B hu A
    have h1 : (fun t : ℝ ↦ thetaAverage (S : Set K) u A t - thetaConstant K u A) =O[Filter.atTop]
        (fun t : ℝ ↦ Real.exp (-c * t)) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hb t ht
    exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO
  have hk : 0 < reflectionWeight K A := by
    have h1 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    have h2 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    unfold reflectionWeight
    linarith
  have hε : ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
      ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ≠ 0 := by
    refine div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr I_ne_zero)) (mul_ne_zero ?_ ?_)
    · have : FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        fun h ↦ hΛ (FractionalIdeal.absNorm_eq_zero_iff.mp h)
      exact_mod_cast this
    · refine Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr ?_))
      exact_mod_cast discr_ne_zero K
  refine ⟨{ f := thetaAverage (Λ : Set K) w A
            g := thetaAverage (traceDualSet (M : Set K)) (residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w) A
            k := reflectionWeight K A
            ε := ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
              ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)))
            f₀ := thetaConstant K w A
            g₀ := thetaConstant K (residueTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w) A
            hf_int := auxStep4.locallyIntegrableOn measurableSet_Ioi
            hg_int := auxStep5.locallyIntegrableOn measurableSet_Ioi
            hk := hk
            hε := hε
            h_feq := fun x hx ↦ by
              rw [smul_eq_mul]
              exact average_inversion Λ M hΛ hM auxStep1 A w B hper hw hunit x hx
            hf_top := auxStep6 Λ hΛ w hw
            hg_top := fun r ↦ by
              have := auxStep6 M' auxStep2 _ auxStep3 r
              rwa [hM'] at this }, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Completion

end Goldbach.Dedekind
end FileZeroThetaDecay

section FileZeroUnitCone
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 单位轨道与基本锥展开

先处理非负积分，再由绝对可积性处理复值积分。有限扭单位给出重数。

移植自 Alpöge、匿名合作者与 Claude 的 project-zeros，按声明依赖提取。
题源、原符号和行号见 zeros/complete_map.tsv，署名与许可见 zeros/NOTICE、zeros/LICENSE。
-/

/- P.M26353 · 16 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private abbrev aux4736_mixedEmbeddingFundamentalCone_2 (S : FractionalIdeal (𝓞 K)⁰ K) :=
  {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}

private abbrev aux4737_fundamentalConeInProof (S : FractionalIdeal (𝓞 K)⁰ K) := {b : K // b ∈ S ∧ b ≠ 0}

omit [NumberField K] in
private theorem aux4738_mulMemS_2 (S : FractionalIdeal (𝓞 K)⁰ K) (ε : (𝓞 K)ˣ) {a : K} (ha : a ∈ S) :
    (ε : K) * a ∈ S := by
  have h := (S : Submodule (𝓞 K) K).smul_mem (ε : 𝓞 K) ha
  rwa [Algebra.smul_def] at h

omit [NumberField K] in
private theorem aux4739_mixedEmbeddingIdentity_4 (u : (𝓞 K)ˣ) (x : K) :
    u • mixedEmbedding K x = mixedEmbedding K ((u : K) * x) := by
  rw [mixedEmbedding.unitSMul_smul, map_mul]

private theorem aux4740_aNeZero_8 {a : K}
    (h : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) : a ≠ 0 := by
  intro h0
  subst h0
  exact (mixedEmbedding.fundamentalCone.norm_pos_of_mem h).ne' (by simp)

omit [NumberField K] in
private theorem aux4741_mulEqA_9 {a0 a : K} {ε ε0 : (𝓞 K)ˣ} (h : (ε0 : K) * a0 = ε * a) :
    ((ε⁻¹ * ε0 : (𝓞 K)ˣ) : K) * a0 = a := by
  rw [NumberField.Units.coe_mul, mul_assoc, h, ← mul_assoc, ← NumberField.Units.coe_mul,
    inv_mul_cancel, NumberField.Units.coe_one, one_mul]

omit [NumberField K] in
private theorem aux4742_mulIdentity_1565 (a0 : K) (ε0 ζ : (𝓞 K)ˣ) :
    ((ε0 * ζ⁻¹ : (𝓞 K)ˣ) : K) * ((ζ : K) * a0) = ε0 * a0 := by
  rw [NumberField.Units.coe_mul, mul_assoc, ← mul_assoc (((ζ⁻¹ : (𝓞 K)ˣ)) : K),
    ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one, one_mul]

private theorem aux4743_mulMemTorsion {a0 a : K}
    (ha0 : mixedEmbedding K a0 ∈ mixedEmbedding.fundamentalCone K)
    (ha : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) {ε ε0 : (𝓞 K)ˣ}
    (h : (ε0 : K) * a0 = ε * a) : ε⁻¹ * ε0 ∈ torsion K := by
  rw [← mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion ha0, aux4739_mixedEmbeddingIdentity_4,
    aux4741_mulEqA_9 h]
  exact ha

private theorem aux4744_mulEqB_2 (S : FractionalIdeal (𝓞 K)⁰ K) (b : aux4737_fundamentalConeInProof S) :
    ∃ p : aux4736_mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ, ((p.2 : K) * p.1) = b := by
  obtain ⟨auxStep1, auxStep2⟩ := b.2
  have hn : mixedEmbedding.norm (mixedEmbedding K (b : K)) ≠ 0 := by
    rw [Ne, mixedEmbedding.norm_eq_zero_iff' ⟨(b : K), rfl⟩, map_eq_zero]
    exact auxStep2
  obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem hn
  rw [aux4739_mixedEmbeddingIdentity_4] at hu
  refine ⟨(⟨(u : K) * b, aux4738_mulMemS_2 S u auxStep1, hu⟩, u⁻¹), ?_⟩
  change ((u⁻¹ : (𝓞 K)ˣ) : K) * ((u : K) * b) = b
  rw [← mul_assoc, ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one,
    one_mul]

private def aux4745_mulNeZeroNumberField (S : FractionalIdeal (𝓞 K)⁰ K) (p : aux4736_mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ) : aux4737_fundamentalConeInProof S :=
  ⟨(p.2 : K) * p.1, aux4738_mulMemS_2 S p.2 p.1.2.1,
    mul_ne_zero (NumberField.Units.coe_ne_zero _) (aux4740_aNeZero_8 p.1.2.2)⟩

private def aux4746_abcStatementPair (S : FractionalIdeal (𝓞 K)⁰ K) (g : aux4737_fundamentalConeInProof S → aux4736_mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) (p : aux4736_mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ) :
    aux4737_fundamentalConeInProof S × torsion K :=
  (aux4745_mulNeZeroNumberField S p, ⟨p.2⁻¹ * (g (aux4745_mulNeZeroNumberField S p)).2,
    aux4743_mulMemTorsion (g (aux4745_mulNeZeroNumberField S p)).1.2.2 p.1.2.2 (hg (aux4745_mulNeZeroNumberField S p))⟩)

private def aux4747_bombieriLangHeightsAbcStatement (S : FractionalIdeal (𝓞 K)⁰ K) (g : aux4737_fundamentalConeInProof S → aux4736_mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ)
    (q : aux4737_fundamentalConeInProof S × torsion K) : aux4736_mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ :=
  (⟨((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1, aux4738_mulMemS_2 S _ (g q.1).1.2.1, by
      rw [← aux4739_mixedEmbeddingIdentity_4]
      exact mixedEmbedding.fundamentalCone.torsion_smul_mem_of_mem (g q.1).1.2.2 q.2.2⟩,
    (g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹)

omit [NumberField K] in
private theorem aux4748_mulIdentity_895 (ε ε0 : (𝓞 K)ˣ) : ε0 * (ε⁻¹ * ε0)⁻¹ = ε := by group

omit [NumberField K] in
private theorem aux4749_mulIdentity_1157 (ζ ε0 : (𝓞 K)ˣ) : (ε0 * ζ⁻¹)⁻¹ * ε0 = ζ := by group

private def aux4750_latticeInProof_2 (S : FractionalIdeal (𝓞 K)⁰ K) (g : aux4737_fundamentalConeInProof S → aux4736_mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) : aux4736_mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ ≃ aux4737_fundamentalConeInProof S × torsion K where
  toFun := aux4746_abcStatementPair S g hg
  invFun := aux4747_bombieriLangHeightsAbcStatement S g
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact aux4741_mulEqA_9 (hg (aux4745_mulNeZeroNumberField S p))
    · exact aux4748_mulIdentity_895 p.2 (g (aux4745_mulNeZeroNumberField S p)).2
  right_inv q := by
    have h1 : aux4745_mulNeZeroNumberField S (aux4747_bombieriLangHeightsAbcStatement S g q) = q.1 := by
      apply Subtype.ext
      change (((g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹ : (𝓞 K)ˣ) : K) * (((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1) = q.1
      rw [aux4742_mulIdentity_1565, hg]
    refine Prod.ext h1 (Subtype.ext ?_)
    change (aux4747_bombieriLangHeightsAbcStatement S g q).2⁻¹ * (g (aux4745_mulNeZeroNumberField S (aux4747_bombieriLangHeightsAbcStatement S g q))).2 = (q.2 : (𝓞 K)ˣ)
    rw [h1]
    exact aux4749_mulIdentity_1157 _ _

/-- 按基本锥和单位轨道重排，保留扭单位重数。 -/
theorem unfold_unitOrbits (S : FractionalIdeal (𝓞 K)⁰ K) (F : K → ENNReal) :
    ((torsionOrder K : ℕ) : ENNReal) * ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, F b =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∑' ε : (𝓞 K)ˣ, F ((ε : K) * a) := by
  classical
  choose g hg using aux4744_mulEqB_2 S
  have : Fintype (torsion K) := Fintype.ofFinite _
  have auxStep3 : ∀ b : aux4737_fundamentalConeInProof S, ∑' _ : torsion K, F (b : K) = ((torsionOrder K : ℕ) : ENNReal) * F b := by
    intro b
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, torsionOrder,
      Nat.card_eq_fintype_card]
  calc ((torsionOrder K : ℕ) : ENNReal) * ∑' b : aux4737_fundamentalConeInProof S, F b
      = ∑' b : aux4737_fundamentalConeInProof S, ∑' _ : torsion K, F (b : K) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun b => (auxStep3 b).symm
    _ = ∑' q : aux4737_fundamentalConeInProof S × torsion K, F (q.1 : K) :=
        (ENNReal.tsum_prod' (f := fun q : aux4737_fundamentalConeInProof S × torsion K => F (q.1 : K))).symm
    _ = ∑' p : aux4736_mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ, F ((p.2 : K) * p.1) :=
        ((aux4750_latticeInProof_2 S g hg).tsum_eq (fun q : aux4737_fundamentalConeInProof S × torsion K => F (q.1 : K))).symm
    _ = _ := ENNReal.tsum_prod' (f := fun p : aux4736_mixedEmbeddingFundamentalCone_2 S × (𝓞 K)ˣ => F ((p.2 : K) * p.1))

end Completion

end Goldbach.Dedekind

/- P.M33034 · 3 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical

private theorem aux4757_logEmbeddingMemSubmodule (ε : (𝓞 K)ˣ) :
    logEmbedding K (Additive.ofMul ε) ∈
      Submodule.span ℤ (Set.range ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))) := by
  rw [Module.Basis.ofZLatticeBasis_span]
  exact Submodule.mem_map.mpr ⟨Additive.ofMul ε, Submodule.mem_top, rfl⟩

private theorem aux4758_logEmbeddingIffTorsion (ε ε₀ : (𝓞 K)ˣ) :
    logEmbedding K (Additive.ofMul ε) = logEmbedding K (Additive.ofMul ε₀) ↔
      ε / ε₀ ∈ torsion K := by
  rw [← logEmbedding_eq_zero_iff, ofMul_div, map_sub, sub_eq_zero]

set_option maxHeartbeats 600000 in
/-- 由单位格的平铺公式展开积分。 -/
theorem integral_unitTiles {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (G : X × logSpace K → ENNReal) (hG : Measurable G) :
    ∑' ε : (𝓞 K)ˣ, ∫⁻ p in Set.univ ×ˢ unitDomain K,
        G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume) =
      ((torsionOrder K : ℕ) : ENNReal) * ∫⁻ p, G p ∂(μ.prod volume) := by
  let L : AddSubgroup (logSpace K) :=
    (Submodule.span ℤ (Set.range ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)))).toAddSubgroup
  have : Countable L := by
    change Countable (Submodule.span ℤ
      (Set.range ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))))
    infer_instance
  have hF : IsAddFundamentalDomain L (unitDomain K) (volume : Measure (logSpace K)) :=
    ZSpan.isAddFundamentalDomain' _ volume
  let φ : (𝓞 K)ˣ → L := fun ε ↦ ⟨logEmbedding K (Additive.ofMul ε), aux4757_logEmbeddingMemSubmodule ε⟩
  let H : logSpace K → ENNReal := fun y ↦ ∫⁻ x, G (x, y) ∂μ
  let k : L → ENNReal := fun ℓ ↦ ∫⁻ y in unitDomain K, H (y + (ℓ : logSpace K))
  have auxStep1 : ∀ c : logSpace K, ∫⁻ p in Set.univ ×ˢ unitDomain K, G (p.1, p.2 + c)
      ∂(μ.prod volume) = ∫⁻ y in unitDomain K, H (y + c) := by
    intro c
    rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm]
    exact (hG.comp (measurable_fst.prodMk (measurable_snd.add_const c))).aemeasurable
  have hR : ∫⁻ p, G p ∂(μ.prod volume) = ∑' ℓ : L, k ℓ := by
    rw [lintegral_prod_symm _ hG.aemeasurable, hF.lintegral_eq_tsum'']
    refine tsum_congr fun ℓ ↦ ?_
    refine lintegral_congr fun y ↦ ?_
    simp only [H]
    rw [add_comm]
    rfl
  have hsurj : Function.Surjective φ := by
    intro ℓ
    have h : (ℓ : logSpace K) ∈ (Submodule.span ℤ
        (Set.range ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)))).toAddSubgroup := ℓ.2
    rw [Submodule.mem_toAddSubgroup, Module.Basis.ofZLatticeBasis_span] at h
    obtain ⟨y, -, hy⟩ := Submodule.mem_map.mp h
    exact ⟨Additive.toMul y, Subtype.ext hy⟩
  have auxStep2 : ∀ ℓ : L, ENat.card (φ ⁻¹' {ℓ}) = (torsionOrder K : ℕ∞) := by
    intro ℓ
    obtain ⟨ε₀, rfl⟩ := hsurj ℓ
    have hmem : ∀ ε : (𝓞 K)ˣ, ε ∈ φ ⁻¹' {φ ε₀} ↔ ε / ε₀ ∈ torsion K := by
      intro ε
      rw [Set.mem_preimage, Set.mem_singleton_iff, ← aux4758_logEmbeddingIffTorsion, Subtype.ext_iff]
    let e : (φ ⁻¹' {φ ε₀}) ≃ torsion K :=
      { toFun := fun ε ↦ ⟨ε.1 / ε₀, (hmem ε.1).1 ε.2⟩
        invFun := fun t ↦ ⟨t.1 * ε₀, (hmem _).2 (by rw [mul_div_cancel_right]; exact t.2)⟩
        left_inv := fun ε ↦ Subtype.ext (div_mul_cancel ε.1 ε₀)
        right_inv := fun t ↦ Subtype.ext (mul_div_cancel_right t.1 ε₀) }
    rw [ENat.card_congr e, ENat.card_eq_coe_natCard, torsionOrder]
  calc ∑' ε : (𝓞 K)ˣ, ∫⁻ p in Set.univ ×ˢ unitDomain K,
        G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume)
      = ∑' ε : (𝓞 K)ˣ, k (φ ε) := tsum_congr fun ε ↦ auxStep1 _
    _ = ∑' ℓ : L, ∑' ε : (φ ⁻¹' {ℓ}), k (φ ε) := (ENNReal.tsum_fiberwise _ φ).symm
    _ = ∑' ℓ : L, ∑' _ : (φ ⁻¹' {ℓ}), k ℓ := by
        refine tsum_congr fun ℓ ↦ tsum_congr fun ε ↦ ?_
        rw [show φ ε.1 = ℓ from ε.2]
    _ = ∑' ℓ : L, ((torsionOrder K : ℕ) : ENNReal) * k ℓ := by
        refine tsum_congr fun ℓ ↦ ?_
        rw [ENNReal.tsum_const, auxStep2]
        rfl
    _ = ((torsionOrder K : ℕ) : ENNReal) * ∫⁻ p, G p ∂(μ.prod volume) := by
        rw [ENNReal.tsum_mul_left, hR]

end Completion

end Goldbach.Dedekind

/- P.M85741 · 9 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical

private lemma aux4698_countableBound : Countable K :=
  (Module.finBasis ℚ K).equivFun.toEquiv.injective.countable

private lemma aux4699_measurePreservingGtProd {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (v : logSpace K) :
    MeasurePreserving (fun p : X × logSpace K => (p.1, p.2 + v)) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).prod (measurePreserving_add_right volume v)

private lemma aux4700_univEqTorsionOrder_2 {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (G : X × logSpace K → ENNReal) (hG : AEMeasurable G (μ.prod volume)) :
    ∑' ε : (𝓞 K)ˣ, ∫⁻ p in Set.univ ×ˢ unitDomain K,
        G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume) =
      ((torsionOrder K : ℕ) : ENNReal) * ∫⁻ p, G p ∂(μ.prod volume) := by
  have auxStep1 : G =ᵐ[μ.prod volume] hG.mk G := hG.ae_eq_mk
  have h1 : ∀ ε : (𝓞 K)ˣ, ∫⁻ p in Set.univ ×ˢ unitDomain K,
        G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume) =
      ∫⁻ p in Set.univ ×ˢ unitDomain K,
        hG.mk G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume) := by
    intro ε
    apply lintegral_congr_ae
    exact ae_restrict_of_ae
      ((aux4699_measurePreservingGtProd μ (logEmbedding K (Additive.ofMul ε))).quasiMeasurePreserving.ae_eq_comp auxStep1)
  rw [tsum_congr h1, lintegral_congr_ae auxStep1]
  exact integral_unitTiles μ (hG.mk G) hG.measurable_mk

private lemma aux4701_univEqMixedEmbedding_3 {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ENNReal)
    (hG : ∀ a, AEMeasurable (G a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε))) :
    ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p in Set.univ ×ˢ unitDomain K, G b p ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫⁻ p, G a p ∂(μ.prod volume) := by
  have hw0 : ((torsionOrder K : ℕ) : ENNReal) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  apply (ENNReal.mul_right_inj hw0 (ENNReal.natCast_ne_top _)).mp
  rw [unfold_unitOrbits S
    (fun b => ∫⁻ p in Set.univ ×ˢ unitDomain K, G b p ∂(μ.prod volume)), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  have ha : (a : K) ∈ S := a.2.1
  simp only [hinv _ _ ha]
  exact aux4700_univEqTorsionOrder_2 μ (G a) (hG a)

/-- 非负积分按基本锥分解。 -/
theorem lintegral_cone {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ENNReal) (hG : ∀ a, Measurable (G a))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε))) :
    ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p in Set.univ ×ˢ unitDomain K, G b p ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫⁻ p, G a p ∂(μ.prod volume) := by
  exact aux4701_univEqMixedEmbedding_3 μ S G (fun a => (hG a).aemeasurable) hinv

private lemma aux4703_sumEqENNReal_2 {ι Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (H : ι → Y → ℝ) (hH : ∀ i, Integrable (H i) ν)
    (hp : ∑' i, ∫⁻ y, ENNReal.ofReal (H i y) ∂ν ≠ ⊤)
    (hn : ∑' i, ∫⁻ y, ENNReal.ofReal (-H i y) ∂ν ≠ ⊤) :
    ∑' i, ∫ y, H i y ∂ν =
      (∑' i, ∫⁻ y, ENNReal.ofReal (H i y) ∂ν).toReal -
        (∑' i, ∫⁻ y, ENNReal.ofReal (-H i y) ∂ν).toReal := by
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hH _)]
  rw [Summable.tsum_sub (ENNReal.summable_toReal hp) (ENNReal.summable_toReal hn),
    ENNReal.tsum_toReal_eq (fun i => ne_top_of_le_ne_top hp (ENNReal.le_tsum i)),
    ENNReal.tsum_toReal_eq (fun i => ne_top_of_le_ne_top hn (ENNReal.le_tsum i))]

private lemma aux4704_eNNRealLeNorm (x : ℝ) : ENNReal.ofReal x ≤ ‖x‖ₑ := by
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self x)

private lemma aux4705_univEqMixedEmbedding_2 {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (H : K → X × logSpace K → ℝ)
    (hH : ∀ a, AEStronglyMeasurable (H a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      H ((ε : K) * a) p = H a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)))
    (hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖H a p‖ₑ ∂(μ.prod volume) ≠ ⊤) :
    ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ p in Set.univ ×ˢ unitDomain K, H b p ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫ p, H a p ∂(μ.prod volume) := by
  have hnorm := aux4701_univEqMixedEmbedding_3 μ S (fun a p => ‖H a p‖ₑ) (fun a => (hH a).enorm)
    (by intro ε a ha p; simp only [hinv ε a ha p])
  have hpos := aux4701_univEqMixedEmbedding_3 μ S (fun a p => ENNReal.ofReal (H a p))
    (fun a => (hH a).aemeasurable.ennreal_ofReal) (by intro ε a ha p; simp only [hinv ε a ha p])
  have hneg := aux4701_univEqMixedEmbedding_3 μ S (fun a p => ENNReal.ofReal (-H a p))
    (fun a => (hH a).aemeasurable.neg.ennreal_ofReal) (by intro ε a ha p; simp only [hinv ε a ha p])
  beta_reduce at hnorm hpos hneg
  have auxStep2 := ne_top_of_le_ne_top hfin
    (ENNReal.tsum_le_tsum fun a => lintegral_mono fun p => aux4704_eNNRealLeNorm (H a p))
  have auxStep3 := ne_top_of_le_ne_top hfin
    (ENNReal.tsum_le_tsum fun a => lintegral_mono fun p =>
      (aux4704_eNNRealLeNorm (-H a p)).trans_eq (enorm_neg _))
  have auxStep4 := hfin
  rw [← hnorm] at auxStep4
  have auxStep5 := auxStep2
  rw [← hpos] at auxStep5
  have hnB := auxStep3
  rw [← hneg] at hnB
  rw [aux4703_sumEqENNReal_2 ((μ.prod volume).restrict (Set.univ ×ˢ unitDomain K))
      (fun b : {b : K // b ∈ S ∧ b ≠ 0} => H b) (fun b => ⟨(hH b).restrict,
      lt_top_iff_ne_top.2 (ne_top_of_le_ne_top auxStep4 (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} =>
        ∫⁻ p in Set.univ ×ˢ unitDomain K, ‖H b p‖ₑ ∂(μ.prod volume)) b))⟩) auxStep5 hnB,
    aux4703_sumEqENNReal_2 (μ.prod volume) (fun a : {x : K // x ∈ (S : Set K) ∧
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} => H a) (fun a => ⟨hH a,
      lt_top_iff_ne_top.2 (ne_top_of_le_ne_top hfin (ENNReal.le_tsum (f := fun a : {x : K //
        x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} =>
        ∫⁻ p, ‖H a p‖ₑ ∂(μ.prod volume)) a))⟩) auxStep2 auxStep3,
    hpos, hneg]

set_option maxHeartbeats 600000 in
/-- 在可积性假设下展开复值积分。 -/
theorem integral_cone {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (S : FractionalIdeal (𝓞 K)⁰ K) (G : K → X × logSpace K → ℂ)
    (hG : ∀ a, AEStronglyMeasurable (G a) (μ.prod volume))
    (hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : X × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)))
    (hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫⁻ p, ‖G a p‖ₑ ∂(μ.prod volume) ≠ ⊤) :
    Summable (fun a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ ∫ p, G a p ∂(μ.prod volume)) ∧
    ∫ p in Set.univ ×ˢ unitDomain K, (∑' b : {b : K // b ∈ S ∧ b ≠ 0}, G b p) ∂(μ.prod volume) =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∫ p, G a p ∂(μ.prod volume) := by
  have : Countable K := aux4698_countableBound
  have hnorm := aux4701_univEqMixedEmbedding_3 μ S (fun a p => ‖G a p‖ₑ) (fun a => (hG a).enorm)
    (by intro ε a ha p; simp only [hinv ε a ha p])
  beta_reduce at hnorm
  have hB := hfin
  rw [← hnorm] at hB
  have auxStep6 : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      Integrable (G b) ((μ.prod volume).restrict (Set.univ ×ˢ unitDomain K)) := fun b =>
    ⟨(hG b).restrict, lt_top_iff_ne_top.2 (ne_top_of_le_ne_top hB (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} =>
      ∫⁻ p in Set.univ ×ˢ unitDomain K, ‖G b p‖ₑ ∂(μ.prod volume)) b))⟩
  have auxStep7 : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      Integrable (G a) (μ.prod volume) := fun a =>
    ⟨hG a, lt_top_iff_ne_top.2 (ne_top_of_le_ne_top hfin (ENNReal.le_tsum (f := fun a : {x : K //
      x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} =>
      ∫⁻ p, ‖G a p‖ₑ ∂(μ.prod volume)) a))⟩
  have auxStep8 : Summable (fun a : {x : K // x ∈ (S : Set K) ∧
      mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K} ↦ ∫ p, G a p ∂(μ.prod volume)) :=
    Summable.of_norm_bounded (ENNReal.summable_toReal hfin) fun a => by
      simpa only [ofReal_norm] using norm_integral_le_lintegral_norm (G a)
  have auxStep9 : Summable (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦
      ∫ p in Set.univ ×ˢ unitDomain K, G b p ∂(μ.prod volume)) :=
    Summable.of_norm_bounded (ENNReal.summable_toReal hB) fun b => by
      simpa only [ofReal_norm] using norm_integral_le_lintegral_norm (G b)
  refine ⟨auxStep8, ?_⟩
  rw [integral_tsum (f := fun (b : {b : K // b ∈ S ∧ b ≠ 0}) p => G b p) (fun b => (hG b).restrict) hB]
  have auxStep10 : ∀ {Y : Type _} [MeasurableSpace Y] (ν : Measure Y) (f : Y → ℂ), Integrable f ν →
      (∫ y, f y ∂ν).re = ∫ y, (f y).re ∂ν := fun ν f hf => (integral_re hf).symm
  have auxStep11 : ∀ {Y : Type _} [MeasurableSpace Y] (ν : Measure Y) (f : Y → ℂ), Integrable f ν →
      (∫ y, f y ∂ν).im = ∫ y, (f y).im ∂ν := fun ν f hf => (integral_im hf).symm
  apply Complex.ext
  · rw [Complex.re_tsum auxStep9, Complex.re_tsum auxStep8, tsum_congr fun b => auxStep10 _ _ (auxStep6 b),
      tsum_congr fun a => auxStep10 _ _ (auxStep7 a)]
    exact aux4705_univEqMixedEmbedding_2 μ S (fun a p => (G a p).re)
      (fun a => Complex.continuous_re.comp_aestronglyMeasurable (hG a))
      (by intro ε a ha p; simp only [hinv ε a ha p])
      (ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun a => lintegral_mono fun p =>
        enorm_le_iff_norm_le.2 (Complex.abs_re_le_norm _)))
  · rw [Complex.im_tsum auxStep9, Complex.im_tsum auxStep8, tsum_congr fun b => auxStep11 _ _ (auxStep6 b),
      tsum_congr fun a => auxStep11 _ _ (auxStep7 a)]
    exact aux4705_univEqMixedEmbedding_2 μ S (fun a p => (G a p).im)
      (fun a => Complex.continuous_im.comp_aestronglyMeasurable (hG a))
      (by intro ε a ha p; simp only [hinv ε a ha p])
      (ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun a => lintegral_mono fun p =>
        enorm_le_iff_norm_le.2 (Complex.abs_im_le_norm _)))

end Completion

end Goldbach.Dedekind
end FileZeroUnitCone

section FileZeroMellin
/-!
Copyright 2026 Levent Alpöge (original formal source).
Copyright 2026 Andrew V. Sutherland (readable edition).
SPDX-License-Identifier: Apache-2.0

# 逐位 Mellin 积分与对数坐标

实位和复位分别积分，计算单位对数格与径向坐标的雅可比。

移植自 Alpöge、匿名合作者与 Claude 的 project-zeros，按声明依赖提取。
题源、原符号和行号见 zeros/complete_map.tsv，署名与许可见 zeros/NOTICE、zeros/LICENSE。
-/

/- P.M94325 · 1 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- 指数换元得到单个无穷位的 Gamma 积分。 -/
theorem mellin_onePlace (c : ℝ) (hc : 0 < c) (β : ℂ) (hβ : 0 < β.re) :
    Integrable (fun x : ℝ ↦ ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x)) ∧
    ∫ x : ℝ, ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x) = (c : ℂ) ^ (-β) * Gamma β := by
  set g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (β - 1) * exp (-((c : ℂ) * t)) with hg
  have auxStep1 : ∀ x : ℝ, Real.exp x • g (Real.exp x) =
      ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x) := by
    intro x
    have auxStep2 : ((Real.exp x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
    simp only [hg, Complex.real_smul]
    rw [Complex.cpow_def_of_ne_zero auxStep2, ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
    push_cast
    rw [mul_left_comm, ← mul_assoc, ← Complex.exp_add, mul_comm, mul_comm (x : ℂ)]
    congr 2
    ring
  have auxStep3 : ∫ t in Set.Ioi (0 : ℝ), g t = (c : ℂ) ^ (-β) * Gamma β := by
    rw [hg, Complex.integral_cpow_mul_exp_neg_mul_Ioi hβ hc]
    congr 1
    rw [Complex.cpow_neg, one_div, Complex.inv_cpow]
    rw [Complex.arg_ofReal_of_nonneg hc.le]
    exact Real.pi_ne_zero.symm
  have hint : IntegrableOn g (Set.Ioi 0) := by
    by_contra h
    rw [MeasureTheory.integral_undef h] at auxStep3
    have h1 : (c : ℂ) ^ (-β) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hc.ne'))
    exact mul_ne_zero h1 (Complex.Gamma_ne_zero_of_re_pos hβ) auxStep3.symm
  have auxStep4 : (fun x : ℝ ↦ ((Real.exp (-(c * Real.exp x)) : ℝ) : ℂ) * exp (β * x)) =
      fun x ↦ Real.exp x • g (Real.exp x) := funext fun x ↦ (auxStep1 x).symm
  refine ⟨?_, ?_⟩
  · rw [auxStep4]
    exact (integrable_comp_exp g).mpr hint
  · rw [auxStep4, integral_comp_exp g, auxStep3]

end Completion

end Goldbach.Dedekind

/- P.M79140 · 10 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma aux4553_powEqExp_9 {x : ℝ} (hx : 0 < x) (z : ℂ) :
    ((x : ℝ) : ℂ) ^ z = exp ((Real.log x : ℂ) * z) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← ofReal_log hx.le]

open scoped Classical in
private noncomputable def aux4554_multIsReal (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (v : InfinitePlace K) : ℂ :=
  (v.mult : ℂ) * s / 2 +
    (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)

omit [NumberField K] in
private lemma aux4555_valuePos_222 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (v : InfinitePlace K) : 0 < (aux4554_multIsReal A s v).re := by
  have hm : (0 : ℝ) < v.mult := by exact_mod_cast mult_pos
  unfold aux4554_multIsReal
  split_ifs <;> simp <;> positivity

private lemma aux4556_embeddingOfIsRealIdentity_3 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (x : InfinitePlace K → ℝ) :
    mellinKernel A s a x = ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
      ∏ v, (((Real.exp (-((Real.pi * v.mult * v a ^ 2) * Real.exp (x v))) : ℝ) : ℂ) *
        exp (aux4554_multIsReal A s v * (x v : ℂ))) := by
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← ofReal_prod, ← Real.exp_sum, mellinKernel,
    mul_assoc]
  congr 4
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

open scoped Classical in
private lemma aux4557_isRealEqSum (A : Finset {v : InfinitePlace K // v.IsReal}) (f : InfinitePlace K → ℂ) :
    ∑ v, (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then f v else 0) =
      ∑ w ∈ A, f w.1 := by
  rw [← Finset.sum_filter, show ∑ w ∈ A, f w.1 = ∑ v ∈ A.map (Function.Embedding.subtype _), f v
    from (Finset.sum_map A (Function.Embedding.subtype _) f).symm]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨h, hA⟩
    exact ⟨_, hA, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩

private lemma aux4558_expIdentity_280 {e : ℝ} (he : e ≠ 0) :
    ((e : ℝ) : ℂ) * exp (-((Real.log |e| : ℝ) : ℂ)) = realSign e := by
  rw [← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log (abs_pos.2 he), ← ofReal_mul]
  unfold realSign
  split_ifs with h
  · rw [abs_of_pos h, mul_inv_cancel₀ he, ofReal_one]
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) he)]
    field_simp
    push_cast
    ring

private lemma aux4559_logEqInfinitePlace_5 (a : K) (ha : a ≠ 0) :
    Real.log (|Algebra.norm ℚ a| : ℝ) = ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v a) := by
  rw [← Rat.cast_abs, ← prod_eq_abs_norm, Real.log_prod]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Real.log_pow]
  · intro v _
    exact pow_ne_zero _ ((pos_iff (w := v)).2 ha).ne'

open scoped Classical in
private lemma aux4560_embeddingOfIsRealEqNorm (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (ha : a ≠ 0) :
    ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
      exp (∑ v, -(2 * (Real.log (v a) : ℂ) * aux4554_multIsReal A s v)) =
      signWeight A a * ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  have hN : (0 : ℝ) < (|Algebra.norm ℚ a| : ℝ) := by
    rw [← Rat.cast_abs, ← prod_eq_abs_norm]
    exact Finset.prod_pos fun v _ ↦ pow_pos ((pos_iff (w := v)).2 ha) _
  have hsum : ∑ v, -(2 * (Real.log (v a) : ℂ) * aux4554_multIsReal A s v) =
      ((Real.log (|Algebra.norm ℚ a| : ℝ) : ℝ) : ℂ) * (-s) +
        ∑ w ∈ A, -((Real.log |embedding_of_isReal w.2 a| : ℝ) : ℂ) := by
    rw [aux4559_logEqInfinitePlace_5 a ha]
    simp only [aux4554_multIsReal, mul_add, neg_add, Finset.sum_add_distrib]
    congr 1
    · push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    · have : ∀ v : InfinitePlace K, -(2 * (Real.log (v a) : ℂ) *
          (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) =
          (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A
            then -((Real.log (v a) : ℝ) : ℂ) else 0) := by
        intro v
        split_ifs <;> ring
      simp_rw [this]
      rw [aux4557_isRealEqSum A (fun v ↦ -((Real.log (v a) : ℝ) : ℂ))]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
  rw [hsum, exp_add, aux4553_powEqExp_9 hN, exp_sum, mul_comm (exp _), ← mul_assoc,
    ofReal_prod, ← Finset.prod_mul_distrib]
  congr 1
  unfold signWeight
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  apply aux4558_expIdentity_280
  rw [← norm_ne_zero_iff, norm_embedding_of_isReal]
  exact ((pos_iff (w := w.1)).2 ha).ne'

open scoped Classical in
private lemma aux4561_infinitePlaceEqNrComplexPlaces (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) :
    ∏ v : InfinitePlace K, (((Real.pi * v.mult : ℝ) : ℂ) ^ (-aux4554_multIsReal A s v) * Gamma (aux4554_multIsReal A s v)) =
      (2 : ℂ)⁻¹ ^ nrComplexPlaces K * archGamma A s := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace K ↦ v.IsReal)]
  have hR : ∀ w : {v : InfinitePlace K // v.IsReal},
      ((Real.pi * w.1.mult : ℝ) : ℂ) ^ (-aux4554_multIsReal A s w.1) * Gamma (aux4554_multIsReal A s w.1) =
        if w ∈ A then Gammaℝ (s + 1) else Gammaℝ s := by
    intro w
    have hex : (∃ h : w.1.IsReal, (⟨w.1, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A) ↔ w ∈ A :=
      ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨w.2, h⟩⟩
    simp only [aux4554_multIsReal, mult_isReal, hex]
    split_ifs
    · rw [Gammaℝ_def]; push_cast; ring_nf
    · rw [Gammaℝ_def]; push_cast; ring_nf
  have hC : ∀ w : {v : InfinitePlace K // ¬ v.IsReal},
      ((Real.pi * w.1.mult : ℝ) : ℂ) ^ (-aux4554_multIsReal A s w.1) * Gamma (aux4554_multIsReal A s w.1) =
        Gammaℂ s / 2 := by
    intro w
    have hex : ¬ ∃ h : w.1.IsReal, (⟨w.1, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A :=
      fun ⟨h, _⟩ ↦ w.2 h
    have hm : w.1.mult = 2 := (not_isReal_iff_isComplex.1 w.2).mult_eq_two
    simp only [aux4554_multIsReal, hm, hex, ite_false]
    rw [Gammaℂ_def]; push_cast; ring_nf
  simp_rw [hR, hC]
  have h1 : (Finset.univ.filter (fun w : {v : InfinitePlace K // v.IsReal} ↦ w ∈ A)) = A := by
    ext; simp
  have h2 : (Finset.univ.filter (fun w : {v : InfinitePlace K // v.IsReal} ↦ ¬ w ∈ A)).card =
      nrRealPlaces K - A.card := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun w : {v : InfinitePlace K // v.IsReal} ↦ w ∈ A)
    rw [h1, Finset.card_univ] at this
    unfold nrRealPlaces
    omega
  have h3 : Fintype.card {v : InfinitePlace K // ¬ v.IsReal} = nrComplexPlaces K :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_isReal_iff_isComplex)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.prod_const, h1, h2,
    Finset.card_univ, h3, archGamma, div_eq_mul_inv, mul_pow]
  ring

/-- 逐位积分给出 Gamma 乘积、符号和范数幂。 -/
theorem mellin_allPlaces (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (hs : 0 < s.re)
    (a : K) (ha : a ≠ 0) :
    Integrable (mellinKernel A s a) ∧
    ∫ x, mellinKernel A s a x = (2 : ℂ)⁻¹ ^ nrComplexPlaces K * archGamma A s * signWeight A a *
      ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  have hva : ∀ v : InfinitePlace K, 0 < v a := fun v ↦ (pos_iff (w := v)).2 ha
  have hc : ∀ v : InfinitePlace K, 0 < Real.pi * v.mult * v a ^ 2 := fun v ↦ by
    have : (0 : ℝ) < v.mult := by exact_mod_cast mult_pos
    have := hva v
    positivity
  have hf := fun v : InfinitePlace K ↦
    mellin_onePlace _ (hc v) (aux4554_multIsReal A s v) (aux4555_valuePos_222 A s hs v)
  have hk : mellinKernel A s a = fun x ↦ ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
      ∏ v, (fun v (ξ : ℝ) ↦ ((Real.exp (-((Real.pi * v.mult * v a ^ 2) * Real.exp ξ)) : ℝ) : ℂ) *
        exp (aux4554_multIsReal A s v * (ξ : ℂ))) v (x v) :=
    funext (aux4556_embeddingOfIsRealIdentity_3 A s a)
  rw [hk]
  refine ⟨(Integrable.fintype_prod (fun v ↦ (hf v).1)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (E := fun _ : InfinitePlace K ↦ ℝ)
    (fun v (ξ : ℝ) ↦ ((Real.exp (-((Real.pi * v.mult * v a ^ 2) * Real.exp ξ)) : ℝ) : ℂ) *
        exp (aux4554_multIsReal A s v * (ξ : ℂ)))]
  simp_rw [fun v ↦ (hf v).2]
  have hsplit : ∀ v : InfinitePlace K,
      ((Real.pi * v.mult * v a ^ 2 : ℝ) : ℂ) ^ (-aux4554_multIsReal A s v) * Gamma (aux4554_multIsReal A s v) =
        (((Real.pi * v.mult : ℝ) : ℂ) ^ (-aux4554_multIsReal A s v) * Gamma (aux4554_multIsReal A s v)) *
          exp (-(2 * (Real.log (v a) : ℂ) * aux4554_multIsReal A s v)) := by
    intro v
    have h1 : (0 : ℝ) < Real.pi * v.mult := by
      have : (0 : ℝ) < v.mult := by exact_mod_cast mult_pos
      positivity
    rw [aux4553_powEqExp_9 (hc v), aux4553_powEqExp_9 h1,
      Real.log_mul h1.ne' (pow_ne_zero _ (hva v).ne'), Real.log_pow]
    push_cast
    rw [mul_right_comm _ (Gamma _), ← exp_add]
    ring_nf
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, aux4561_infinitePlaceEqNrComplexPlaces, ← exp_sum, mul_left_comm, aux4560_embeddingOfIsRealEqNorm A s a ha]
  ring

end Completion

end Goldbach.Dedekind

/- P.M42287 · 23 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical Matrix

private noncomputable def aux4565_infinitePlaceInProof_38 (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun v ↦ if v = w₀ then 1 else 2 / (v.mult : ℝ)

private noncomputable def aux4566_infinitePlaceInProof_34 (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 0 else (u.mult : ℝ) / ((w₀ : InfinitePlace K).mult : ℝ)

private noncomputable def aux4567_toAffinePoint_6 (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 1 else 0

private noncomputable def aux4568_matrixInfinitePlace (K : Type*) [Field K] [NumberField K] :
    Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
  (1 + Matrix.replicateCol Unit (fun u ↦ 1 - aux4567_toAffinePoint_6 K u) *
      Matrix.replicateRow Unit (fun u ↦ aux4567_toAffinePoint_6 K u + aux4566_infinitePlaceInProof_34 K u)) *
    ((1 + Matrix.replicateCol Unit (fun u ↦ -aux4567_toAffinePoint_6 K u) * Matrix.replicateRow Unit (aux4566_infinitePlaceInProof_34 K)) *
      Matrix.diagonal (aux4565_infinitePlaceInProof_38 K))

private theorem aux4569_matrixEqAdd_33 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u r x : ι → ℝ) :
    (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit r) *ᵥ x =
      fun i ↦ x i + u i * (r ⬝ᵥ x) := by
  funext i
  simp [Matrix.add_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Finset.mul_sum, mul_assoc, add_mul, Finset.sum_add_distrib, Matrix.one_apply]

private theorem aux4570_infinitePlaceIdentity_28 (x : InfinitePlace K → ℝ) :
    aux4566_infinitePlaceInProof_34 K ⬝ᵥ (fun u ↦ aux4565_infinitePlaceInProof_38 K u * x u) =
      2 / ((w₀ : InfinitePlace K).mult : ℝ) * ∑ w : {w : InfinitePlace K // w ≠ w₀}, x w := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.mul_sum]
  simp only [aux4566_infinitePlaceInProof_34, aux4565_infinitePlaceInProof_38, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [w.2, ↓reduceIte]
  have h1 : ((w : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have h2 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  field_simp

private theorem aux4571_infinitePlaceEqZero_13 : aux4566_infinitePlaceInProof_34 K ⬝ᵥ aux4567_toAffinePoint_6 K = 0 := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  simp only [aux4566_infinitePlaceInProof_34, aux4567_toAffinePoint_6, ↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_eq_zero fun w _ ↦ by simp only [w.2, ↓reduceIte, mul_zero]

private theorem aux4572_dotProductSumEqAddSumSubtypeNeEq (y : InfinitePlace K → ℝ) : aux4567_toAffinePoint_6 K ⬝ᵥ y = y w₀ := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  simp only [aux4567_toAffinePoint_6, ↓reduceIte, one_mul]
  rw [Finset.sum_eq_zero fun w _ ↦ by simp only [w.2, ↓reduceIte, zero_mul], add_zero]

private theorem aux4573_addIdentity_1271 (x : InfinitePlace K → ℝ) (v : InfinitePlace K) :
    (aux4568_matrixInfinitePlace K *ᵥ x) v = x w₀ + logScale (fun w ↦ x w.1) v := by
  have auxStep1 : Matrix.diagonal (aux4565_infinitePlaceInProof_38 K) *ᵥ x = fun u ↦ aux4565_infinitePlaceInProof_38 K u * x u :=
    funext fun u ↦ Matrix.mulVec_diagonal _ _ _
  rw [aux4568_matrixInfinitePlace, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, auxStep1,
    aux4569_matrixEqAdd_33, aux4569_matrixEqAdd_33]
  have hb : (fun i ↦ aux4565_infinitePlaceInProof_38 K i * x i + -aux4567_toAffinePoint_6 K i * (aux4566_infinitePlaceInProof_34 K ⬝ᵥ fun u ↦ aux4565_infinitePlaceInProof_38 K u * x u)) =
      (fun u ↦ aux4565_infinitePlaceInProof_38 K u * x u) + (-(aux4566_infinitePlaceInProof_34 K ⬝ᵥ fun u ↦ aux4565_infinitePlaceInProof_38 K u * x u)) • aux4567_toAffinePoint_6 K := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd : (fun u ↦ aux4567_toAffinePoint_6 K u + aux4566_infinitePlaceInProof_34 K u) = aux4567_toAffinePoint_6 K + aux4566_infinitePlaceInProof_34 K := rfl
  rw [hb, hd, add_dotProduct, aux4572_dotProductSumEqAddSumSubtypeNeEq, dotProduct_add, dotProduct_smul, aux4571_infinitePlaceEqZero_13, aux4570_infinitePlaceIdentity_28 x]
  by_cases auxStep2 : v = w₀
  · subst auxStep2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aux4567_toAffinePoint_6, aux4565_infinitePlaceInProof_38, logScale, ↓reduceIte, ↓reduceDIte]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aux4567_toAffinePoint_6, aux4565_infinitePlaceInProof_38, logScale, auxStep2, ↓reduceIte,
      ↓reduceDIte]
    ring

private theorem aux4574_detEqFinrank : (aux4568_matrixInfinitePlace K).det =
    (Module.finrank ℚ K : ℝ) * 2 ^ rank K / 2 ^ nrComplexPlaces K := by
  have hm0 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have hn : (Module.finrank ℚ K : ℝ) = ((w₀ : InfinitePlace K).mult : ℝ) +
      ∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← sum_mult_eq, Nat.cast_sum,
      Fintype.sum_eq_add_sum_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀]
  have hp : (2 : ℝ) ^ nrComplexPlaces K = ((w₀ : InfinitePlace K).mult : ℝ) *
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← Fintype.prod_eq_mul_prod_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀,
      prod_eq_prod_mul_prod]
    simp [nrComplexPlaces]
  have hcard : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K := by
    rw [rank, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hP : ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ mult_coe_ne_zero
  have h1 : (fun u ↦ aux4567_toAffinePoint_6 K u + aux4566_infinitePlaceInProof_34 K u) ⬝ᵥ (fun u ↦ 1 - aux4567_toAffinePoint_6 K u) =
      (∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ)) /
        ((w₀ : InfinitePlace K).mult : ℝ) := by
    rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.sum_div]
    simp only [aux4567_toAffinePoint_6, aux4566_infinitePlaceInProof_34, ↓reduceIte, sub_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [w.2, ↓reduceIte, zero_add, sub_zero, mul_one]
  have h2 : aux4566_infinitePlaceInProof_34 K ⬝ᵥ (fun u ↦ -aux4567_toAffinePoint_6 K u) = 0 := by
    rw [show (fun u ↦ -aux4567_toAffinePoint_6 K u) = -aux4567_toAffinePoint_6 K from rfl, dotProduct_neg, aux4571_infinitePlaceEqZero_13, neg_zero]
  have h3 : ∏ v, aux4565_infinitePlaceInProof_38 K v = 2 ^ rank K /
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (w₀ : InfinitePlace K)]
    have : ∀ w : {w : InfinitePlace K // w ≠ w₀}, aux4565_infinitePlaceInProof_38 K w = 2 / ((w : InfinitePlace K).mult : ℝ) :=
      fun w ↦ by simp only [aux4565_infinitePlaceInProof_38, w.2, ↓reduceIte]
    rw [Finset.prod_congr rfl fun w _ ↦ this w]
    simp only [aux4565_infinitePlaceInProof_38, ↓reduceIte, one_mul]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hcard]
  rw [aux4568_matrixInfinitePlace, Matrix.det_mul, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow,
    Matrix.det_one_add_replicateCol_mul_replicateRow, Matrix.det_diagonal, h1, h2, h3, hn, hp]
  field_simp
  ring

private theorem aux4575_detPos_6 : 0 < (aux4568_matrixInfinitePlace K).det := by
  have := Module.finrank_pos (R := ℚ) (M := K)
  rw [aux4574_detEqFinrank]
  positivity

private noncomputable def aux4576_logSpaceInfinitePlace (K : Type*) [Field K] [NumberField K] :
    (ℝ × logSpace K) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm.prodCongr
    (MeasurableEquiv.refl (logSpace K))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ) (· = w₀)).symm

private theorem aux4577_measurePreservingVolume : MeasurePreserving (aux4576_logSpaceInfinitePlace K) volume volume := by
  have h1 : MeasurePreserving
      (Prod.map ⇑(MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm id)
      (volume : Measure (ℝ × logSpace K))
      ((Measure.pi fun _ : {w : InfinitePlace K // w = w₀} ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {w : InfinitePlace K // w ≠ w₀} ↦ (volume : Measure ℝ))) := by
    rw [Measure.volume_eq_prod, ← volume_pi, ← volume_pi]
    exact (volume_preserving_funUnique _ ℝ).symm.prod (MeasurePreserving.id volume)
  have h2 := (measurePreserving_piEquivPiSubtypeProd
    (fun _ : InfinitePlace K ↦ (volume : Measure ℝ)) (· = w₀)).symm
  refine h2.comp ?_
  convert h1
  funext p
  rfl

private theorem aux4578_logSpaceEq (p : ℝ × logSpace K) : aux4576_logSpaceInfinitePlace K p w₀ = p.1 := by
  simp [aux4576_logSpaceInfinitePlace]
  rfl

private theorem aux4579_infinitePlaceIdentity_19 (p : ℝ × logSpace K) :
    (fun w : {w : InfinitePlace K // w ≠ w₀} ↦ aux4576_logSpaceInfinitePlace K p w.1) = p.2 := by
  funext w
  simp [aux4576_logSpaceInfinitePlace, w.2]
  rfl

private noncomputable def aux4580_infinitePlaceInProof_40 (K : Type*) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) →ₗ[ℝ] (InfinitePlace K → ℝ) :=
  Matrix.toLin' (aux4568_matrixInfinitePlace K)

private theorem aux4581_linearMapNeZero_3 : LinearMap.det (aux4580_infinitePlaceInProof_40 K) ≠ 0 := by
  rw [aux4580_infinitePlaceInProof_40, LinearMap.det_toLin']
  exact aux4575_detPos_6.ne'

private noncomputable def aux4582_infinitePlaceInProof_30 (K : Type*) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((aux4580_infinitePlaceInProof_40 K).equivOfDetNeZero aux4581_linearMapNeZero_3).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private theorem aux4583_infinitePlaceIdentity_20 (x : InfinitePlace K → ℝ) : aux4582_infinitePlaceInProof_30 K x = aux4568_matrixInfinitePlace K *ᵥ x := rfl

private theorem aux4584_pIdentity_15 (p : ℝ × logSpace K) :
    (fun v ↦ p.1 + logScale p.2 v) = aux4582_infinitePlaceInProof_30 K (aux4576_logSpaceInfinitePlace K p) := by
  funext v
  rw [aux4583_infinitePlaceIdentity_20, aux4573_addIdentity_1271, aux4578_logSpaceEq, aux4579_infinitePlaceIdentity_19]

private theorem aux4585_measureEqENNReal_3 : Measure.map (aux4582_infinitePlaceInProof_30 K) volume =
    ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) • volume := by
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (InfinitePlace K → ℝ)) (aux4581_linearMapNeZero_3 (K := K))
  have hpos := aux4575_detPos_6 (K := K)
  rw [show ⇑(aux4582_infinitePlaceInProof_30 K) = ⇑(aux4580_infinitePlaceInProof_40 K) from rfl, this, aux4580_infinitePlaceInProof_40, LinearMap.det_toLin',
    abs_of_pos (inv_pos.mpr hpos), aux4574_detEqFinrank, inv_div]

/-- 计算径向和单位对数坐标的换元常数。 -/
theorem integral_logCoordinates (h : (InfinitePlace K → ℝ) → ℂ) :
    ∫ p : ℝ × logSpace K, h (fun v ↦ p.1 + logScale p.2 v) =
      (((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K) : ℝ) : ℂ) * ∫ x, h x := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + logScale p.2 v)) =
      fun p ↦ h (aux4582_infinitePlaceInProof_30 K (aux4576_logSpaceInfinitePlace K p)) := funext fun p ↦ by rw [aux4584_pIdentity_15]
  rw [hf, aux4577_measurePreservingVolume.integral_comp' (fun x ↦ h (aux4582_infinitePlaceInProof_30 K x)),
    ← integral_map_equiv (aux4582_infinitePlaceInProof_30 K) h, aux4585_measureEqENNReal_3, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

/-- 该换元保持可积性。 -/
theorem integrable_logCoordinates (h : (InfinitePlace K → ℝ) → ℂ) :
    Integrable (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + logScale p.2 v)) ↔ Integrable h := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + logScale p.2 v)) =
      (h ∘ aux4582_infinitePlaceInProof_30 K) ∘ aux4576_logSpaceInfinitePlace K := funext fun p ↦ by rw [Function.comp_apply, Function.comp_apply, aux4584_pIdentity_15]
  have hc0 : ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hf, aux4577_measurePreservingVolume.integrable_comp_emb (aux4576_logSpaceInfinitePlace K).measurableEmbedding,
    ← integrable_map_equiv (aux4582_infinitePlaceInProof_30 K) h, aux4585_measureEqENNReal_3, integrable_smul_measure hc0 ENNReal.ofReal_ne_top]

end Completion

end Goldbach.Dedekind

/- P.M36828 · 8 项 -/
namespace Goldbach.Dedekind

namespace Completion

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical

private lemma aux4544_infinitePlaceEqSum (A : Finset {v : InfinitePlace K // v.IsReal})
    (x : InfinitePlace K → ℂ) :
    ∑ v : InfinitePlace K, (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A
      then (1 / 2 : ℂ) else 0) * x v = ∑ w ∈ A, x w.1 / 2 := by
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hf : Finset.univ.filter (fun v : InfinitePlace K ↦
      ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A) =
      A.map (Function.Embedding.subtype _) := by
    ext v
    simp
  rw [hf, Finset.sum_map]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Function.Embedding.coe_subtype]
  ring

set_option maxHeartbeats 600000 in
private lemma aux4545_expEqAdd_2 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (τ : ℝ) (y : logSpace K) :
    ((Real.exp τ : ℝ) : ℂ) * (((Real.exp τ : ℝ) : ℂ) ^ (mellinParameter K A s - 1) *
      (oddScale A y * thetaTerm A a (fun v ↦ Real.exp τ * placeScale y v))) =
      mellinKernel A s a (fun v ↦ τ + logScale y v) := by
  have auxStep1 : ((Real.exp τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos τ).ne'
  rw [cpow_def_of_ne_zero auxStep1, ← Complex.ofReal_log (Real.exp_pos τ).le, Real.log_exp]
  have hsum : ∑ v : InfinitePlace K, ((v.mult : ℂ) * s / 2 +
      (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) *
      ((τ + logScale y v : ℝ) : ℂ) =
      mellinParameter K A s * τ + ∑ w ∈ A, ((logScale y w.1 : ℝ) : ℂ) / 2 := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, aux4544_infinitePlaceEqSum]
    simp_rw [Complex.ofReal_add, add_div]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (logScale y v : ℂ)) =
        (Module.finrank ℚ K : ℂ) * s / 2 * τ := by
      have hm : ∑ v : InfinitePlace K, ((v.mult : ℝ) * logScale y v : ℝ) = 0 :=
        logScale_sum y
      have hm' : ∑ v : InfinitePlace K, (v.mult : ℂ) * (logScale y v : ℂ) = 0 := by
        exact_mod_cast congrArg (fun r : ℝ ↦ (r : ℂ)) hm
      have hn : ∑ v : InfinitePlace K, (v.mult : ℂ) = (Module.finrank ℚ K : ℂ) := by
        rw [← InfinitePlace.sum_mult_eq]
        push_cast
        rfl
      calc ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (logScale y v : ℂ))
          = (s / 2 * τ) * ∑ v : InfinitePlace K, (v.mult : ℂ) +
            s / 2 * ∑ v : InfinitePlace K, (v.mult : ℂ) * (logScale y v : ℂ) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            ring
        _ = _ := by rw [hn, hm']; ring
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    unfold mellinParameter
    ring
  unfold mellinKernel oddScale thetaTerm
  rw [hsum]
  push_cast
  simp_rw [← Complex.ofReal_exp]
  rw [← Complex.exp_sum, Complex.exp_add (mellinParameter K A s * τ), Complex.ofReal_exp]
  have hu : ∀ x, cexp (τ : ℂ) * ((placeScale y x : ℝ) : ℂ) = cexp ((τ : ℂ) + (logScale y x : ℂ)) := by
    intro x
    rw [placeScale, Complex.ofReal_exp, Complex.exp_add]
  simp_rw [hu]
  have he : cexp ((τ : ℂ) * (mellinParameter K A s - 1)) = cexp (mellinParameter K A s * τ) / cexp (τ : ℂ) := by
    rw [← Complex.exp_sub]
    ring_nf
  rw [he]
  field_simp

private noncomputable def aux4546_nNReal_4 (τ : ℝ) : NNReal := Real.toNNReal (Real.exp τ)

private lemma aux4547_measurableNNReal_2 : Measurable aux4546_nNReal_4 :=
  Real.measurable_exp.real_toNNReal

private lemma aux4548_volumeIdentity_16 :
    (volume.withDensity (fun τ ↦ (aux4546_nNReal_4 τ : ENNReal))).map Real.exp =
      (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  ext S hS
  rw [Measure.map_apply Real.measurable_exp hS, withDensity_apply _ (Real.measurable_exp hS),
    Measure.restrict_apply hS]
  have auxStep2 : S ∩ Set.Ioi 0 = Real.exp '' (Real.exp ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      exact ⟨Real.log x, by simpa [Real.exp_log (Set.mem_Ioi.mp hx0)] using hx,
        Real.exp_log (Set.mem_Ioi.mp hx0)⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨hτ, Real.exp_pos τ⟩
  rw [auxStep2, ← setLIntegral_one, lintegral_image_eq_lintegral_abs_deriv_mul
    (Real.measurable_exp hS) (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn]
  refine lintegral_congr fun x => ?_
  simp [aux4546_nNReal_4, abs_of_pos (Real.exp_pos x), ENNReal.ofReal]

private lemma aux4549_measurableEmbeddingExp : MeasurableEmbedding Real.exp :=
  MeasurableEmbedding.of_measurable_inverse Real.measurable_exp
    (by rw [Real.range_exp]; exact measurableSet_Ioi) Real.measurable_log
    (fun x ↦ Real.log_exp x)

private lemma aux4550_volumeIdentity_10 :
    ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod (volume : Measure (logSpace K)) =
      (((volume : Measure ℝ).prod (volume : Measure (logSpace K))).withDensity
        (fun p ↦ (aux4546_nNReal_4 p.1 : ENNReal))).map (Prod.map Real.exp id) := by
  rw [← aux4548_volumeIdentity_16, ← prod_withDensity_left (aux4547_measurableNNReal_2.coe_nnreal_ennreal : Measurable
    (fun τ ↦ (aux4546_nNReal_4 τ : ENNReal))), ← Measure.map_prod_map _ _ Real.measurable_exp measurable_id,
    Measure.map_id]

/-- 合并换元和逐位积分。 -/
theorem integral_mellinKernel (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    Integrable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ (mellinParameter K A s - 1) *
        (oddScale A p.2 * thetaTerm A a (fun v ↦ p.1 * placeScale p.2 v)))
      ((volume.restrict (Set.Ioi 0)).prod volume) ∧
    ∫ p : ℝ × logSpace K, (p.1 : ℂ) ^ (mellinParameter K A s - 1) *
        (oddScale A p.2 * thetaTerm A a (fun v ↦ p.1 * placeScale p.2 v))
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archGamma A s * signWeight A a *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  obtain ⟨hint, auxStep3⟩ := mellin_allPlaces A s hs a ha
  have hmeas : Measurable (fun p : ℝ × logSpace K ↦ aux4546_nNReal_4 p.1) :=
    aux4547_measurableNNReal_2.comp measurable_fst
  have hΦ : MeasurableEmbedding (Prod.map Real.exp (id : logSpace K → logSpace K)) :=
    aux4549_measurableEmbeddingExp.prodMap MeasurableEmbedding.id
  have key : ∀ p : ℝ × logSpace K, aux4546_nNReal_4 p.1 • (((Real.exp p.1 : ℝ) : ℂ) ^
      (mellinParameter K A s - 1) * (oddScale A p.2 * thetaTerm A a
        (fun v ↦ Real.exp p.1 * placeScale p.2 v))) =
      mellinKernel A s a (fun v ↦ p.1 + logScale p.2 v) := by
    intro p
    rw [NNReal.smul_def, Complex.real_smul, aux4546_nNReal_4, Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact aux4545_expEqAdd_2 A s a p.1 p.2
  rw [aux4550_volumeIdentity_10]
  constructor
  · rw [hΦ.integrable_map_iff, integrable_withDensity_iff_integrable_smul hmeas]
    refine ((integrable_logCoordinates _).mpr hint).congr ?_
    exact Filter.Eventually.of_forall fun p ↦ (key p).symm
  · rw [hΦ.integral_map, integral_withDensity_eq_integral_smul hmeas]
    have hc : ∫ p : ℝ × logSpace K, aux4546_nNReal_4 p.1 • (fun q : ℝ × logSpace K ↦ (q.1 : ℂ) ^
        (mellinParameter K A s - 1) * (oddScale A q.2 * thetaTerm A a
          (fun v ↦ q.1 * placeScale q.2 v))) (Prod.map Real.exp id p)
          ∂((volume : Measure ℝ).prod (volume : Measure (logSpace K))) =
        ∫ p : ℝ × logSpace K, mellinKernel A s a (fun v ↦ p.1 + logScale p.2 v) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ key p)
    rw [hc, integral_logCoordinates, auxStep3]
    push_cast
    rw [inv_pow]
    field_simp

end Completion

end Goldbach.Dedekind
end FileZeroMellin
