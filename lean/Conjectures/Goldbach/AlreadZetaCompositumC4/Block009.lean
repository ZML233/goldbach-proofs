import Conjectures.Goldbach.AlreadZetaCompositumC4.Block008
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block006
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block007
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

section FileTriangleNatural
/-!
# 有限删点的所有次幂

删去一个有理素位不是删去一个指标。对每个删去的位先按全部幂次求绝对和，
再在有限集合上求和。三角权至多为 T，故仍然只损失线性项。
-/

noncomputable section
namespace Goldbach.Triangle

open NumberField ArtinLSeries
open ArtinLSeries.GalIsDedekindDomainTheory.NatCastLogHasDerivAtTsumOfIsTheory
open Goldbach.Quotient.Window Goldbach.Quotient Goldbach.Compositum.Continuation
open scoped Classical

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

theorem mean_abs (f : Gal(E/ℚ) → ℝ) (i : PrimeIndex) :
    |Goldbach.Triangle.localMean f i| ≤ ∑ g, |f g| := by
  have h := normLeC_10 (fun g => (f g : ℂ)) i.1 (i.2+1)
  rw [← mean_cast] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

theorem coeff_abs (f : Gal(E/ℚ) → ℝ) (γ : ℝ) (i : PrimeIndex) :
    |coeff f γ i| ≤ (logNorm i.1 * ∑ g, |f g|) * Real.exp (-length i/2) := by
  have hp := log_two_pos.le.trans (log_min i.1)
  have he : |oscillation γ (length i)| ≤ Real.exp (-length i/2) := by
    unfold oscillation
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  unfold coeff
  rw [abs_mul, abs_of_nonneg hp, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mean_abs f i) he (abs_nonneg _)
    (Finset.sum_nonneg fun g _ => abs_nonneg _)) hp

/-- 对给定素位，幂次方向有公比严格小于一的几何衰减。 -/
theorem local_cost (f : Gal(E/ℚ) → ℝ) (γ : ℝ) (v : Place) :
    Summable fun j : ℕ => |coeff f γ (v,j)| := by
  let q := Real.exp (-logNorm v/2)
  have hp := log_two_pos.trans_le (log_min v)
  have hq : 0 < q := Real.exp_pos _
  have hl : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let A := logNorm v * ∑ g, |f g|
  have geom := (summable_geometric_of_lt_one hq.le hl).mul_left (A*q)
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) geom
  refine (coeff_abs f γ (v,j)).trans ?_
  change A * Real.exp (-(((j:ℝ)+1)*logNorm v)/2) ≤ A*q*q^j
  rw [mul_assoc A q (q^j)]
  unfold q
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact le_of_eq (congrArg (fun u : ℝ => A * Real.exp u) (by ring))

def badCost (f : Gal(E/ℚ) → ℝ) (γ : ℝ) (B : Finset Place) (i : PrimeIndex) : ℝ :=
  if i.1 ∈ B then |coeff f γ i| else 0

theorem bad_nonneg (f : Gal(E/ℚ) → ℝ) (γ : ℝ) (B : Finset Place) (i : PrimeIndex) :
    0 ≤ badCost f γ B i := by
  unfold badCost
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem bad_summable (f : Gal(E/ℚ) → ℝ) (γ : ℝ) (B : Finset Place) :
    Summable (badCost f γ B) := by
  apply (summable_prod_of_nonneg (bad_nonneg f γ B)).mpr
  constructor
  · intro v
    by_cases h : v ∈ B
    · simpa only [badCost, ite_eq_left h] using (local_cost f γ v)
    · simp [badCost, h]
  · apply summable_of_ne_finset_zero (s := B)
    intro v hv
    simp [badCost, hv]

def cleanSum (f : Gal(E/ℚ) → ℝ) (γ T : ℝ) (B : Finset Place) : ℝ :=
  ∑ i ∈ (finite_length T).toFinset with i.1 ∉ B, coeff f γ i * (T-length i)

/-- 恢复被删去各素位的全部次幂。 -/
theorem restore (f : Gal(E/ℚ) → ℝ) (γ : ℝ) (B : Finset Place)
    (T : ℝ) (ht : 0 ≤ T) :
    shortSum f γ T ≤ cleanSum f γ T B + (∑' i, badCost f γ B i)*T := by
  let F := (finite_length T).toFinset
  have h := mul_le_mul_of_nonneg_right
    ((bad_summable f γ B).sum_le_tsum F (fun i _ => bad_nonneg _ _ _ i)) ht
  refine le_trans ?_ (add_le_add (le_refl _) h)
  unfold shortSum cleanSum
  rw [Finset.sum_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : length i ≤ T := (Set.Finite.mem_toFinset _).mp hi
  by_cases hmem : i.1 ∈ B
  · rw [ite_eq_right (not_not.mpr hmem), zero_add, badCost, ite_eq_left hmem]
    exact mul_le_mul (le_abs_self _) (sub_le_self _ (length_nonneg i))
      (sub_nonneg.mpr hi') (abs_nonneg _)
  · simp only [ite_eq_left hmem, badCost, ite_eq_right hmem, zero_mul, add_zero, le_refl]

/-- 删点集合允许随向量、域及频率变化，但必须固定于窗口长度。 -/
def CleanTest (f : Gal(E/ℚ) → ℝ) : Prop :=
  ∀ γ : ℝ, ∃ (B : Finset Place) (C : ℝ), ∀ T : ℝ, Real.log 2 ≤ T →
    cleanSum f γ T B ≤ C*(1+T)

theorem real_of_clean {f : Gal(E/ℚ) → ℝ} (test : CleanTest f) : RealTest f := by
  intro γ
  obtain ⟨B,C,hC⟩ := test γ
  let M := ∑' i, badCost f γ B i
  refine ⟨C+M, fun T ht => ?_⟩
  have hm : 0 ≤ M := tsum_nonneg (bad_nonneg f γ B)
  have h := restore f γ B T (log_two_pos.le.trans ht)
  refine h.trans ((add_le_add (hC T ht) (le_refl (M*T))).trans ?_)
  linarith

def CleanEven : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [IsTotallyComplex F],
    Even (Fintype.card Gal(F/ℚ)) →
    ∀ (a : Gal(F/ℚ) → ℝ), ∑ g, a g = 0 → CleanTest (Arithmetic.realCorr a)

theorem clean_joint (supply : Supply) (test : CleanEven) :
    continuationStatement ∧ compositumStatement ∧
      ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        EntireDivides (dedekindZeta k) (dedekindZeta K) := by
  apply real_joint supply
  intro F _ _ _ _ he a ha
  exact real_of_clean (test F he a ha)

end Goldbach.Triangle
end

/-!
# 从整数素数幂上的判别式外 Frobenius 权到四域与整商

由有理数的素理想与素数的一一对应精确换元。需要等式，因为余弦项可正可负。
幂指数从一开始，所有幂都由同一个素位的计算得到。
-/

noncomputable section
namespace Goldbach.Triangle
open NumberField IsDedekindDomain ArtinLSeries
open Goldbach.Quotient.Window Goldbach.Quotient Goldbach.Compositum.Continuation
open scoped Classical

theorem size_onto {p : ℕ} (hp : p.Prime) : ∃ v : Place, size v = p := by
  have hn : (p : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hprime : Prime (p : 𝓞 ℚ) := by
    rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv, map_natCast]
    exact Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  let v : Place :=
    ⟨Ideal.span {(p : 𝓞 ℚ)}, (Ideal.span_singleton_prime hn).mpr hprime,
     mt Ideal.span_singleton_eq_bot.mp hn⟩
  refine ⟨v, ?_⟩
  change Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p
  rw [Rational.absNorm_span_rat, map_natCast, Int.natAbs_natCast]

def indexNat (i : PrimeIndex) := (size i.1,i.2+1)

theorem index_inj : Function.Injective indexNat := by
  intro i j he
  have ha : size i.1 = size j.1 := congrArg Prod.fst he
  have hb : i.2+1 = j.2+1 := congrArg Prod.snd he
  exact Prod.ext (size_injective ha) (Nat.succ.inj hb)

def distance (q : ℕ × ℕ) := (q.2 : ℝ) * Real.log q.1

theorem distance_eq (i : PrimeIndex) : distance (indexNat i) = length i := by
  simp only [distance, indexNat, Nat.cast_add, Nat.cast_one, length, size]

def small (K : ℕ) : Finset Place :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 ℚ) K).preimage
    HeightOneSpectrum.asIdeal_injective.injOn).toFinset

theorem outside (K : ℕ) (v : Place) : v ∉ small K ↔ K < size v := by
  simp only [small, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_setOf_eq, not_le, size]

def powers (K : ℕ) (T : ℝ) : Finset (ℕ × ℕ) :=
  (((finite_length T).toFinset).filter (fun i => i.1 ∉ small K)).image indexNat

theorem mem_powers {K : ℕ} {T : ℝ} {q : ℕ × ℕ} :
    q ∈ powers K T ↔ q.1.Prime ∧ K < q.1 ∧ 1 ≤ q.2 ∧ distance q ≤ T := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
    rw [distance_eq]
    exact ⟨size_prime _, (outside _ _).mp h2, Nat.succ_pos _, (Set.Finite.mem_toFinset _).mp h1⟩
  · rintro ⟨hp,hK,hj,hd⟩
    obtain ⟨v,hv⟩ := size_onto hp
    let i : PrimeIndex := (v,q.2-1)
    have he : indexNat i = q := Prod.ext hv (Nat.sub_add_cancel hj)
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨?_,?_⟩,he⟩
    · apply (Set.Finite.mem_toFinset _).mpr
      change length i ≤ T
      rw [← distance_eq, he]
      exact hd
    · exact (outside _ _).mpr (show K < size v by rwa [hv])

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- 有限多处不分离素位同分歧素数一起删去。 -/
def threshold (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] :=
  max (discr F).natAbs ((finite_not_separates F).toFinset.sup size)

theorem share_mean (f : Gal(E/ℚ) → ℝ) {i : PrimeIndex} (hi : threshold E < size i.1) :
    Goldbach.Triangle.localMean f i = ∑ g, primeShare E g (size i.1) * f (g^(i.2+1)) := by
  have hs : separates E i.1 := by
    by_contra hn
    have hin : i.1 ∈ (finite_not_separates E).toFinset := (Set.Finite.mem_toFinset _).mpr hn
    exact hi.not_ge ((Finset.le_sup (f := size) hin).trans (le_max_right _ _))
  have hd : ¬ (size i.1 : ℤ) ∣ discr E := by
    intro h
    have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero E)) (Int.natCast_dvd.mp h)
    exact hi.not_ge (hh.trans (le_max_left _ _))
  rw [← localMean_share hs hd]
  apply Complex.ofReal_injective
  rw [mean_cast, ← localMean_cast]
  exact local_power _ hs _

def arithmetic (f : Gal(E/ℚ) → ℝ) (γ T : ℝ) (K : ℕ) : ℝ :=
  ∑ q ∈ powers K T,
    Real.log q.1 * ((∑ g, primeShare E g q.1 * f (g^q.2)) * oscillation γ (distance q)) *
      (T-distance q)

theorem clean_eq (f : Gal(E/ℚ) → ℝ) (γ T : ℝ) {K : ℕ} (hK : threshold E ≤ K) :
    cleanSum f γ T (small K) = arithmetic f γ T K := by
  unfold cleanSum arithmetic powers
  rw [Finset.sum_image index_inj.injOn]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hb := (outside K i.1).mp (Finset.mem_filter.mp hi).2
  rw [distance_eq, coeff, share_mean f (hK.trans_lt hb)]
  rfl

/-- 只要求一个充分大的固定删点阈值，不能让它依赖窗口长度。 -/
def ArithmeticTest : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [IsTotallyComplex F]
    (a : Gal(F/ℚ) → ℝ), ∑ g, a g = 0 → ∀ γ : ℝ,
      ∃ (K : ℕ) (C : ℝ), threshold F ≤ K ∧ ∀ T : ℝ, Real.log 2 ≤ T →
        arithmetic (Arithmetic.realCorr a) γ T K ≤ C*(1+T)

theorem arithmetic_clean (h : ArithmeticTest) : CleanEven := by
  intro F _ _ _ _ _ a ha γ
  obtain ⟨K,C,hK,hC⟩ := h F a ha γ
  refine ⟨small K,C,fun T ht => ?_⟩
  rw [clean_eq _ _ _ hK]
  exact hC T ht

theorem arithmetic_joint (supply : Supply) (test : ArithmeticTest) :
    continuationStatement ∧ compositumStatement ∧
      ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        EntireDivides (dedekindZeta k) (dedekindZeta K) :=
  clean_joint supply (arithmetic_clean test)

end Goldbach.Triangle
end
end FileTriangleNatural

section FileTrianglePrice
/-!
# 实三角窗的两相位展开

给共同背景加零均值实向量的正弦和余弦扰动。左乘群元置换标签，
所以两个一次项都消失。把两个积分相加后，一次差角公式就给出三角窗。
此处不动用数域估计，任意有限群、任意公共背景和任意非负延迟均适用。
-/

noncomputable section
namespace Goldbach.Triangle.Phase
open MeasureTheory Set

variable {G : Type} [Group G] [Fintype G]

variable (W : ℝ → ℝ) {a : G → ℝ} (ha : ∑ g, a g = 0)
include ha

omit [Group G] in
theorem mass_perturb (R : ℝ → ℝ) (δ b T γ t : ℝ) :
    mass (perturb W a R δ b T γ) t = mass (common (G := G) W) t := by
  unfold mass
  congr 1
  funext y
  simp only [perturb, Finset.sum_add_distrib, ← Finset.mul_sum, ha, mul_zero, add_zero, common]

theorem main_perturb (R : ℝ → ℝ) (δ b T γ : ℝ) :
    main (perturb W a R δ b T γ) = main (common (G := G) W) := by
  unfold main
  rw [mass_perturb W ha, mass_perturb W ha]

/-- 不要求向量是类函数。 -/
theorem product (σ : G) (A B u v : ℝ) :
    (∑ g, (A + u*a g) * (B + v*a (σ*g))) =
      (∑ _g : G, A*B) + u*v*Arithmetic.realCorr a σ := by
  have hz : ∑ g, a (σ*g) = 0 := (Equiv.sum_comp (Equiv.mulLeft σ) a).trans ha
  calc
    _ = ∑ g, (A*B + A*v*a (σ*g) + B*u*a g + u*v*(a (σ*g)*a g)) := by
      exact Finset.sum_congr rfl fun g _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hz, ha, mul_zero,
        Arithmetic.realCorr, add_zero]

theorem pair_perturb (R : ℝ → ℝ) (δ b T γ : ℝ) (σ : G) (x y : ℝ) :
    pair (perturb W a R δ b T γ) σ x y =
      pair (common W) σ x y +
        δ^2 * Arithmetic.realCorr a σ * (wave R b T γ (y-x) * wave R b T γ y * Real.exp (-y)) := by
  unfold pair perturb common
  rw [product ha]
  ring

omit ha in
theorem phase (b T γ x y : ℝ) (hx : 0 ≤ x) :
    wave Real.cos b T γ (y-x) * wave Real.cos b T γ y * Real.exp (-y) +
    wave Real.sin b T γ (y-x) * wave Real.sin b T γ y * Real.exp (-y) =
      (Ico (b+x) (b+T)).indicator
        (fun _ => Real.exp (-x/2) * Real.cos (γ*x)) y := by
  by_cases h : y ∈ Ico (b+x) (b+T)
  · have hl := h.1
    have hr := h.2
    have h1 : b ≤ y-x ∧ y-x < b+T := ⟨by linarith, by linarith⟩
    have h2 : b ≤ y ∧ y < b+T := ⟨by linarith,hr⟩
    rw [indicator_of_mem h]
    simp only [wave, ite_eq_left h1, ite_eq_left h2]
    have he : Real.exp ((y-x)/2) * Real.exp (y/2) * Real.exp (-y) = Real.exp (-x/2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hc : Real.cos (γ*x) = Real.cos (γ*y)*Real.cos (γ*(y-x)) +
        Real.sin (γ*y)*Real.sin (γ*(y-x)) := by
      rw [← Real.cos_sub, show γ*y - γ*(y-x) = γ*x by ring]
    rw [← he, hc]
    ring
  · rw [indicator_of_notMem h]
    by_cases hl : b ≤ y-x ∧ y-x < b+T
    · have hr : ¬ (b ≤ y ∧ y < b+T) := by
        intro hy
        exact h ⟨by linarith [hl.1],hy.2⟩
      simp [wave, hr]
    · simp [wave, hl]

theorem point (δ b T γ : ℝ) (σ : G) (x y : ℝ) (hx : 0 ≤ x) :
    pair (perturb W a Real.cos δ b T γ) σ x y +
        pair (perturb W a Real.sin δ b T γ) σ x y - 2 * pair (common W) σ x y =
      (Ico (b+x) (b+T)).indicator
        (fun _ => δ^2 * Arithmetic.realCorr a σ * (Real.exp (-x/2) * Real.cos (γ*x))) y := by
  rw [pair_perturb W ha, pair_perturb W ha]
  have hd : (Ico (b+x) (b+T)).indicator
        (fun _ => δ^2 * Arithmetic.realCorr a σ * (Real.exp (-x/2) * Real.cos (γ*x))) y =
      δ^2 * Arithmetic.realCorr a σ * (Ico (b+x) (b+T)).indicator
        (fun _ => Real.exp (-x/2) * Real.cos (γ*x)) y := by
    by_cases hy : y ∈ Ico (b+x) (b+T) <;> simp [hy]
  rw [hd, ← phase b T γ x y hx]
  ring

/-- 延迟为 x 的项恰好得到权 max (T−x) 0。 -/
theorem combine {δ b T γ : ℝ}
    (hw : Good (common (G := G) W))
    (hc : Good (perturb W a Real.cos δ b T γ))
    (hs : Good (perturb W a Real.sin δ b T γ))
    (σ : G) (x : ℝ) (hx : 0 ≤ x) :
    paired (perturb W a Real.cos δ b T γ) σ x +
        paired (perturb W a Real.sin δ b T γ) σ x - 2 * paired (common W) σ x =
      δ^2 * Arithmetic.realCorr a σ * (Real.exp (-x/2) * Real.cos (γ*x)) * max (T-x) 0 := by
  unfold paired
  have hc' := hc σ x hx
  have hs' := hs σ x hx
  have hab : Integrable (fun y => pair (perturb W a Real.cos δ b T γ) σ x y +
      pair (perturb W a Real.sin δ b T γ) σ x y) := hc'.add hs'
  have htw : Integrable (fun y => 2 * pair (common W) σ x y) := (hw σ x hx).const_mul 2
  rw [← integral_add hc' hs', ← integral_const_mul, ← integral_sub hab htw]
  have he := funext fun y => point W ha δ b T γ σ x y hx
  rw [he, integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico,
    show b+T-(b+x) = T-x by ring, smul_eq_mul, mul_comm]

end Goldbach.Triangle.Phase
end

/-!
# 逐块非负测试和共同背景下界如何推出带符号三角和

两次加入扰动的测试都取上界。要扣除的公共背景单独取下界。
每个素数幂的贡献由同一个算术 Frobenius 类的幂积分给出。
-/

noncomputable section
namespace Goldbach.Triangle.Phase

open NumberField Goldbach.Quotient.Window Goldbach.Compositum.Continuation Goldbach.Quotient
open scoped Classical

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

abbrev Sample (E : Type) [Field E] [NumberField E] := (ℕ × ℕ) × Gal(E/ℚ)

def samples (E : Type) [Field E] [NumberField E] (K m : ℕ) : Finset (Sample E) :=
  (powers K (spanEnd m)) ×ˢ Finset.univ

def price (i : Sample E) : ℝ := Real.log i.1.1 * primeShare E i.2 i.1.1

def lag (i : Sample E) : ℝ := distance i.1

def rotate (i : Sample E) : Gal(E/ℚ) := i.2 ^ i.1.2

def cost (K m : ℕ) (U : Gal(E/ℚ) → ℝ → ℝ) : ℝ :=
  charge (samples E K m) price lag rotate U - main U

theorem sample_data {K m : ℕ} {i : Sample E} (hi : i ∈ samples E K m) :
    0 ≤ price i ∧ Real.log 2 ≤ lag i := by
  have h := (Finset.mem_product.mp hi).1
  obtain ⟨hp,_,hj,_⟩ := mem_powers.mp h
  have hl : Real.log 2 ≤ Real.log i.1.1 :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hn := log_two_pos.le.trans hl
  constructor
  · apply mul_nonneg hn
    unfold primeShare
    split <;> positivity
  · exact hl.trans (le_mul_of_one_le_left hn (by exact_mod_cast hj))

theorem distance_min {K : ℕ} {T : ℝ} {q : ℕ × ℕ} (hq : q ∈ powers K T) :
    Real.log 2 ≤ distance q := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
  rw [distance_eq]
  exact length_min _

/-- 把端点延长到完整的末块。多出来的幂次三角权等于零。 -/
theorem pad (f : Gal(E/ℚ) → ℝ) (γ T : ℝ) (K m : ℕ) (hT : T ≤ spanEnd m) :
    arithmetic f γ T K =
      ∑ q ∈ powers K (spanEnd m),
        Real.log q.1 * ((∑ g, primeShare E g q.1 * f (g^q.2)) * oscillation γ (distance q)) *
          max (T-distance q) 0 := by
  have hsub : powers K T ⊆ powers K (spanEnd m) := by
    intro q hq
    obtain ⟨hp,hk,hj,ht⟩ := mem_powers.mp hq
    exact mem_powers.mpr ⟨hp,hk,hj,ht.trans hT⟩
  have hz (q : ℕ × ℕ) (hq : q ∈ powers K (spanEnd m)) (he : q ∉ powers K T) :
      T < distance q := by
    obtain ⟨hp,hk,hj,_⟩ := mem_powers.mp hq
    exact lt_of_not_ge fun ht => he (mem_powers.mpr ⟨hp,hk,hj,ht⟩)
  rw [← Finset.sum_subset hsub (fun q hq he => by
    rw [max_eq_right (sub_nonpos.mpr (hz q hq he).le), mul_zero])]
  exact Finset.sum_congr rfl fun q hq => by
    rw [max_eq_left (sub_nonneg.mpr (mem_powers.mp hq).2.2.2)]

/-- 衡量两次扰动恰好得到算术三角和。 -/
theorem difference {W : ℝ → ℝ} {a : Gal(E/ℚ) → ℝ} (ha : ∑ g, a g = 0)
    {δ b T γ : ℝ} (K m : ℕ) (hT : T ≤ spanEnd m)
    (hw : Good (common (G := Gal(E/ℚ)) W))
    (hc : Good (perturb W a Real.cos δ b T γ))
    (hs : Good (perturb W a Real.sin δ b T γ)) :
    cost K m (perturb W a Real.cos δ b T γ) +
    cost K m (perturb W a Real.sin δ b T γ) - 2 * cost K m (common (G := Gal(E/ℚ)) W) =
      δ^2 * arithmetic (Arithmetic.realCorr a) γ T K := by
  unfold cost
  rw [main_perturb W ha, main_perturb W ha,
    show ∀ x y c z : ℝ, x-c + (y-c) - 2*(z-c) = x+y-2*z by intros; ring]
  unfold charge
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
    samples, Finset.sum_product, pad _ _ _ K m hT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hp := log_two_pos.le.trans (distance_min hq)
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold lag price rotate
  have h := combine W ha hw hc hs (g^q.2) (distance q) hp
  calc
    _ = Real.log q.1 * primeShare E g q.1 *
        (paired (perturb W a Real.cos δ b T γ) (g^q.2) (distance q) +
        paired (perturb W a Real.sin δ b T γ) (g^q.2) (distance q) -
        2 * paired (common W) (g^q.2) (distance q)) := by ring
    _ = _ := by rw [h]; unfold oscillation; ring

/-- 上游只需单标签、单个右端区间。阈值可以预先增大。 -/
def Upper (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (K : ℕ) (C : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ U : Gal(E/ℚ) → ℝ → ℝ, Simple m U → cost K m U ≤ C*m

def Expanded (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (K : ℕ) (D : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ U : Gal(E/ℚ) → ℝ → ℝ, Test m U → Good U ∧ cost K m U ≤ D*m

/-- 独立背景输入。常数与振幅都必须先于窗口选定。 -/
def Background (a : Gal(E/ℚ) → ℝ) (γ : ℝ) (K : ℕ) : Prop :=
  ∃ δ B L : ℝ, 0 < δ ∧ 0 ≤ B ∧ 0 ≤ L ∧ ∀ T : ℝ, Real.log 2 ≤ T →
    ∃ (m : ℕ) (W : ℝ → ℝ), 1 ≤ m ∧ T ≤ spanEnd m ∧ (m:ℝ) ≤ L*(1+T) ∧
      Test m (common (G := Gal(E/ℚ)) W) ∧
      Test m (perturb W a Real.cos δ (Real.log 2) T γ) ∧
      Test m (perturb W a Real.sin δ (Real.log 2) T γ) ∧
      -(B*m) ≤ cost K m (common (G := Gal(E/ℚ)) W)

theorem from_comparison {a : Gal(E/ℚ) → ℝ} (ha : ∑ g, a g = 0)
    {γ D : ℝ} {K : ℕ} (hd : 0 ≤ D) (h : Expanded E K D) (bg : Background a γ K) :
    ∃ C : ℝ, ∀ T : ℝ, Real.log 2 ≤ T →
      arithmetic (Arithmetic.realCorr a) γ T K ≤ C*(1+T) := by
  obtain ⟨δ,B,L,hδ,hB,_,hb⟩ := bg
  refine ⟨(2*(D+B)*L)/δ^2, fun T ht => ?_⟩
  obtain ⟨m,W,hm,htm,hml,hw,hc,hs,hl⟩ := hb T ht
  obtain ⟨gc,uc⟩ := h m hm _ hc
  obtain ⟨gs,us⟩ := h m hm _ hs
  have hv := (h m hm _ hw).1
  apply le_of_mul_le_mul_left _ (show 0 < δ^2 by positivity)
  rw [← difference ha K m htm hv gc gs]
  calc
    _ ≤ 2*(D+B)*m := by linarith
    _ ≤ 2*(D+B)*(L*(1+T)) := mul_le_mul_of_nonneg_left hml (by positivity)
    _ = _ := by field_simp

end Goldbach.Triangle.Phase
end
end FileTrianglePrice

section FileGBCarry
/-!
# 公共背景的初等算术下界

所有求和有限。先取指数频率整数部分的最低二进位。
与冯芒戈尔特函数的卷积是阶乘之商的对数。
-/

noncomputable section
namespace Goldbach.Arithmetic.Carry

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

theorem weighted_floor {n m : ℕ} (h : n ≤ m) :
    ∑ d ∈ Icc 1 m, Λ d * ((n / d : ℕ) : ℝ) = log (Nat.factorial n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (Icc 1 m).filter (fun d => d ∣ n+1) = (n+1).divisors := by
      ext d
      rw [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · exact fun hd => ⟨hd.2, by omega⟩
      · intro hd
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1 (by omega),
          (Nat.le_of_dvd (by omega) hd.1).trans h⟩, hd.1⟩
    have step (d : ℕ) : Λ d * (((n+1) / d : ℕ) : ℝ) =
        Λ d * ((n / d : ℕ) : ℝ) + if d ∣ n+1 then Λ d else 0 := by
      rw [Nat.succ_div, Nat.cast_add, mul_add]
      by_cases hx : d ∣ n+1 <;> simp only [hx, if_true, if_false, Nat.cast_one, Nat.cast_zero,
        mul_one, mul_zero, not_false_eq_true]
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    simp only [Nat.succ_eq_add_one, step, sum_add_distrib, ← sum_filter]
    rw [hs, ArithmeticFunction.vonMangoldt_sum, ih (by omega), add_comm]

/-- y 为对数坐标。该数位在负半轴上为零。 -/
def digit (y : ℝ) : ℝ :=
  (⌊exp y⌋₊ : ℝ) - 2 * (⌊exp (y-log 2)⌋₊ : ℝ)

theorem digit_nat (y : ℝ) :
    digit y = (⌊exp y⌋₊ : ℝ) - 2 * ((⌊exp y⌋₊ / 2 : ℕ) : ℝ) := by
  rw [digit, exp_sub, exp_log (by norm_num), Nat.floor_div_ofNat]

theorem digit_values (y : ℝ) : digit y = 0 ∨ digit y = 1 := by
  rw [digit_nat]
  generalize ⌊exp y⌋₊ = n
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h | h
  · left
    have hh : (n : ℝ) = 2*((n/2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  · right
    have hh : (n : ℝ) = 2*((n/2 : ℕ) : ℝ)+1 := by exact_mod_cast h
    linarith

theorem digit_zero {y : ℝ} (h : y < 0) : digit y = 0 := by
  rw [digit_nat, Nat.floor_eq_zero.mpr (exp_lt_one_iff.mpr h)]
  norm_num

theorem digit_one {y : ℝ} (h : 0 ≤ y) (hu : y < log 2) : digit y = 1 := by
  have hn : ⌊exp y⌋₊ = 1 := by
    apply (Nat.floor_eq_iff (exp_pos y).le).mpr
    rw [Nat.cast_one, one_add_one_eq_two]
    exact ⟨one_le_exp_iff.mpr h, (lt_log_iff_exp_lt (by norm_num)).mp hu⟩
  rw [digit_nat, hn]
  norm_num

theorem sum_floor_exp {y : ℝ} {m : ℕ} (h : ⌊exp y⌋₊ ≤ m) :
    ∑ d ∈ Icc 1 m, Λ d * (⌊exp (y-log d)⌋₊ : ℝ) = log (Nat.factorial ⌊exp y⌋₊) := by
  apply Eq.trans _ (weighted_floor h)
  refine sum_congr rfl fun d hd => ?_
  have hp : 0 < (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
  rw [exp_sub, exp_log hp, Nat.floor_div_natCast]

theorem convolution {y : ℝ} {m : ℕ} (h : ⌊exp y⌋₊ ≤ m) :
    ∑ d ∈ Icc 1 m, Λ d * digit (y-log d) =
      log (Nat.factorial ⌊exp y⌋₊) - 2 * log (Nat.factorial (⌊exp y⌋₊ / 2)) := by
  have hu : ⌊exp (y-log 2)⌋₊ ≤ m := by
    rw [exp_sub, exp_log (by norm_num), Nat.floor_div_ofNat]
    exact (Nat.div_le_self _ _).trans h
  have hs := sum_floor_exp hu
  rw [exp_sub, exp_log (by norm_num), Nat.floor_div_ofNat] at hs
  have step (d : ℕ) : Λ d * digit (y-log d) =
      Λ d * (⌊exp (y-log d)⌋₊ : ℝ) - 2 * (Λ d * (⌊exp (y-log 2-log d)⌋₊ : ℝ)) := by
    rw [digit, sub_right_comm y]
    ring
  simp only [step, sum_sub_distrib, ← mul_sum, sum_floor_exp h, hs]

theorem log_central (k : ℕ) :
    2 * (k : ℝ) * log 2 ≤ log (2 * (k : ℝ) + 1) + log (Nat.centralBinom k) := by
  have hl : (4:ℝ)^k ≤ (2 * (k : ℝ) + 1) * Nat.centralBinom k := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
  have hp : 0 < (Nat.centralBinom k : ℝ) := by exact_mod_cast Nat.centralBinom_pos k
  have hh := log_le_log (by positivity) hl
  rw [log_mul (by positivity) hp.ne', log_pow, show (4:ℝ) = 2^2 by norm_num,
    log_pow, Nat.cast_ofNat] at hh
  linarith

theorem central_factorial {n k : ℕ} (h : 2*k ≤ n) :
    log (Nat.centralBinom k) ≤
      log (Nat.factorial n) - 2 * log (Nat.factorial k) := by
  have hp : 0 < (Nat.centralBinom k : ℝ) := by exact_mod_cast Nat.centralBinom_pos k
  have hf : 0 < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hb : Nat.centralBinom k * Nat.factorial k * Nat.factorial k ≤ Nat.factorial n := by
    have he := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega)
    rw [show 2*k-k=k by omega] at he
    unfold Nat.centralBinom
    rw [he]
    exact Nat.factorial_le h
  have ht : (Nat.centralBinom k : ℝ) * Nat.factorial k * Nat.factorial k ≤
      Nat.factorial n := by exact_mod_cast hb
  have hi := log_le_log (by positivity) ht
  rw [log_mul (by positivity) hf.ne', log_mul hp.ne' hf.ne'] at hi
  linarith

theorem convolution_lower {y : ℝ} (hy : 0 ≤ y) {m : ℕ} (h : ⌊exp y⌋₊ ≤ m) :
    exp y * log 2 - (y + 3 * log 2) ≤
      ∑ d ∈ Icc 1 m, Λ d * digit (y-log d) := by
  rw [convolution h]
  let k := ⌊exp y⌋₊ / 2
  have hk : 2*k ≤ ⌊exp y⌋₊ := by unfold k; omega
  have hkn : ⌊exp y⌋₊ ≤ 2*k+1 := by unfold k; omega
  have hl : 2*(k : ℝ) ≤ (⌊exp y⌋₊ : ℝ) := by exact_mod_cast hk
  have hu : (⌊exp y⌋₊ : ℝ) ≤ 2*(k : ℝ)+1 := by exact_mod_cast hkn
  have ha := Nat.floor_le (exp_pos y).le
  have hb := Nat.lt_floor_add_one (exp y)
  have he := log_le_log (by positivity : 0 < 2*(k:ℝ)+1)
    (show 2*(k:ℝ)+1 ≤ 2*exp y by linarith [one_le_exp_iff.mpr hy])
  rw [log_mul (by norm_num) (exp_pos y).ne', log_exp] at he
  apply le_trans _ (central_factorial hk)
  have hc := mul_le_mul_of_nonneg_right (show exp y ≤ 2*(k:ℝ)+2 by linarith)
    (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  linarith only [hc, he, log_central k]

end Goldbach.Arithmetic.Carry
end
end FileGBCarry

section FileGBBase
/-!
# 对数轴上的单调标量背景

积分原点是零。最低二进位经平滑后，背景在每个倍频块
足以承载小振幅的实波形。各积分只在有限区间上进行。
-/

noncomputable section
namespace Goldbach.Arithmetic.Carry

open Real MeasureTheory

theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

theorem digit_nonneg (x : ℝ) : 0 ≤ digit x := by
  rcases digit_values x with hx | hx <;> simp [hx]

theorem digit_le (x : ℝ) : digit x ≤ 1 := by
  rcases digit_values x with hx | hx <;> simp [hx]

theorem floor_integrable (a b c : ℝ) :
    IntervalIntegrable (fun x => (⌊exp (x-c)⌋₊ : ℝ)) volume a b := by
  apply Monotone.intervalIntegrable
  intro x y h
  exact Nat.cast_le.mpr (Nat.floor_mono (exp_le_exp.mpr (by linarith)))

theorem digit_integrable (a b c : ℝ) :
    IntervalIntegrable (fun x => digit (x-c)) volume a b := by
  have h := (floor_integrable a b c).sub ((floor_integrable a b (c + log 2)).const_mul 2)
  simpa only [digit, sub_add_eq_sub_sub] using h

theorem digit_plain (a b : ℝ) : IntervalIntegrable digit volume a b := by
  simpa only [sub_zero] using digit_integrable a b 0

theorem decay_integrable (a b : ℝ) :
    IntervalIntegrable (fun x => digit x * exp (-x/2)) volume a b :=
  (digit_plain a b).mul_continuousOn (by fun_prop)

theorem int_exp_slope {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ x in a..b, exp (c*x)) = (exp (c*b)-exp (c*a)) / c := by
  rw [intervalIntegral.integral_comp_mul_left exp hc, integral_exp, smul_eq_mul]
  ring

theorem int_decay (a b : ℝ) :
    (∫ x in a..b, exp (-x/2)) = 2*(exp (-a/2)-exp (-b/2)) := by
  have h := int_exp_slope (by norm_num : (-1/2:ℝ) ≠ 0) a b
  simp only [show ∀ x : ℝ, -1/2*x = -x/2 by intro x; ring] at h
  rw [h]
  ring

def base (y : ℝ) : ℝ := ∫ t in (0:ℝ)..y, digit t * exp (-t/2)

def smooth (y : ℝ) : ℝ := exp (y/2) * base y

def reserve : ℝ := base (log 2)

theorem base_mono : Monotone base := by
  intro x y h
  have ht := intervalIntegral.integral_add_adjacent_intervals (decay_integrable 0 x)
    (decay_integrable x y)
  have h0 := intervalIntegral.integral_nonneg_of_forall (μ := volume) h
    (fun t => mul_nonneg (digit_nonneg t) (exp_pos (-t/2)).le)
  unfold base
  linarith only [ht, h0]

theorem base_zero {y : ℝ} (hy : y ≤ 0) : base y = 0 := by
  have h : (∫ t in y..(0:ℝ), digit t * exp (-t/2)) = ∫ _ in y..(0:ℝ), (0:ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hy
    intro t ht
    simp only [digit_zero ht.2, zero_mul]
  rw [base, intervalIntegral.integral_symm, h, intervalIntegral.integral_zero, neg_zero]

theorem smooth_zero {y : ℝ} (hy : y ≤ 0) : smooth y = 0 := by
  rw [smooth, base_zero hy, mul_zero]

theorem base_nonneg (y : ℝ) : 0 ≤ base y := by
  rcases le_total y 0 with hy | hy
  · exact (base_zero hy).ge
  exact (base_zero le_rfl).symm.le.trans (base_mono hy)

theorem base_le (y : ℝ) : base y ≤ 2 := by
  rcases le_total y 0 with hy | hy
  · rw [base_zero hy]
    norm_num
  have h : base y ≤ ∫ t in (0:ℝ)..y, exp (-t/2) := by
    apply intervalIntegral.integral_mono_on hy (decay_integrable 0 y)
      (Continuous.intervalIntegrable (by fun_prop) 0 y)
    intro t _
    exact mul_le_of_le_one_left (exp_pos _).le (digit_le t)
  rw [int_decay, neg_zero, zero_div, exp_zero] at h
  linarith [exp_pos (-y/2)]

theorem reserve_eq : reserve = 2 * (1-exp (-log 2/2)) := by
  have h : base (log 2) = ∫ t in (0:ℝ)..log 2, exp (-t/2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le log_two_pos.le
    intro t ht
    simp only [digit_one ht.1.le ht.2, one_mul]
  rw [reserve, h, int_decay, neg_zero, zero_div, exp_zero]

theorem reserve_pos : 0 < reserve := by
  rw [reserve_eq]
  have h : exp (-log 2/2) < 1 := exp_lt_one_iff.mpr (by linarith [log_two_pos])
  linarith

theorem reserve_le_one : reserve ≤ 1 := by
  rw [reserve_eq]
  have h : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [add_one_le_exp (-log 2/2)]

theorem smooth_nonneg (y : ℝ) : 0 ≤ smooth y :=
  mul_nonneg (exp_pos _).le (base_nonneg y)

theorem smooth_le (y : ℝ) : smooth y ≤ 2*exp (y/2) := by
  rw [smooth, mul_comm]
  exact mul_le_mul_of_nonneg_right (base_le y) (exp_pos _).le

theorem smooth_mono : Monotone smooth := by
  intro x y h
  exact mul_le_mul (exp_le_exp.mpr (show x/2 ≤ y/2 by linarith)) (base_mono h)
    (base_nonneg _) (exp_pos _).le

theorem smooth_reserve_mono :
    MonotoneOn (fun y => smooth y - reserve * exp (y/2)) (Set.Ici (log 2)) := by
  intro x hx y _ h
  have hp : reserve ≤ base x := base_mono hx
  have he := mul_le_mul (exp_le_exp.mpr (show x/2 ≤ y/2 by linarith))
    (sub_le_sub (base_mono h) (le_refl reserve)) (sub_nonneg.mpr hp) (exp_pos _).le
  change smooth x - reserve*exp (x/2) ≤ smooth y - reserve*exp (y/2)
  unfold smooth
  linarith only [he]

def floorMass (x : ℝ) : ℝ := (⌊exp x⌋₊ : ℝ) * exp (-x)

theorem floorMass_integrable (a b : ℝ) : IntervalIntegrable floorMass volume a b := by
  have hi : IntervalIntegrable (fun x => (⌊exp x⌋₊ : ℝ)) volume a b := by
    simpa only [sub_zero] using floor_integrable a b 0
  exact hi.mul_continuousOn (by fun_prop)

theorem floorMass_le (t : ℝ) : floorMass t ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (Nat.floor_le (exp_pos t).le) (exp_pos (-t)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  exact h

theorem digit_mass (t : ℝ) :
    digit t * exp (-t) = floorMass t - floorMass (t-log 2) := by
  rw [digit, floorMass, floorMass, neg_sub, sub_eq_add_neg (log 2) t, exp_add,
    exp_log (by norm_num)]
  ring

/-- 有限上端的精确消去，不用无限交错调和级数。 -/
theorem digit_mass_bound (z : ℝ) :
    (∫ t in (0:ℝ)..z, digit t * exp (-t)) ≤ log 2 := by
  have hs : (∫ t in (0:ℝ)..z, floorMass (t-log 2)) =
      ∫ t in (0:ℝ)..z-log 2, floorMass t := by
    rw [intervalIntegral.integral_comp_sub_right, zero_sub,
      ← intervalIntegral.integral_add_adjacent_intervals (floorMass_integrable (-log 2) 0)
        (floorMass_integrable 0 (z-log 2))]
    have hz : (∫ t in -log 2..(0:ℝ), floorMass t) = ∫ _ in -log 2..(0:ℝ), (0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith [log_two_pos])
      intro t ht
      simp [floorMass, Nat.floor_eq_zero.mpr (exp_lt_one_iff.mpr ht.2)]
    rw [hz, intervalIntegral.integral_zero, zero_add]
  have hi : IntervalIntegrable (fun t => floorMass (t-log 2)) volume 0 z := by
    have h := (floorMass_integrable (0-log 2) (z-log 2)).comp_sub_right (log 2)
    simpa only [sub_add_cancel] using h
  simp only [digit_mass]
  rw [intervalIntegral.integral_sub (floorMass_integrable _ _) hi, hs,
    ← intervalIntegral.integral_add_adjacent_intervals (floorMass_integrable 0 (z-log 2))
      (floorMass_integrable (z-log 2) z), add_sub_cancel_left]
  have hm := intervalIntegral.integral_mono_on (show z-log 2 ≤ z by linarith [log_two_pos])
    (floorMass_integrable (z-log 2) z) (intervalIntegrable_const (c := (1:ℝ)))
    (fun t _ => floorMass_le t)
  simpa using hm

end Goldbach.Arithmetic.Carry
end
end FileGBBase

section FileTriangleEnvelope
/-!
# 对共同背景的两次非负扰动

振幅只依赖向量和频率，不依赖观察窗。证明只用波形的模长界和一阶差分界。
窗末在公共背景加一个上台阶，保证关掉波形时不会产生向下的跳跃。
-/

noncomputable section
namespace Goldbach.Triangle.Phase
open Goldbach.Arithmetic.Carry Real

variable {G : Type} [Group G] [Fintype G]

def Shape (R : ℝ → ℝ) :=
  (∀ t, |R t| ≤ 1) ∧ ∀ x y, |R x - R y| ≤ |x-y|

theorem shape_cos : Shape Real.cos := ⟨abs_cos_le_one, abs_cos_sub_cos_le⟩
theorem shape_sin : Shape Real.sin := ⟨abs_sin_le_one, abs_sin_sub_sin_le⟩

def Small (a : G → ℝ) (γ δ : ℝ) : Prop :=
  ∀ g, |δ*a g| * (1+2*|γ|) ≤ reserve

omit [Group G] in
/-- 非零幅度可以先于窗长选定。 -/
theorem amplitude (a : G → ℝ) (γ : ℝ) : ∃ δ : ℝ, 0 < δ ∧ Small a γ δ := by
  let A := 1 + ∑ g, |a g|
  let D := 1 + 2*|γ|
  have ha : 0 < A := by unfold A; positivity
  have hd : 0 < D := by unfold D; positivity
  have hp : 0 < reserve/(A*D) := div_pos reserve_pos (mul_pos ha hd)
  refine ⟨_,hp,fun g => ?_⟩
  rw [abs_mul, abs_of_pos hp]
  have hb : |a g| ≤ A := by
    have h := Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ g)
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  change reserve/(A*D)*|a g| * D ≤ reserve
  calc
    _ ≤ reserve/(A*D) * A * D := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb hp.le) hd.le
    _ = reserve := by rw [mul_assoc, div_mul_cancel₀ _ (mul_pos ha hd).ne']

theorem end_mono : Monotone spanEnd := by
  intro i j h
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) Goldbach.Arithmetic.Carry.log_two_pos.le

theorem span_succ (b : ℕ) : spanEnd (b+1) = spanEnd b + log 2 := by
  simp [spanEnd, add_mul]

theorem exp_height {b : ℕ} {y : ℝ} (hy : y ∈ block b) : exp (y/2) ≤ height b := by
  have hn : (b:ℝ) + 1 ≤ 2*((b/2+1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : b+1 ≤ 2*(b/2+1))
  have h := hy.2
  rw [spanEnd, Nat.cast_add, Nat.cast_one] at h
  have he : exp (((b/2+1 : ℕ) : ℝ) * log 2) = height b := by
    rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]
    rfl
  rw [← he, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hn Goldbach.Arithmetic.Carry.log_two_pos.le]

/-- 背景在窗末添加向上台阶。 -/
def envelope (T Z y : ℝ) : ℝ :=
  if y < Z then smooth y + (if log 2 + T ≤ y then exp ((log 2 + T)/2) else 0) else 0

theorem gentle_abs {u γ : ℝ} (hu : |u| * (1+2*|γ|) ≤ reserve) : |u| ≤ reserve := by
  exact le_trans (le_mul_of_one_le_right (abs_nonneg u)
    (le_add_of_nonneg_right (by positivity : 0 ≤ 2*|γ|))) hu

theorem gentle {R : ℝ → ℝ} (hr : Shape R) {u γ : ℝ}
    (hu : |u| * (1+2*|γ|) ≤ reserve) :
    Monotone (fun y => exp (y/2) * (reserve + u * R (γ*y))) := by
  intro x y h
  have hd : 0 ≤ y-x := sub_nonneg.mpr h
  have hab : |u * R (γ*y)| ≤ |u| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hr.1 _)
  have hy : 2 * (|u| * |γ|) ≤ reserve + u*R (γ*y) := by
    linarith [neg_le_abs (u*R (γ*y))]
  have h0 : 0 ≤ reserve + u*R (γ*y) := le_trans (by positivity) hy
  have hl : u * R (γ*x) - u * R (γ*y) ≤ |u| * |γ| * (y-x) := by
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hv := hr.2 (γ*x) (γ*y)
    rwa [← mul_sub, abs_mul, abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at hv
  have hu' : reserve + u*R (γ*x) ≤ exp ((y-x)/2) * (reserve + u*R (γ*y)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((y-x)/2)) h0)
    linarith [mul_le_mul_of_nonneg_right hy hd]
  calc
    _ ≤ exp (x/2) * (exp ((y-x)/2) * (reserve + u*R (γ*y))) :=
      mul_le_mul_of_nonneg_left hu' (exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← exp_add, show x/2 + (y-x)/2 = y/2 by ring]

theorem smooth_wave_mono {R : ℝ → ℝ} (hr : Shape R) {u γ : ℝ}
    (hu : |u| * (1+2*|γ|) ≤ reserve) :
    MonotoneOn (fun y => smooth y + u * (exp (y/2) * R (γ*y))) (Set.Ici (log 2)) := by
  intro x hx y hy hxy
  have h := smooth_reserve_mono hx hy hxy
  have h' := gentle hr hu hxy
  dsimp only at h h' ⊢
  linarith

theorem wave_abs {R : ℝ → ℝ} (hr : Shape R) {u γ : ℝ}
    (hu : |u| * (1+2*|γ|) ≤ reserve) (y : ℝ) :
    |u * (exp (y/2) * R (γ*y))| ≤ reserve * exp (y/2) := by
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul (gentle_abs hu)
    (mul_le_of_le_one_right (exp_pos _).le (hr.1 _)) (by positivity) reserve_pos.le

omit [Group G] [Fintype G] in
theorem supported_wave {m : ℕ} {T : ℝ} (ht : log 2 ≤ T)
    (hm : log 2 + T ≤ spanEnd m) (a : G → ℝ) (R : ℝ → ℝ) (δ γ : ℝ) :
    Supported m (perturb (envelope T (spanEnd m)) a R δ (log 2) T γ) := by
  intro g y hy
  by_cases h : y < spanEnd m
  · have hn : y < 0 := lt_of_not_ge (fun h0 => hy ⟨h0,h⟩)
    have hl := hn.trans Goldbach.Arithmetic.Carry.log_two_pos
    have h1 : ¬ log 2 + T ≤ y := by linarith [Goldbach.Arithmetic.Carry.log_two_pos]
    simp [perturb, envelope, wave, h, h1, hl.not_ge, smooth_zero hn.le]
  · have hu : ¬ y < log 2 + T := fun h' => h (h'.trans_le hm)
    simp [perturb, envelope, wave, h, hu]

theorem perturb_test {m : ℕ} {T : ℝ} (ht : log 2 ≤ T)
    (hm : log 2 + T ≤ spanEnd m) {a : G → ℝ} {γ δ : ℝ} (ha : Small a γ δ)
    {R : ℝ → ℝ} (hr : Shape R) :
    Test m (perturb (envelope T (spanEnd m)) a R δ (log 2) T γ) := by
  refine ⟨supported_wave ht hm _ _ _ _, fun b hb g => ?_⟩
  let u := δ * a g
  have hu : |u| * (1+2*|γ|) ≤ reserve := ha g
  have inside (x : ℝ) (hx : x ∈ block b) : x < spanEnd m := hx.2.trans_le (end_mono hb)
  have low (x : ℝ) (hx : x ∈ block b) : log 2 ≤ x ↔ 1 ≤ b := by
    constructor
    · intro he
      by_contra h
      have he' := hx.2
      rw [show b = 0 by omega] at he'
      simp [spanEnd] at he'
      linarith
    · intro h
      have h1 : spanEnd 1 ≤ x := (end_mono h).trans hx.1
      simpa [spanEnd] using h1
  have form (x : ℝ) (hx : x ∈ block b) :
      perturb (envelope T (spanEnd m)) a R δ (log 2) T γ g x =
        smooth x + (if log 2+T ≤ x then exp ((log 2+T)/2) else 0) +
        u * (if 1 ≤ b ∧ x < log 2+T then exp (x/2)*R (γ*x) else 0) := by
    simp only [perturb, envelope, ite_eq_left (inside x hx), wave, low x hx]
    unfold u
    ring
  constructor
  · intro x hx y hy he
    rw [form _ hx, form _ hy]
    by_cases h1 : log 2+T ≤ x
    · have h2 := h1.trans he
      simp only [ite_eq_left h1, ite_eq_left h2, not_lt.mpr h1, not_lt.mpr h2,
        and_false, ite_false, mul_zero, add_zero]
      exact add_le_add (smooth_mono he) le_rfl
    by_cases h2 : log 2+T ≤ y
    · have hle : exp (x/2) ≤ exp ((log 2+T)/2) :=
        exp_le_exp.mpr (by linarith)
      have h3 : u * (exp (x/2)*R (γ*x)) ≤ exp ((log 2+T)/2) :=
        (le_abs_self _).trans ((wave_abs hr hu _).trans
          ((mul_le_of_le_one_left (exp_pos _).le reserve_le_one).trans hle))
      simp only [ite_eq_right h1, ite_eq_left h2, not_lt.mpr h2, lt_of_not_ge h1, and_false,
        ite_false, and_true, mul_zero, add_zero]
      apply add_le_add (smooth_mono he)
      split
      · exact h3
      · rw [mul_zero]; exact (exp_pos _).le
    simp only [ite_eq_right h1, ite_eq_right h2, lt_of_not_ge h1, lt_of_not_ge h2, and_true, add_zero]
    by_cases h3 : 1 ≤ b
    · simp only [ite_eq_left h3]
      exact smooth_wave_mono hr hu ((low x hx).mpr h3) ((low y hy).mpr h3) he
    · simpa only [ite_eq_right h3, mul_zero, add_zero] using smooth_mono he
  · intro x hx
    rw [form _ hx]
    have he := exp_height hx
    have hp := (exp_pos (x/2)).le
    have h0 := smooth_nonneg x
    have h1 := smooth_le x
    by_cases h2 : log 2+T ≤ x
    · have h3 : exp ((log 2+T)/2) ≤ exp (x/2) := exp_le_exp.mpr (by linarith)
      simp only [ite_eq_left h2, not_lt.mpr h2, and_false, ite_false, mul_zero, add_zero]
      constructor <;> linarith [exp_pos ((log 2+T)/2)]
    simp only [ite_eq_right h2, lt_of_not_ge h2, and_true, add_zero]
    by_cases h3 : 1 ≤ b
    · have h4 : reserve ≤ base x := base_mono ((low x hx).mpr h3)
      have hs : reserve * exp (x/2) ≤ smooth x := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h4 hp
      have h5 := mul_le_of_le_one_left hp reserve_le_one
      have h6 := abs_le.mp (wave_abs hr hu x)
      rw [ite_eq_left h3]
      constructor <;> linarith [h6.1,h6.2]
    · rw [ite_eq_right h3, mul_zero, add_zero]
      exact ⟨h0,by linarith⟩

theorem common_test {m : ℕ} {T : ℝ} (ht : log 2 ≤ T) (hm : log 2+T ≤ spanEnd m) :
    Test m (common (G := G) (envelope T (spanEnd m))) := by
  have hz : Small (fun _ : G => 0) 0 0 := by
    intro g
    simpa using reserve_pos.le
  have h := perturb_test ht hm hz shape_cos
  have he : perturb (envelope T (spanEnd m)) (fun _ : G => 0) Real.cos 0 (log 2) T 0 =
      common (G := G) (envelope T (spanEnd m)) := by
    funext g y
    simp [perturb, common]
  rw [he] at h
  exact h

end Goldbach.Triangle.Phase
end
end FileTriangleEnvelope

section FileTriangleClosing
/-!
# 把标量背景下界放回原始群平均

每个非分歧素数处的全部 Frobenius 权之和是一。两个主项中的群阶
扣去分母的群阶后恰好与背景相关和中的群阶相同。
-/

noncomputable section
namespace Goldbach.Triangle.Phase

open MeasureTheory NumberField Goldbach.Quotient.Window Goldbach.Quotient
open Goldbach.Compositum.Continuation
open ArtinLSeries.GalIsDedekindDomainTheory.InfinitePlaceIsDedekindDomainTheory
open scoped Classical

variable {G : Type} [Group G] [Fintype G]

def mass0 (W : ℝ → ℝ) : ℝ := ∫ y, W y
def mass1 (W : ℝ → ℝ) : ℝ := ∫ y, W y * Real.exp (-y)
def auto (W : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, W (y-x) * W y * Real.exp (-y)

theorem mass_common (W : ℝ → ℝ) (t : ℝ) :
    mass (common (G := G) W) t =
      (Fintype.card G : ℝ) * ∫ y, W y * Real.exp (-t*y) := by
  simp only [mass, common, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
    integral_const_mul]

theorem main_common (W : ℝ → ℝ) :
    main (common (G := G) W) = (Fintype.card G : ℝ) * (mass0 W * mass1 W) := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := G)
  rw [main, mass_common, mass_common]
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, neg_one_mul, mass0, mass1]
  field_simp
  <;> ring

theorem paired_common (W : ℝ → ℝ) (g : G) (x : ℝ) :
    paired (common W) g x = (Fintype.card G : ℝ) * auto W x := by
  simp only [paired, pair, auto, common, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_assoc, integral_const_mul]

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

theorem share_one {p : ℕ} (hp : p.Prime) (h : threshold E < p) :
    ∑ g, primeShare E g p = 1 := by
  obtain ⟨v,hv⟩ := size_onto hp
  have hi : threshold E < size v := by rwa [hv]
  have he := share_mean (i := (v,0)) (fun _ : Gal(E/ℚ) => 1) hi
  simp only [hv, mul_one] at he
  rw [← he]
  apply Complex.ofReal_injective
  rw [mean_cast]
  simp only [Complex.ofReal_one]
  exact galEqOne_2 _ _

theorem cost_common (W : ℝ → ℝ) {K : ℕ} (h : threshold E ≤ K) (m : ℕ) :
    cost K m (common (G := Gal(E/ℚ)) W) = (Fintype.card Gal(E/ℚ) : ℝ) *
      ((∑ q ∈ powers K (spanEnd m), Real.log q.1 * auto W (distance q)) - mass0 W * mass1 W) := by
  rw [cost, main_common, mul_sub]
  congr 1
  unfold charge samples
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hp,hK,_⟩ := mem_powers.mp hq
  simp only [price, lag, paired_common]
  rw [← Finset.sum_mul, ← Finset.mul_sum, share_one hp (h.trans_lt hK)]
  ring

/-- 与自然数编号及半开支撑下的标量下界完全对齐。 -/
def ScalarLower (K : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, Real.log 2 ≤ T → ∀ m : ℕ,
    Real.log 2+T ≤ spanEnd m → spanEnd m ≤ Real.log 2 + T + Real.log 2 →
    let W := envelope T (spanEnd m)
    mass0 W * mass1 W - C * spanEnd m ≤
      ∑ q ∈ powers K (spanEnd m), Real.log q.1 * auto W (distance q)

theorem covering (T : ℝ) (h : Real.log 2 ≤ T) :
    ∃ m : ℕ, 1 ≤ m ∧ Real.log 2 + T ≤ spanEnd m ∧
      spanEnd m ≤ Real.log 2 + T + Real.log 2 ∧
      (m:ℝ) ≤ (2 + 1/Real.log 2)*(1+T) := by
  have hp := Goldbach.Triangle.log_two_pos
  let z := (Real.log 2 + T)/Real.log 2
  have hz : 0 < z := div_pos (by linarith) hp
  let m := ⌈z⌉₊
  have hm : (m:ℝ) < z + 1 := Nat.ceil_lt_add_one hz.le
  have hul : Real.log 2 + T ≤ spanEnd m := (div_le_iff₀ hp).mp (Nat.le_ceil z)
  refine ⟨m,Nat.ceil_pos.mpr hz,hul,?_,?_⟩
  · have hg : (m:ℝ)-1 ≤ z := by linarith
    have hh := (le_div_iff₀ hp).mp hg
    unfold spanEnd
    linarith
  · have hx : z = 1 + T/Real.log 2 := by
      unfold z
      rw [add_div, div_self hp.ne']
    rw [hx] at hm
    have hd : 0 ≤ 1/Real.log 2 := by positivity
    rw [show T / Real.log 2 = 1/Real.log 2*T by ring] at hm
    linarith

theorem packet {K : ℕ} (hk : threshold E ≤ K) (lower : ScalarLower K)
    (a : Gal(E/ℚ) → ℝ) (γ : ℝ) : Background a γ K := by
  obtain ⟨δ,hδ,hs⟩ := amplitude a γ
  obtain ⟨C,hC,hℓ⟩ := lower
  have hp := Goldbach.Triangle.log_two_pos
  refine ⟨δ,(Fintype.card Gal(E/ℚ) : ℝ)*C*Real.log 2,2+1/Real.log 2,
    hδ,by positivity,by positivity,fun T hT => ?_⟩
  obtain ⟨m,hm,hl,hu,ht⟩ := covering T hT
  refine ⟨m,envelope T (spanEnd m),hm,by linarith,ht,common_test hT hl,
    perturb_test hT hl hs shape_cos,perturb_test hT hl hs shape_sin,?_⟩
  rw [cost_common _ hk]
  have he := hℓ T hT m hl hu
  dsimp only at he
  have hf := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (Fintype.card Gal(E/ℚ)))
  unfold spanEnd at hf ⊢
  linarith

/-- 只要求给定数域上存在一个固定的足够大删点阈值。 -/
def ScalarUpper : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [IsTotallyComplex F],
    ∃ (K : ℕ) (C : ℝ), threshold F ≤ K ∧ 0 ≤ C ∧ Upper F K C

/-- 凸组合步骤可独立于数域构造。 -/
def Enlarge : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (K : ℕ) (C : ℝ),
    0 ≤ C → Upper F K C → ∃ D, 0 ≤ D ∧ Expanded F K D

theorem arithmetic_of_scalar (expand : Enlarge) (lower : ∀ K, ScalarLower K)
    (upper : ScalarUpper) : ArithmeticTest := by
  intro F _ _ _ _ a ha γ
  obtain ⟨K,C,hK,hC,hU⟩ := upper F
  obtain ⟨D,hD,hE⟩ := expand F K C hC hU
  obtain ⟨B,hB⟩ := from_comparison ha hD hE (packet hK (lower K) a γ)
  exact ⟨K,B,hK,hB⟩

theorem scalar_joint (supply : Supply) (expand : Enlarge) (lower : ∀ K, ScalarLower K)
    (upper : ScalarUpper) :
    continuationStatement ∧ compositumStatement ∧
      ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        EntireDivides (dedekindZeta k) (dedekindZeta K) :=
  arithmetic_joint supply (arithmetic_of_scalar expand lower upper)

end Goldbach.Triangle.Phase
end
end FileTriangleClosing

section FileScalarStep
/-!
# 把一块改为单标签的右尾

直接在原函数上作水平截切。单调函数的上集可能不含左端点，因此归纳时允许
每块有一个例外点。在所有块处理完毕后，再一起恢复 Simple 要求的闭左端。
-/
noncomputable section
namespace Goldbach.Triangle.Phase.Mix
open MeasureTheory Set
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {m b c : ℕ} {U V : G → ℝ → ℝ}

/-- 未抽取的块按群阶归一化。 -/
def Small (b : ℕ) (U : G → ℝ → ℝ) : Prop :=
  ∀ g y, y ∈ block b → (Fintype.card G : ℝ) * U g y ≤ height b

/-- 已抽取的块容许阈值处有一个例外点。 -/
def Fixed (b : ℕ) (U : G → ℝ → ℝ) : Prop :=
  ∃ (a : G) (r : ℝ), r ∈ Icc (spanEnd b) (spanEnd (b+1)) ∧
    ∀ g y, y ∈ block b → y ≠ r → U g y = if g = a ∧ r ≤ y then height b else 0

def level (b : ℕ) (U : G → ℝ → ℝ) (g : G) (y : ℝ) : ℝ :=
  (Fintype.card G : ℝ) * U g y / height b

def draw (b : ℕ) (U : G → ℝ → ℝ) (a : G) (t : ℝ) (g : G) (y : ℝ) : ℝ :=
  if y ∈ block b then
    (if g = a then (if t ≤ level b U a y then height b else 0) else 0)
  else U g y

theorem other (hne : c ≠ b) (a : G) (t : ℝ) (g : G) {y : ℝ} (hy : y ∈ block c) :
    draw b U a t g y = U g y :=
  if_neg (fun h => hne (Mix.unique hy h))

theorem Small.draw (h : Small c U) (hne : c ≠ b) (a : G) (t : ℝ) :
    Small c (Mix.draw b U a t) := by
  intro g y hy
  rw [other hne _ _ _ hy]
  exact h g y hy

theorem Fixed.draw (h : Fixed c U) (hne : c ≠ b) (a : G) (t : ℝ) :
    Fixed c (Mix.draw b U a t) := by
  obtain ⟨g,r,hr,hg⟩ := h
  refine ⟨g,r,hr,fun k y hy hne' => ?_⟩
  rw [other hne _ _ _ hy]
  exact hg k y hy hne'

theorem level_mono (h : Test m U) (hb : b < m) (a : G) :
    MonotoneOn (level b U a) (block b) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((h.2 b hb a).1 hx hy hxy) (Nat.cast_nonneg _)) (ht_pos b).le

theorem draw_test (h : Test m U) (hb : b < m) (a : G) (t : ℝ) :
    Test m (draw b U a t) := by
  refine ⟨?_,?_⟩
  · intro g y hy
    rw [draw, if_neg (fun h' => hy (inside hb h'))]
    exact h.1 g y hy
  intro c hc g
  by_cases hcb : c = b
  · subst c
    have hh := ht_pos b
    constructor
    · intro x hx y hy hxy
      rw [draw,draw,if_pos hx,if_pos hy]
      by_cases he : g = a
      · rw [if_pos he, if_pos he]
        by_cases htx : t ≤ level b U a x
        · simp only [if_pos htx, if_pos (htx.trans (level_mono h hb a hx hy hxy)), le_refl]
        · rw [if_neg htx]
          split <;> linarith
      · simp only [if_neg he,le_refl]
    · intro y hy
      rw [draw,if_pos hy]
      split_ifs <;> constructor <;> linarith
  · constructor
    · intro x hx y hy hxy
      rw [other hcb _ _ _ hx, other hcb _ _ _ hy]
      exact (h.2 c hc g).1 hx hy hxy
    · intro y hy
      rw [other hcb _ _ _ hy]
      exact (h.2 c hc g).2 y hy

theorem draw_fixed (h : Test m U) (hb : b < m) (a : G) (t : ℝ) :
    Fixed b (draw b U a t) := by
  let S := insert (spanEnd (b+1)) {y | y ∈ block b ∧ t ≤ level b U a y}
  have hs : S.Nonempty := ⟨_, mem_insert _ _⟩
  have hl : ∀ y ∈ S, spanEnd b ≤ y := by
    intro y hy
    rcases hy with rfl | hy
    · exact span_mono (Nat.le_succ _)
    · exact hy.1.1
  have hbb : BddBelow S := ⟨_,hl⟩
  refine ⟨a,sInf S,⟨le_csInf hs hl, csInf_le hbb (mem_insert _ _)⟩,?_⟩
  intro g y hy hne
  have heq : t ≤ level b U a y ↔ sInf S ≤ y := by
    constructor
    · intro ht
      exact csInf_le hbb (Or.inr ⟨hy,ht⟩)
    · intro hr
      obtain ⟨z,hz,hzy⟩ := exists_lt_of_csInf_lt hs (lt_of_le_of_ne hr (Ne.symm hne))
      rcases hz with rfl | hz
      · exact (hy.2.not_ge hzy.le).elim
      · exact hz.2.trans (level_mono h hb a hz.1 hy hzy.le)
  by_cases he : g = a <;> simp [draw,hy,he,heq]

theorem draw_meas {α : Type} [MeasurableSpace α] {t y : α → ℝ}
    (h : Test m U) (ht : Measurable t) (hy : Measurable y) (a g : G) :
    Measurable fun p => draw b U a (t p) g (y p) := by
  have hl : Measurable fun p => level b U a (y p) :=
    (measurable_const.mul ((h.meas a).comp hy)).div_const _
  have hi : Measurable fun p => if g = a then
      (if t p ≤ level b U a (y p) then height b else 0) else 0 := by
    by_cases he : g = a
    · simp only [if_pos he]
      exact Measurable.piecewise (measurableSet_le ht hl) measurable_const measurable_const
    · simp only [if_neg he]
      exact measurable_const
  exact Measurable.piecewise (hy (show MeasurableSet (block b) from measurableSet_Ico))
    hi ((h.meas g).comp hy)

/-- 例外点经任意给定的平移后仍是零测集。 -/
def Same (U V : G → ℝ → ℝ) : Prop :=
  ∀ x : ℝ, ∀ᵐ y : ℝ, ∀ g, U g (y-x) = V g (y-x)

theorem simple_ae (h : Test m U) (hf : ∀ b < m, Fixed b U) :
    ∃ V, Simple m V ∧ Same U V := by
  have hh : ∀ i : Fin m, Fixed i.val U := fun i => hf _ i.isLt
  unfold Fixed at hh
  choose a r hr he using hh
  let V := fun g : G => fun y : ℝ => ∑ i : Fin m,
    if y ∈ block i.val ∧ g = a i ∧ r i ≤ y then height i.val else 0
  have hv (i : Fin m) (g : G) (y : ℝ) (hy : y ∈ block i.val) :
      V g y = if g = a i ∧ r i ≤ y then height i.val else 0 := by
    unfold V
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [hy]
    · intro j _ hne
      exact if_neg (fun p => hne (Fin.ext (Mix.unique p.1 hy)))
  have hz : Supported m V := by
    intro g y hy
    exact Finset.sum_eq_zero (fun i _ => if_neg (fun p => hy (inside i.isLt p.1)))
  refine ⟨V,⟨hz,fun b hb => ⟨a ⟨b,hb⟩,r ⟨b,hb⟩,hr _,hv ⟨b,hb⟩⟩⟩,?_⟩
  intro x
  have ha : ∀ᵐ y : ℝ, ∀ i, y ≠ r i + x := by
    apply ae_all_iff.mpr
    intro i
    rw [ae_iff]
    simp
  filter_upwards [ha] with y hy
  intro g
  by_cases hxy : y-x ∈ Ico 0 (spanEnd m)
  · obtain ⟨b,hb,hyb⟩ := cover hxy
    let i : Fin m := ⟨b,hb⟩
    exact (he i g _ hyb (fun e => hy i (sub_eq_iff_eq_add.mp e))).trans (hv i g _ hyb).symm
  · rw [h.1 g _ hxy,hz g _ hxy]

theorem Same.mass_eq (h : Same U V) (t : ℝ) : mass U t = mass V t := by
  apply integral_congr_ae
  filter_upwards [h 0] with y hy
  simp only [sub_zero] at hy
  simp only [hy]

theorem Same.main_eq (h : Same U V) : main U = main V := by
  rw [main, main, h.mass_eq, h.mass_eq]

theorem Same.charge_eq {ι : Type} (h : Same U V) (s : Finset ι) (w x : ι → ℝ) (σ : ι → G) :
    charge s w x σ U = charge s w x σ V := by
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun z : ℝ => w i * z)
  apply integral_congr_ae
  filter_upwards [h 0,h (x i)] with y hy hx
  simp only [sub_zero] at hy
  simp only [pair,hy,hx]

end Goldbach.Triangle.Phase.Mix
end
end FileScalarStep

section FileScalarMean
/-!
# 一次抽取的均值

标签按计数测度求和，阈值在单位区间上积分。把除以群阶移到等式右侧，
因此线性运算只需要有限和及 Bochner 积分的线性。
-/
noncomputable section
namespace Goldbach.Triangle.Phase.Mix
open MeasureTheory Set Function
open scoped Classical

abbrev coin := volume.restrict (Icc (0 : ℝ) 1)

variable {G : Type} [Group G] [Fintype G] {m b : ℕ} {U : G → ℝ → ℝ}

def Mean (f : G → ℝ → ℝ) (v : ℝ) : Prop :=
  (∀ a, Integrable (f a) coin) ∧
  (∑ a, ∫ t, f a t ∂coin) = (Fintype.card G : ℝ) * v

theorem coin_const (v : ℝ) : (∫ _ : ℝ, v ∂coin) = v := by
  rw [coin,setIntegral_const,Real.volume_real_Icc_of_le zero_le_one,sub_zero,one_smul]

namespace Mean

variable {f k : G → ℝ → ℝ} {v w : ℝ}

theorem const (G : Type) [Fintype G] (v : ℝ) : Mean (fun (_ : G) _ => v) v := by
  refine ⟨fun _ => integrable_const v, ?_⟩
  simp only [coin_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

omit [Group G] in
theorem mul_const (h : Mean f v) (c : ℝ) : Mean (fun a t => f a t * c) (v*c) := by
  refine ⟨fun a => (h.1 a).mul_const c, ?_⟩
  simp only [integral_mul_const, ← Finset.sum_mul, h.2, mul_assoc]

omit [Group G] in
theorem const_mul (h : Mean f v) (c : ℝ) : Mean (fun a t => c * f a t) (c*v) := by
  simpa only [mul_comm c] using h.mul_const c

omit [Group G] in
theorem add (h : Mean f v) (h' : Mean k w) :
    Mean (fun a t => f a t + k a t) (v+w) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), ?_⟩
  simp_rw [fun a => integral_add (h.1 a) (h'.1 a)]
  rw [Finset.sum_add_distrib,h.2,h'.2,mul_add]

omit [Group G] in
theorem sub (h : Mean f v) (h' : Mean k w) :
    Mean (fun a t => f a t - k a t) (v-w) := by
  refine ⟨fun a => (h.1 a).sub (h'.1 a), ?_⟩
  simp_rw [fun a => integral_sub (h.1 a) (h'.1 a)]
  rw [Finset.sum_sub_distrib,h.2,h'.2,mul_sub]

omit [Group G] in
theorem sum {ι : Type} (s : Finset ι) {F : ι → G → ℝ → ℝ} {V : ι → ℝ}
    (h : ∀ i ∈ s, Mean (F i) (V i)) :
    Mean (fun a t => ∑ i ∈ s, F i a t) (∑ i ∈ s, V i) := by
  have hi (a : G) : ∀ i ∈ s, Integrable (F i a) coin := fun i hi => (h i hi).1 a
  refine ⟨fun a => integrable_finsetSum s (hi a),?_⟩
  simp_rw [fun a => integral_finsetSum s (hi a)]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2

theorem le (h : Mean f v) (h' : Mean k w) (hk : ∀ a t, f a t ≤ k a t) : v ≤ w := by
  have hp : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  rw [← h.2,← h'.2]
  exact Finset.sum_le_sum fun a _ => integral_mono (h.1 a) (h'.1 a) (hk a)

omit [Group G] in
theorem integrate {F : G → ℝ → ℝ → ℝ} {V : ℝ → ℝ}
    (hi : ∀ a, Integrable (uncurry (F a)) (coin.prod volume))
    (h : ∀ y, Mean (fun a t => F a t y) (V y)) :
    Mean (fun a t => ∫ y, F a t y) (∫ y, V y) := by
  refine ⟨fun a => (hi a).integral_prod_left,?_⟩
  simp_rw [fun a => integral_integral_swap (hi a)]
  have hr (a : G) : Integrable (fun y => ∫ t, F a t y ∂coin) := (hi a).integral_prod_right
  rw [← integral_finsetSum _ (fun a _ => hr a),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => (h y).2)

end Mean

theorem coin_cut {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (v : ℝ) :
    Integrable (fun t => if t ≤ z then v else 0) coin ∧
    (∫ t, (if t ≤ z then v else 0) ∂coin) = z*v := by
  have he : (fun t => if t ≤ z then v else 0) = (Iic z).indicator (fun _ => v) := by
    funext t
    by_cases ht : t ≤ z <;> simp [indicator,ht]
  have hs : Iic z ∩ Icc 0 1 = Icc 0 z := by
    ext t
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hz.2⟩⟩
  rw [he]
  refine ⟨(integrable_const v).indicator measurableSet_Iic, ?_⟩
  rw [integral_indicator measurableSet_Iic,coin,Measure.restrict_restrict measurableSet_Iic,
    hs,setIntegral_const,Real.volume_real_Icc_of_le hz.1,sub_zero,smul_eq_mul]

theorem draw_mean (h : Test m U) (hs : Small b U) (g : G) (y : ℝ) :
    Mean (fun a t => draw b U a t g y) (U g y) := by
  by_cases hy : y ∈ block b
  · have hl : level b U g y ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (h.bounds g y).1) (ht_pos b).le,
        (div_le_one (ht_pos b)).mpr (hs g y hy)⟩
    have hc := coin_cut hl (height b)
    have he (t : ℝ) : draw b U g t g y = if t ≤ level b U g y then height b else 0 := by
      rw [draw,ite_eq_left hy,ite_eq_left rfl]
    constructor
    · intro a
      by_cases ha : g = a
      · subst a
        simpa only [he] using hc.1
      · simpa only [draw,ite_eq_left hy,ite_eq_right ha] using
          (integrable_const (μ := coin) (0:ℝ))
    · rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
      · simp only [he]
        rw [hc.2, level, div_mul_cancel₀ _ (ht_pos b).ne']
      · intro a _ hne
        simp [draw,hy,Ne.symm hne]
  · simpa only [draw,ite_eq_right hy] using Mean.const G (U g y)

/-- 异块条件在半开区间上逐点成立，包括刚好等于一个块宽的延迟。 -/
theorem separate {x y : ℝ} (hx : Real.log 2 ≤ x) (hy : y ∈ block b) : y-x ∉ block b := by
  intro hz
  have he := hy.2
  rw [span_add] at he
  linarith [hz.1]

theorem one_product (h : Test m U) (hs : Small b U) (g k : G) (x y : ℝ)
    (hx : Real.log 2 ≤ x) :
    Mean (fun a t => draw b U a t g (y-x) * draw b U a t k y) (U g (y-x) * U k y) := by
  by_cases hy : y ∈ block b
  · have e (a : G) (t : ℝ) : draw b U a t g (y-x) = U g (y-x) :=
      ite_eq_right (separate hx hy)
    simp_rw [e]
    exact (draw_mean h hs k y).const_mul _
  · have e (a : G) (t : ℝ) : draw b U a t k y = U k y := ite_eq_right hy
    simp_rw [e]
    exact (draw_mean h hs g (y-x)).mul_const _

theorem mass_mean (h : Test m U) (hb : b < m) (hs : Small b U) {r : ℝ} (hr : 0 ≤ r) :
    Mean (fun a t => mass (draw b U a t) r) (mass U r) := by
  refine Mean.integrate (F := fun a t => row (draw b U a t) r) (V := row U r) ?_ ?_
  · intro a
    have hm : Measurable (fun p : ℝ × ℝ => row (draw b U a p.1) r p.2) :=
      row_meas (V := fun p : ℝ × ℝ => draw b U a p.1) measurable_snd
        (draw_meas h measurable_fst measurable_snd a) r
    exact ((cap_int m (Fintype.card G * (4 * height m))).comp_snd coin).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun p => (draw_test h hb a p.1).row_cap hr p.2)
  · intro y
    exact (Mean.sum Finset.univ (F := fun g a t => draw b U a t g y)
      (V := fun g => U g y) (fun g _ => draw_mean h hs g y)).mul_const _

theorem paired_mean (h : Test m U) (hb : b < m) (hs : Small b U) (σ : G) {x : ℝ}
    (hx : Real.log 2 ≤ x) :
    Mean (fun a t => paired (draw b U a t) σ x) (paired U σ x) := by
  refine Mean.integrate (F := fun a t => pair (draw b U a t) σ x) (V := pair U σ x) ?_ ?_
  · intro a
    have hm : Measurable (fun p : ℝ × ℝ => pair (draw b U a p.1) σ x p.2) :=
      pair_meas (V := fun p : ℝ × ℝ => draw b U a p.1) measurable_snd σ x
        (draw_meas h measurable_fst measurable_snd a)
        (draw_meas h measurable_fst (measurable_snd.sub measurable_const) a)
    exact ((cap_int m (Fintype.card G * ((4 * height m) * (4 * height m)))).comp_snd coin).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun p => (draw_test h hb a p.1).pair_cap σ x p.2)
  · intro y
    exact (Mean.sum Finset.univ
      (F := fun g a t => draw b U a t g (y-x) * draw b U a t (σ*g) y)
      (V := fun g => U g (y-x) * U (σ*g) y)
      (fun g _ => one_product h hs g (σ*g) x y hx)).mul_const _

theorem charge_mean {ι : Type} (h : Test m U) (hb : b < m) (hs : Small b U)
    {s : Finset ι} (w : ι → ℝ) {x : ι → ℝ} (σ : ι → G)
    (hx : ∀ i ∈ s, Real.log 2 ≤ x i) :
    Mean (fun a t => charge s w x σ (draw b U a t)) (charge s w x σ U) :=
  Mean.sum s (F := fun i a t => w i * paired (draw b U a t) (σ i) (x i))
    (V := fun i => w i * paired U (σ i) (x i))
    (fun i hi => (paired_mean h hb hs (σ i) (hx i hi)).const_mul _)

end Goldbach.Triangle.Phase.Mix
end
end FileScalarMean

section FileScalarCost
/-!
# 同一块造成的二次余量

抽取前，未处理块上所有标签的总高度至多为 H。抽取后只留一个标签，
总高度仍至多为 H。因此两质量增量之积的估计不再引入任何群阶因子。
-/
noncomputable section
namespace Goldbach.Triangle.Phase.Mix
open MeasureTheory Set
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {m b : ℕ} {U : G → ℝ → ℝ}

theorem small_total (hs : Small b U) {y : ℝ} (hy : y ∈ block b) :
    (∑ g, U g y) ≤ height b := by
  have hp : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _g : G, height b := Finset.sum_le_sum (fun g _ => hs g y hy)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

omit [Group G] in
theorem drawn_total (a : G) (t : ℝ) {y : ℝ} (hy : y ∈ block b) :
    (∑ g, draw b U a t g y) ≤ height b := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [draw,ite_eq_left hy,ite_eq_left rfl]
    split
    · exact le_rfl
    · exact (ht_pos b).le
  · intro g _ hne
    rw [draw,ite_eq_left hy,ite_eq_right hne]

theorem row_delta (h : Test m U) (hb : b < m) (hs : Small b U) (a : G) (t : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (y : ℝ) :
    |row (draw b U a t) r y - row U r y| ≤
      (block b).indicator (fun _ => height b * Real.exp (-r * spanEnd b)) y := by
  by_cases hy : y ∈ block b
  · have hl : 0 ≤ ∑ g, U g y := Finset.sum_nonneg fun g _ => (h.bounds g y).1
    have hv : 0 ≤ ∑ g, draw b U a t g y :=
      Finset.sum_nonneg fun g _ => ((draw_test h hb a t).bounds g y).1
    have hd : |(∑ g, draw b U a t g y) - ∑ g, U g y| ≤ height b :=
      abs_le.mpr ⟨by linarith [small_total hs hy], by linarith [drawn_total (U := U) a t hy]⟩
    rw [indicator_of_mem hy,row,row,← sub_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hd
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy.1 (neg_nonpos.mpr hr)))
      (Real.exp_pos _).le (ht_pos b).le
  · simp [row,draw,hy,indicator]

theorem mass_delta (h : Test m U) (hb : b < m) (hs : Small b U) (a : G) (t : ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    |mass (draw b U a t) r - mass U r| ≤ Real.log 2 * (height b * Real.exp (-r * spanEnd b)) := by
  let B := height b * Real.exp (-r * spanEnd b)
  have hm : MeasurableSet (block b) := measurableSet_Ico
  have hi : Integrable ((block b).indicator (fun _ => B)) := by
    rw [integrable_indicator_iff hm]
    exact integrableOn_const (by rw [block,Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hv := (draw_test h hb a t).row_int hr
  have hu := h.row_int hr
  change |(∫ y, row (draw b U a t) r y) - ∫ y, row U r y| ≤ _
  rw [← integral_sub hv hu]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hv.sub hu).abs hi
    (row_delta h hb hs a t hr)).trans ?_)
  rw [integral_indicator hm,setIntegral_const,block,
    Real.volume_real_Ico_of_le (span_mono (Nat.le_succ _)),span_add,add_sub_cancel_left,smul_eq_mul]

theorem ht_sq (b : ℕ) : height b * height b * Real.exp (-spanEnd b) ≤ 4 := by
  have he : Real.exp (spanEnd b) = (2:ℝ)^b := by
    rw [spanEnd,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [Real.exp_neg,he,← div_eq_mul_inv,div_le_iff₀ (by positivity),height,← pow_add]
  calc
    _ ≤ (2:ℝ)^(b+2) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [pow_add]; ring

theorem same_block (h : Test m U) (hb : b < m) (hs : Small b U) (a : G) (t : ℝ) :
    (mass (draw b U a t) 0 - mass U 0) * (mass (draw b U a t) 1 - mass U 1)
      ≤ 4 * Real.log 2 := by
  have h0 := mass_delta h hb hs a t (le_refl 0)
  have h1 := mass_delta h hb hs a t zero_le_one
  rw [neg_zero,zero_mul,Real.exp_zero,mul_one] at h0
  rw [neg_one_mul] at h1
  have hl : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul h0 h1 (abs_nonneg _) (mul_nonneg log_pos.le (ht_pos b).le)).trans ?_
  calc
    _ = (height b * height b * Real.exp (-spanEnd b)) * (Real.log 2 * Real.log 2) := by ring
    _ ≤ _ := mul_le_mul (ht_sq b) (mul_le_of_le_one_right log_pos.le hl)
      (mul_nonneg log_pos.le log_pos.le) (by norm_num)

end Goldbach.Triangle.Phase.Mix
end
end FileScalarCost

section FileScalarMix
/-!
# 从单标签右尾上界到逐块单调测试的上界

由高到低安排未抽取的块数作归纳。每次只对质量乘积的一阶部分求平均，
其余部分由 same_block 逐样本估计。权重 w 可以是有符号的实数。
-/
noncomputable section
namespace Goldbach.Triangle.Phase
open MeasureTheory Set
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {ι : Type} {s : Finset ι}
  {w x : ι → ℝ} {σ : ι → G} {m b : ℕ} {C : ℝ} {U : G → ℝ → ℝ}

namespace Mix

/-- 向一个尚未处理的块传递上界。 -/
theorem one_bound (h : Test m U) (hb : b < m) (hs : Small b U)
    (hx : ∀ i ∈ s, Real.log 2 ≤ x i) {K : ℝ}
    (hk : ∀ a t, charge s w x σ (draw b U a t) - main (draw b U a t) ≤ K) :
    charge s w x σ U - main U ≤ K + 4 * Real.log 2 / (Fintype.card G : ℝ) := by
  let n := (Fintype.card G : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have h0 := (mass_mean h hb hs (le_refl 0)).mul_const (mass U 1 / n)
  have h1 := (mass_mean h hb hs zero_le_one).mul_const (mass U 0 / n)
  have hl := ((charge_mean h hb hs w σ hx).sub h0).sub h1
  have he : charge s w x σ U - mass U 0 * (mass U 1/n) - mass U 1 * (mass U 0/n) ≤
      K + (4 * Real.log 2 - mass U 0 * mass U 1) / n := by
    apply hl.le (Mean.const G _)
    intro a t
    let V := draw b U a t
    calc
      _ = charge s w x σ V - main V +
          ((mass V 0 - mass U 0) * (mass V 1 - mass U 1) - mass U 0 * mass U 1) / n := by
            unfold main V n
            ring
      _ ≤ _ := add_le_add (hk a t)
        (div_le_div_of_nonneg_right (sub_le_sub (same_block h hb hs a t) le_rfl) hn)
  calc
    _ = charge s w x σ U - mass U 0 * (mass U 1/n) - mass U 1 * (mass U 0/n) +
        mass U 0 * mass U 1 / n := by unfold main n; ring
    _ ≤ _ := (add_le_add he (le_refl (mass U 0 * mass U 1 / n))).trans_eq (by unfold n; ring)

/-- k 是尚未抽取的低端块数。k=0 时只需清除有限个端点。 -/
theorem iterate (hx : ∀ i ∈ s, Real.log 2 ≤ x i)
    (hS : ∀ F, Simple m F → charge s w x σ F - main F ≤ C*m) (k : ℕ) (hk : k ≤ m) :
    ∀ V, Test m V → (∀ j < k, Small j V) → (∀ j, k ≤ j → j < m → Fixed j V) →
      charge s w x σ V - main V ≤ C*m + k * (4 * Real.log 2 / (Fintype.card G : ℝ)) := by
  induction k with
  | zero =>
    intro V hv _ hf
    obtain ⟨F,hF,he⟩ := simple_ae hv (fun j hj => hf j (Nat.zero_le _) hj)
    rw [he.charge_eq,he.main_eq,Nat.cast_zero,zero_mul,add_zero]
    exact hS F hF
  | succ b ih =>
    intro V hv hs hf
    have hb : b < m := hk
    have htop := hs b (Nat.lt_succ_self _)
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    apply one_bound hv hb htop hx
    intro a t
    refine ih hb.le _ (draw_test hv hb a t) ?_ ?_
    · intro j hj
      exact (hs j (Nat.lt_succ_of_lt hj)).draw hj.ne a t
    · intro j hj hjm
      rcases hj.eq_or_lt with he | he
      · subst j
        exact draw_fixed hv hb a t
      · exact (hf j he hjm).draw he.ne' a t

def scale (d : ℝ) (U : G → ℝ → ℝ) : G → ℝ → ℝ := fun g y => d * U g y

omit [Group G] in
theorem mass_scale (d : ℝ) (U : G → ℝ → ℝ) (r : ℝ) :
    mass (scale d U) r = d * mass U r := by
  unfold mass scale
  simp_rw [← Finset.mul_sum,mul_assoc]
  rw [integral_const_mul]

theorem paired_scale (d : ℝ) (U : G → ℝ → ℝ) (g : G) (z : ℝ) :
    paired (scale d U) g z = (d*d) * paired U g z := by
  have he : pair (scale d U) g z = fun y => (d*d) * pair U g z y := by
    funext y
    unfold pair scale
    rw [← mul_assoc (d*d),Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [paired,paired,he,integral_const_mul]

theorem difference_scale (s : Finset ι) (w x : ι → ℝ) (σ : ι → G)
    (d : ℝ) (U : G → ℝ → ℝ) :
    charge s w x σ (scale d U) - main (scale d U) =
      (d*d) * (charge s w x σ U - main U) := by
  rw [mul_sub,charge,charge,Finset.mul_sum,main,main,mass_scale,mass_scale]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => by rw [paired_scale]; ring)
  · ring

theorem normalize (h : Test m U) :
    let d := (4 * (Fintype.card G : ℝ))⁻¹
    Test m (scale d U) ∧ ∀ b < m, Small b (scale d U) := by
  let n := (Fintype.card G : ℝ)
  have hn : 1 ≤ n := by
    change (1:ℝ) ≤ (Fintype.card G : ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)
  have hn' : 0 < 4*n := by linarith
  let d := (4*n)⁻¹
  have hd : 0 < d := inv_pos.mpr hn'
  have hd' : d ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have he : n * d * 4 = 1 := by
    rw [show n * d * 4 = (4*n) * d by ring]
    exact mul_inv_cancel₀ hn'.ne'
  constructor
  · refine ⟨?_,?_⟩
    · intro g y hy
      rw [scale,h.1 _ _ hy,mul_zero]
    intro j hj g
    constructor
    · intro y hy z hz hyz
      exact mul_le_mul_of_nonneg_left ((h.2 j hj g).1 hy hz hyz) hd.le
    · intro y hy
      obtain ⟨hl,hu⟩ := (h.2 j hj g).2 y hy
      exact ⟨mul_nonneg hd.le hl,(mul_le_of_le_one_left hl hd').trans hu⟩
  · intro j hj g y hy
    change n * (d * U g y) ≤ _
    calc
      _ ≤ n * (d * (4 * height j)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((h.2 j hj g).2 y hy).2 hd.le) (zero_le_one.trans hn)
      _ = (n*d*4) * height j := by ring
      _ = _ := by rw [he,one_mul]

/-- 把单标签常数换算到上界为四倍块高的测试。 -/
def loss (G : Type) [Fintype G] (C : ℝ) : ℝ :=
  (4 * (Fintype.card G : ℝ))^2 * (C + 4 * Real.log 2 / (Fintype.card G : ℝ))

end Mix

open Mix

theorem Test.mix_bound (h : Test m U) (hx : ∀ i ∈ s, Real.log 2 ≤ x i)
    (hS : ∀ F, Simple m F → charge s w x σ F - main F ≤ C*m) :
    charge s w x σ U - main U ≤ loss G C * m := by
  let p := 4 * (Fintype.card G : ℝ)
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : p ≠ 0 := (mul_pos (by norm_num : (0:ℝ) < 4) hn).ne'
  obtain ⟨hv,hs⟩ := Mix.normalize h
  have hu := Mix.iterate hx hS m le_rfl (scale p⁻¹ U) hv hs (fun j hj hjm =>
    (hjm.not_ge hj).elim)
  rw [difference_scale] at hu
  have hu' := mul_le_mul_of_nonneg_left hu (sq_nonneg p)
  have he : p^2 * (p⁻¹ * p⁻¹) = 1 := by
    rw [← sq,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hp)]
  rw [← mul_assoc,he,one_mul] at hu'
  exact hu'.trans_eq (by unfold loss p; ring)

/-- 对任意有限延迟表，把 Simple 的上界传给 Test 并给出所有成对积分的可积性。
不需要权重非负，也允许 m=0。 -/
theorem simple_to_test (hC : 0 ≤ C) (hx : ∀ i ∈ s, Real.log 2 ≤ x i)
    (hS : ∀ F, Simple m F → charge s w x σ F - main F ≤ C*m) :
    0 ≤ loss G C ∧ ∀ U, Test m U → charge s w x σ U - main U ≤ loss G C * m ∧ Good U := by
  refine ⟨?_,fun _ h => ⟨h.mix_bound hx hS,h.good⟩⟩
  exact mul_nonneg (sq_nonneg _) (add_nonneg hC
    (div_nonneg (mul_nonneg (by norm_num) Mix.log_pos.le) (Nat.cast_nonneg _)))

end Goldbach.Triangle.Phase
end
end FileScalarMix

section FileGBMass
/-!
# 公共背景的加权质量

仅在有限三角形上换序。公共台阶修正截断端点，
其质量十分小，重叠延迟内只须控制上界。
-/

noncomputable section
namespace Goldbach.Arithmetic.Carry

open Real MeasureTheory Set

/-- 两条对角切片的换序公式，端点不要求任何连续性。 -/
theorem swap_triangle {f g : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hf : IntervalIntegrable f volume 0 z) (hg : IntervalIntegrable g volume 0 z) :
    (∫ y in (0:ℝ)..z, (∫ t in (0:ℝ)..y, f t) * g y) =
      ∫ t in (0:ℝ)..z, f t * ∫ y in t..z, g y := by
  let A := Ioc (0:ℝ) z
  let V := volume.restrict A
  let F (t y : ℝ) := if t < y then f t * g y else 0
  have hV : Integrable f V := hf.1
  have hW : Integrable g V := hg.1
  have hI : Integrable (Function.uncurry F) (V.prod V) := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    have he : Function.uncurry F =
        {p : ℝ × ℝ | p.1 < p.2}.indicator (fun z => f z.1 * g z.2) := by
      funext z
      simp [Function.uncurry, F, indicator]
    rw [he]
    exact (hV.mul_prod hW).indicator hs
  rw [intervalIntegral.integral_of_le hz, intervalIntegral.integral_of_le hz]
  calc
    _ = ∫ y, ∫ t, F t y ∂V ∂V := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y hy
      have he : Ioc 0 z ∩ Iio y = Ioo 0 y := by
        ext t
        exact ⟨fun ht => ⟨ht.1.1, ht.2⟩, fun ht => ⟨⟨ht.1, ht.2.le.trans hy.2⟩, ht.2⟩⟩
      have hF : (fun t => F t y) = (Iio y).indicator (fun t => f t * g y) := by
        funext t
        simp [F, indicator]
      change (∫ t in (0:ℝ)..y, f t) * g y = ∫ t in Ioc (0:ℝ) z, F t y
      rw [hF, setIntegral_indicator measurableSet_Iio, he,
        intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo, integral_mul_const]
    _ = ∫ t, ∫ y, F t y ∂V ∂V := (integral_integral_swap hI).symm
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have he : Ioc 0 z ∩ Ioi t = Ioc t z := by
        ext y
        exact ⟨fun hy => ⟨hy.2, hy.1.2⟩, fun hy => ⟨⟨ht.1.trans hy.1, hy.2⟩, hy.1⟩⟩
      have hF : (fun y => F t y) = (Ioi t).indicator (fun y => f t * g y) := by
        funext y
        simp [F, indicator]
      change (∫ y in Ioc (0:ℝ) z, F t y) = f t * ∫ y in t..z, g y
      rw [hF, setIntegral_indicator measurableSet_Ioi, he,
        intervalIntegral.integral_of_le ht.2, integral_const_mul]

theorem smooth_mass_identity {z : ℝ} (hz : 0 ≤ z) :
    (∫ y in (0:ℝ)..z, smooth y * exp (-y)) =
      2 * (∫ t in (0:ℝ)..z, digit t * exp (-t)) - 2 * exp (-z/2) * base z := by
  have he (y : ℝ) : smooth y * exp (-y) = base y * exp (-y/2) := by
    rw [smooth, mul_comm (exp _), mul_assoc, ← exp_add, show y/2 + -y = -y/2 by ring]
  have ha := swap_triangle hz (decay_integrable 0 z)
    (show IntervalIntegrable (fun y => exp (-y/2)) volume 0 z from
      Continuous.intervalIntegrable (by fun_prop) _ _)
  have hb (t : ℝ) :
      digit t * exp (-t/2) * (2*(exp (-t/2)-exp (-z/2))) =
        2 * (digit t * exp (-t)) - 2 * exp (-z/2) * (digit t * exp (-t/2)) := by
    have hk : exp (-t/2) * exp (-t/2) = exp (-t) := by rw [← exp_add]; ring_nf
    rw [← hk]
    ring
  have hi : IntervalIntegrable (fun t => digit t * exp (-t)) volume 0 z :=
    (digit_plain 0 z).mul_continuousOn (by fun_prop)
  simp only [int_decay, hb] at ha
  simp only [he, base]
  rw [ha, intervalIntegral.integral_sub (hi.const_mul 2)
    ((decay_integrable 0 z).const_mul (2 * exp (-z/2))), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

theorem smooth_mass_bound {z : ℝ} (hz : 0 ≤ z) :
    (∫ y in (0:ℝ)..z, smooth y * exp (-y)) ≤ 2 * log 2 := by
  rw [smooth_mass_identity hz]
  have h : 0 ≤ 2 * exp (-z/2) * base z :=
    mul_nonneg (by positivity) (base_nonneg _)
  linarith only [h, digit_mass_bound z]

def terminal (Y y : ℝ) : ℝ := if Y ≤ y then exp (Y/2) else 0

def raw (Y y : ℝ) : ℝ := smooth y + terminal Y y

def background (Y Z y : ℝ) : ℝ := if y < Z then raw Y y else 0

theorem terminal_nonneg (Y y : ℝ) : 0 ≤ terminal Y y := by
  unfold terminal
  split <;> positivity

theorem terminal_mono (Y : ℝ) : Monotone (terminal Y) := by
  intro x y h
  by_cases hx : Y ≤ x
  · simp [terminal, hx, hx.trans h]
  · rw [terminal, ite_eq_right hx]
    exact terminal_nonneg _ _

theorem raw_mono (Y : ℝ) : Monotone (raw Y) :=
  fun _ _ h => add_le_add (smooth_mono h) (terminal_mono Y h)

theorem raw_nonneg (Y y : ℝ) : 0 ≤ raw Y y :=
  by exact add_nonneg (smooth_nonneg y) (terminal_nonneg Y y)

theorem background_nonneg (Y Z y : ℝ) : 0 ≤ background Y Z y := by
  unfold background
  split
  · exact raw_nonneg _ _
  · exact le_rfl

theorem background_le (Y Z y : ℝ) : background Y Z y ≤ 3 * exp (y/2) := by
  have ht : terminal Y y ≤ exp (y/2) := by
    unfold terminal
    split
    · exact exp_le_exp.mpr (by linarith)
    · positivity
  unfold background raw
  split
  · linarith [smooth_le y]
  · positivity

theorem background_negative {Y y : ℝ} (hY : 0 ≤ Y) (hy : y < 0) (Z : ℝ) :
    background Y Z y = 0 := by
  simp [background, raw, terminal, smooth_zero hy.le, show ¬ Y ≤ y by linarith]

theorem background_high {Z y : ℝ} (hy : Z ≤ y) (Y : ℝ) :
    background Y Z y = 0 := ite_eq_right (not_lt.mpr hy)

theorem background_ge_smooth {Z y : ℝ} (hy : y < Z) (Y : ℝ) :
    smooth y ≤ background Y Z y := by
  rw [background, ite_eq_left hy, raw]
  exact le_add_of_nonneg_right (terminal_nonneg _ _)

theorem background_integrable (Y Z a b : ℝ) :
    IntervalIntegrable (background Y Z) volume a b := by
  have h : background Y Z = (Iio Z).indicator (raw Y) := by
    funext t
    simp [background, indicator]
  rw [h, intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp (raw_mono Y).intervalIntegrable).indicator measurableSet_Iio

theorem terminal_mass {Y Z : ℝ} (hY : 0 ≤ Y) (hz : Y ≤ Z) :
    (∫ y in (0:ℝ)..Z, terminal Y y * exp (-y)) ≤ exp (-Y/2) := by
  have hi (a b : ℝ) : IntervalIntegrable (fun y => terminal Y y * exp (-y)) volume a b :=
    (terminal_mono Y).intervalIntegrable.mul_continuousOn (by fun_prop)
  have hz₀ : (∫ y in (0:ℝ)..Y, terminal Y y * exp (-y)) = ∫ _ in (0:ℝ)..Y, (0:ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hY
    intro t ht
    simp [terminal, not_le.mpr ht.2]
  have hz₁ : (∫ y in Y..Z, terminal Y y * exp (-y)) =
      ∫ y in Y..Z, exp (Y/2) * exp (-y) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hz
    intro t ht
    simp [terminal, ht.1.le]
  have he := int_exp_slope (by norm_num : (-1:ℝ) ≠ 0) Y Z
  simp only [neg_one_mul, div_neg, div_one] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 Y) (hi Y Z), hz₀,
    intervalIntegral.integral_zero, zero_add, hz₁, intervalIntegral.integral_const_mul, he]
  have h : exp (Y/2) * exp (-Y) = exp (-Y/2) := by rw [← exp_add]; ring_nf
  linarith [show 0 ≤ exp (Y/2)*exp (-Z) by positivity]

theorem background_mass_bound {Y Z : ℝ} (hY : 0 ≤ Y) (hz : Y ≤ Z) :
    (∫ y in (0:ℝ)..Z, background Y Z y * exp (-y)) ≤ 2 * log 2 + exp (-Y/2) := by
  have he : (∫ y in (0:ℝ)..Z, background Y Z y * exp (-y)) =
      ∫ y in (0:ℝ)..Z, smooth y * exp (-y) + terminal Y y * exp (-y) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (hY.trans hz)
    intro t ht
    simp [background, ht.2, raw, add_mul]
  rw [he, intervalIntegral.integral_add
    (smooth_mono.intervalIntegrable.mul_continuousOn (by fun_prop))
    ((terminal_mono Y).intervalIntegrable.mul_continuousOn (by fun_prop))]
  exact add_le_add (smooth_mass_bound (hY.trans hz)) (terminal_mass hY hz)

open scoped ArithmeticFunction.vonMangoldt

/-- 平移一个延迟。积分原点向左延长时没有附加项。 -/
theorem shift_smooth {u : ℝ} (hu : 0 ≤ u) (y : ℝ) :
    smooth (y-u) = exp (y/2) * ∫ t in (0:ℝ)..y, digit (t-u) * exp (-t/2) := by
  have he : (∫ t in (0:ℝ)..y, digit (t-u) * exp (-(t-u)/2)) = base (y-u) := by
    have ht := intervalIntegral.integral_comp_sub_right
      (a := (0:ℝ)) (b := y) (fun t => digit t * exp (-t/2)) u
    rw [zero_sub, ← intervalIntegral.integral_add_adjacent_intervals
      (decay_integrable (-u) 0) (decay_integrable 0 (y-u))] at ht
    have hz := base_zero (neg_nonpos.mpr hu)
    rw [base, intervalIntegral.integral_symm, neg_eq_zero] at hz
    rw [hz, zero_add] at ht
    exact ht
  rw [smooth, ← he, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change exp ((y-u)/2) * (digit (t-u) * exp (-(t-u)/2)) =
    exp (y/2) * (digit (t-u) * exp (-t/2))
  rw [mul_left_comm, ← exp_add, mul_left_comm (exp _), ← exp_add]
  ring_nf

theorem first_moment {y : ℝ} (hy : 0 ≤ y) :
    (∫ t in (0:ℝ)..y, t * exp (-t/2)) ≤ 4 := by
  have he := swap_triangle hy (intervalIntegrable_const (c := (1:ℝ)))
    (show IntervalIntegrable (fun t => exp (-t/2)) volume 0 y from
      Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, one_mul, int_decay]
    at he
  rw [he]
  have ha := intervalIntegral.integral_mono_on hy
    (show IntervalIntegrable (fun t => 2 * (exp (-t/2) - exp (-y/2))) volume 0 y from
      Continuous.intervalIntegrable (by fun_prop) _ _)
    (show IntervalIntegrable (fun t => 2 * exp (-t/2)) volume 0 y from
      Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun t _ => by linarith [exp_pos (-y/2)])
  rw [intervalIntegral.integral_const_mul 2 (fun t => exp (-t/2)), int_decay,
    neg_zero, zero_div, exp_zero] at ha
  linarith [exp_pos (-y/2)]

theorem int_growth (y : ℝ) :
    (∫ t in (0:ℝ)..y, exp (t/2)) = 2*(exp (y/2)-1) := by
  rw [intervalIntegral.integral_comp_div exp (by norm_num : (2:ℝ) ≠ 0), integral_exp,
    zero_div, exp_zero, smul_eq_mul]

def lowerKernel (t : ℝ) := exp (t/2)*log 2 - (t*exp (-t/2) + 3*log 2*exp (-t/2))

theorem int_kernel {y : ℝ} (hy : 0 ≤ y) :
    2 * exp (y/2) * log 2 - (8 * log 2 + 4) ≤ ∫ t in (0:ℝ)..y, lowerKernel t := by
  have ih : IntervalIntegrable (fun t => exp (t/2)) volume 0 y :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have it : IntervalIntegrable (fun t => t*exp (-t/2)) volume 0 y :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have idc : IntervalIntegrable (fun t => exp (-t/2)) volume 0 y :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold lowerKernel
  rw [intervalIntegral.integral_sub (ih.mul_const (log 2)) (it.add (idc.const_mul (3*log 2))),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_add it (idc.const_mul (3*log 2)),
    intervalIntegral.integral_const_mul, int_growth, int_decay, neg_zero, zero_div, exp_zero]
  linarith only [first_moment hy, mul_nonneg log_two_pos.le (exp_pos (-y/2)).le]

def smoothedTerm (d : ℕ) (t : ℝ) : ℝ := Λ d * (digit (t-log d) * exp (-t/2))

theorem term_integrable (d : ℕ) (y : ℝ) :
    IntervalIntegrable (smoothedTerm d) volume 0 y :=
  ((digit_integrable 0 y (log d)).mul_continuousOn
    (show ContinuousOn (fun t => exp (-t/2)) (Set.uIcc 0 y) from by fun_prop)).const_mul (Λ d)

theorem kernel_lower {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : ⌊exp t⌋₊ ≤ m) :
    lowerKernel t ≤ ∑ d ∈ Finset.Icc 1 m, smoothedTerm d t := by
  have hh := mul_le_mul_of_nonneg_right (convolution_lower ht hm) (exp_pos (-t/2)).le
  have he : exp t * exp (-t/2) = exp (t/2) := by rw [← exp_add]; ring_nf
  rw [Finset.sum_mul] at hh
  simp only [smoothedTerm, ← mul_assoc]
  unfold lowerKernel
  linarith only [hh, congrArg (fun x => x * log 2) he]

/-- 在任意给定的有限窗内成立，冯芒戈尔特权不需任何素数分布定理。 -/
theorem smooth_convolution {y : ℝ} (hy : 0 ≤ y) {m : ℕ} (hm : ⌊exp y⌋₊ ≤ m) :
    2 * exp y * log 2 - (8 * log 2 + 4) * exp (y/2) ≤
      ∑ d ∈ Finset.Icc 1 m, Λ d * smooth (y-log d) := by
  have hs : IntervalIntegrable
      (fun t => ∑ d ∈ Finset.Icc 1 m, smoothedTerm d t) volume 0 y := by
    have he : (fun t => ∑ d ∈ Finset.Icc 1 m, smoothedTerm d t) =
        ∑ d ∈ Finset.Icc 1 m, smoothedTerm d := by
      funext t
      rw [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum (Finset.Icc 1 m) (fun i _ => term_integrable i y)
  have he := intervalIntegral.integral_mono_on hy
    (show IntervalIntegrable lowerKernel volume 0 y from
      Continuous.intervalIntegrable (by unfold lowerKernel; fun_prop) _ _) hs
    (fun t ht => kernel_lower ht.1 ((Nat.floor_mono (exp_le_exp.mpr ht.2)).trans hm))
  rw [intervalIntegral.integral_finsetSum (f := smoothedTerm) (fun d _ => term_integrable d y)] at he
  have hc := mul_le_mul_of_nonneg_left ((int_kernel hy).trans he) (exp_pos (y/2)).le
  rw [Finset.mul_sum] at hc
  have hsq : exp (y/2) * exp (y/2) = exp y := by rw [← exp_add]; ring_nf
  calc
    _ = exp (y/2) * (2 * exp (y/2) * log 2 - (8 * log 2 + 4)) := by
      rw [← hsq]
      ring
    _ ≤ _ := hc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd' : (1:ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      unfold smoothedTerm
      rw [intervalIntegral.integral_const_mul, shift_smooth (log_nonneg hd') y, mul_left_comm]

/-! ## 删去有限组底素数，每个底素数一次处理全部幂 -/

def lag (q : ℕ × ℕ) := (q.2 : ℝ) * log q.1

def powerIndex (q : ℕ × ℕ) := q.1 ^ q.2

def Covers (K : ℕ) (Z : ℝ) (s : Finset (ℕ × ℕ)) : Prop :=
  ∀ q : ℕ × ℕ, q ∈ s ↔ q.1.Prime ∧ K < q.1 ∧ 1 ≤ q.2 ∧ lag q ≤ Z

def excluded (K : ℕ) := (Finset.Icc 1 K).filter Nat.Prime
def deleted (K m : ℕ) : Finset (ℕ × ℕ) := excluded K ×ˢ Finset.Icc 1 m
def attenuation (p : ℕ) := exp (-log p/2)
def fee (K : ℕ) := ∑ p ∈ excluded K, 2 * log p / (1-attenuation p)

theorem log_prime_pos {p : ℕ} (hp : p.Prime) : 0 < log p :=
  log_pos (by exact_mod_cast hp.one_lt)

theorem lag_pos {q : ℕ × ℕ} (hp : q.1.Prime) (hj : 1 ≤ q.2) : 0 < lag q :=
  mul_pos (Nat.cast_pos.mpr hj) (log_prime_pos hp)

theorem lag_eq_log (q : ℕ × ℕ) : lag q = log (powerIndex q) := by
  rw [lag, powerIndex, Nat.cast_pow, log_pow]

theorem attenuation_lt {p : ℕ} (hp : p.Prime) : attenuation p < 1 :=
  exp_lt_one_iff.mpr (by linarith [log_prime_pos hp])

theorem fee_nonneg (K : ℕ) : 0 ≤ fee K := by
  refine Finset.sum_nonneg fun p hp => ?_
  have h := (Finset.mem_filter.mp hp).2
  exact div_nonneg (mul_nonneg (by norm_num) (log_prime_pos h).le)
    (sub_nonneg.mpr (attenuation_lt h).le)

theorem geometric_loss {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (attenuation p)^j) ≤ 1 / (1-attenuation p) := by
  have ha : 0 ≤ attenuation p := (exp_pos _).le
  have hi : Finset.Icc 1 m ⊆ Finset.range (m+1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  apply (Finset.sum_le_sum_of_subset_of_nonneg hi
    (fun j _ _ => pow_nonneg ha j)).trans
  rw [le_div_iff₀ (sub_pos.mpr (attenuation_lt hp)), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg ha _)

theorem excluded_bound (K m : ℕ) (y : ℝ) :
    ∑ q ∈ deleted K m, log q.1 * smooth (y-lag q) ≤ fee K * exp (y/2) := by
  rw [deleted, Finset.sum_product, fee, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  have hl := (log_prime_pos h).le
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 m, (2 * log p * exp (y/2)) * (attenuation p)^j := by
      apply Finset.sum_le_sum
      intro j _
      apply (mul_le_mul_of_nonneg_left (smooth_le _) hl).trans
      have he : exp ((y-lag (p,j))/2) = exp (y/2) * (attenuation p)^j := by
        rw [attenuation, ← exp_nat_mul, ← exp_add]
        simp only [lag]
        ring_nf
      rw [he]
      apply le_of_eq
      ring
    _ ≤ 2 * log p / (1-attenuation p) * exp (y/2) := by
      rw [← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (geometric_loss h m)
        (show 0 ≤ 2 * log p * exp (y/2) by positivity)).trans
      exact le_of_eq (by ring)

theorem covered_bound {K : ℕ} {Z : ℝ} {s : Finset (ℕ × ℕ)} (hs : Covers K Z s)
    {y : ℝ} (hZ : y ≤ Z) :
    ∑ d ∈ Finset.Icc 1 ⌊exp y⌋₊, Λ d * smooth (y-log d) ≤
      (∑ q ∈ s, log q.1 * smooth (y-lag q)) + fee K * exp (y/2) := by
  classical
  let m := ⌊exp y⌋₊
  let A := (Finset.Icc 1 m).filter IsPrimePow
  let B := s ∪ deleted K m
  let F (d : ℕ) := Λ d * smooth (y-log d)
  have hF (d : ℕ) : 0 ≤ F d :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (smooth_nonneg _)
  have hd (q : ℕ × ℕ) (hq : q ∈ deleted K m) :
      q.1.Prime ∧ q.1 ≤ K ∧ 1 ≤ q.2 := by
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hq
    obtain ⟨h₀, h₁⟩ := Finset.mem_filter.mp hl
    exact ⟨h₁, (Finset.mem_Icc.mp h₀).2, (Finset.mem_Icc.mp hr).1⟩
  have good (q : ℕ × ℕ) (hq : q ∈ B) : q.1.Prime ∧ 1 ≤ q.2 := by
    rcases Finset.mem_union.mp hq with hq | hq
    · exact ⟨((hs q).mp hq).1, ((hs q).mp hq).2.2.1⟩
    · exact ⟨(hd q hq).1, (hd q hq).2.2⟩
  have dis : Disjoint s (deleted K m) := by
    apply Finset.disjoint_left.mpr
    intro q hq hg
    exact (not_lt.mpr (hd q hg).2.1) ((hs q).mp hq).2.1
  have hi : Set.InjOn powerIndex (B : Set (ℕ × ℕ)) := by
    intro a ha b hb he
    obtain ⟨hp, hj⟩ := good a ha
    obtain ⟨hq, hk⟩ := good b hb
    exact Prod.ext_iff.mpr (hp.pow_inj' hq (Nat.ne_of_gt hj) (Nat.ne_of_gt hk) he)
  have hA : A ⊆ B.image powerIndex := by
    intro d hd'
    obtain ⟨hm, p, j, hp, hj, rfl⟩ := Finset.mem_filter.mp hd'
    have hm' := (Finset.mem_Icc.mp hm).2
    have hpr := hp.nat_prime
    refine Finset.mem_image.mpr ⟨(p,j), Finset.mem_union.mpr ?_, rfl⟩
    rcases lt_or_ge K p with h | h
    · left
      apply (hs (p,j)).mpr
      refine ⟨hpr,h,hj,?_⟩
      have hpos : 0 < ((p^j : ℕ):ℝ) := Nat.cast_pos.mpr (pow_pos hpr.pos j)
      have ha : ((p^j : ℕ):ℝ) ≤ exp y := (Nat.le_floor_iff (exp_pos y).le).mp hm'
      rw [lag_eq_log]
      exact ((log_le_log hpos ha).trans_eq (log_exp y)).trans hZ
    · right
      have hj' : j ≤ m :=
        (Nat.lt_two_pow_self (n := j)).le.trans ((Nat.pow_le_pow_left hpr.two_le j).trans hm')
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpr.pos,h⟩, hpr⟩, Finset.mem_Icc.mpr ⟨hj,hj'⟩⟩
  have hzero : (∑ d ∈ Finset.Icc 1 m, F d) = ∑ d ∈ A, F d := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro d hd' hda
    have hn : ¬ IsPrimePow d := fun h => hda (Finset.mem_filter.mpr ⟨hd',h⟩)
    simp only [F, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn, zero_mul]
  calc
    _ = ∑ d ∈ A, F d := hzero
    _ ≤ ∑ d ∈ B.image powerIndex, F d :=
      Finset.sum_le_sum_of_subset_of_nonneg hA (fun d _ _ => hF d)
    _ = ∑ q ∈ B, log q.1 * smooth (y-lag q) := by
      rw [Finset.sum_image hi]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨hp, hj⟩ := good q hq
      dsimp only [F]
      rw [lag_eq_log, powerIndex, ArithmeticFunction.vonMangoldt_apply_pow (Nat.ne_of_gt hj),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    _ ≤ _ := by
      rw [show B = s ∪ deleted K m from rfl, Finset.sum_union dis]
      exact add_le_add le_rfl (excluded_bound K m y)

/-! ## 从逐点下界到整窗的标量二次型 -/

def cost (K : ℕ) := 8 * log 2 + 4 + fee K + 2

theorem cost_nonneg (K : ℕ) : 0 ≤ cost K := by
  unfold cost
  linarith [log_two_pos, fee_nonneg K]

theorem raw_bound (Y y : ℝ) : raw Y y ≤ 3 * exp (y/2) := by
  have h := background_le Y (y+1) y
  rwa [background, ite_eq_left (by linarith : y < y+1)] at h

theorem raw_convolution {K : ℕ} {Y Z : ℝ} {s : Finset (ℕ × ℕ)} (hs : Covers K Z s)
    (hY : 0 ≤ Y) (hz : Y ≤ Z) (hZ : Z ≤ Y + log 2) {y : ℝ} (hy : y ∈ Icc 0 Z) :
    exp y * (∫ t in (0:ℝ)..Z, background Y Z t * exp (-t)) - cost K * exp (y/2) ≤
      ∑ q ∈ s, log q.1 * raw Y (y-lag q) := by
  have hs₀ := (smooth_convolution hy.1 (le_refl ⌊exp y⌋₊)).trans (covered_bound hs hy.2)
  have hm := mul_le_mul_of_nonneg_left (background_mass_bound hY hz) (exp_pos y).le
  have he : exp y * exp (-Y/2) ≤ 2 * exp (y/2) := by
    calc
      _ = exp (y + -Y/2) := (exp_add _ _).symm
      _ ≤ exp (log 2 + y/2) := exp_le_exp.mpr (by linarith [hy.2, log_two_pos])
      _ = _ := by rw [exp_add, exp_log (by norm_num)]
  apply le_trans _ (show (∑ q ∈ s, log q.1 * smooth (y-lag q)) ≤
      ∑ q ∈ s, log q.1 * raw Y (y-lag q) by
    apply Finset.sum_le_sum
    intro q hq
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (terminal_nonneg _ _))
      (log_prime_pos ((hs q).mp hq).1).le)
  unfold cost
  linarith only [hs₀, hm, he]

def contribution (Y : ℝ) (q : ℕ × ℕ) (y : ℝ) :=
  log q.1 * (raw Y (y-lag q) * raw Y y * exp (-y))

theorem contribution_integrable (Y Z : ℝ) (q : ℕ × ℕ) :
    IntervalIntegrable (contribution Y q) volume 0 Z := by
  have h : Monotone (fun y => raw Y (y-lag q)) :=
    fun _ _ hx => raw_mono Y (sub_le_sub hx le_rfl)
  have h₀ : Monotone (fun y => raw Y (y-lag q) * raw Y y) :=
    h.mul (raw_mono Y) (fun _ => raw_nonneg _ _) (raw_nonneg Y)
  exact (h₀.intervalIntegrable.mul_continuousOn
    (show ContinuousOn (fun y => exp (-y)) (Set.uIcc 0 Z) from by fun_prop)).const_mul _

theorem pointwise_lower {K : ℕ} {Y Z : ℝ} {s : Finset (ℕ × ℕ)} (hs : Covers K Z s)
    (hY : 0 ≤ Y) (hz : Y ≤ Z) (hZ : Z ≤ Y + log 2) {y : ℝ} (hy : y ∈ Icc 0 Z) :
    raw Y y * (∫ t in (0:ℝ)..Z, background Y Z t * exp (-t)) - 3 * cost K ≤
      ∑ q ∈ s, contribution Y q y := by
  let R := ∫ t in (0:ℝ)..Z, background Y Z t * exp (-t)
  have hp : 0 ≤ raw Y y * exp (-y) := mul_nonneg (raw_nonneg _ _) (exp_pos _).le
  have hmain : exp y * R * (raw Y y * exp (-y)) = raw Y y * R := by
    have h : exp y * exp (-y) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    calc
      _ = raw Y y * R * (exp y * exp (-y)) := by ring
      _ = _ := by rw [h, mul_one]
  have hb : exp (y/2) * (raw Y y * exp (-y)) ≤ 3 := by
    have ht := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (raw_bound Y y) (exp_pos (-y)).le) (exp_pos (y/2)).le
    apply ht.trans
    have h : exp (y/2) * exp (y/2) * exp (-y) = 1 := by
      rw [← exp_add, ← exp_add, show y/2+y/2 + -y = 0 by ring, exp_zero]
    linarith
  calc
    _ ≤ (exp y * R - cost K * exp (y/2)) * (raw Y y * exp (-y)) := by
      rw [sub_mul, hmain, mul_assoc (cost K), mul_comm (3:ℝ) (cost K)]
      exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hb (cost_nonneg K))
    _ ≤ (∑ q ∈ s, log q.1 * raw Y (y-lag q)) * (raw Y y * exp (-y)) :=
      mul_le_mul_of_nonneg_right (raw_convolution hs hY hz hZ hy) hp
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      unfold contribution
      ring

theorem window_eq {Z : ℝ} (hz : 0 ≤ Z) {f g : ℝ → ℝ}
    (he : EqOn f g (Ico 0 Z)) (hout : ∀ y, y ∉ Ico 0 Z → f y = 0) :
    (∫ y, f y) = ∫ y in (0:ℝ)..Z, g y := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    setIntegral_congr_fun measurableSet_Ico he, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le hz]

theorem outside_zero {Y Z y : ℝ} (hY : 0 ≤ Y) (hy : y ∉ Ico 0 Z) :
    background Y Z y = 0 := by
  rcases lt_or_ge y 0 with h | h
  · exact background_negative hY h Z
  exact background_high (not_lt.mp (fun h' => hy ⟨h,h'⟩)) Y

theorem mass_window {Y Z : ℝ} (hY : 0 ≤ Y) (hz : Y ≤ Z) :
    (∫ t, background Y Z t * exp (-t)) = ∫ t in (0:ℝ)..Z, background Y Z t * exp (-t) := by
  refine window_eq (hY.trans hz) (fun _ _ => rfl) ?_
  intro t ht
  simp [outside_zero hY ht]

theorem unweighted_window {Y Z : ℝ} (hY : 0 ≤ Y) (hz : Y ≤ Z) :
    (∫ t, background Y Z t) = ∫ t in (0:ℝ)..Z, raw Y t := by
  refine window_eq (hY.trans hz) ?_ (fun _ ht => outside_zero hY ht)
  intro t ht
  simp [background, ht.2]

theorem shifted_window {Y Z u : ℝ} (hY : 0 ≤ Y) (hz : Y ≤ Z) (hu : 0 ≤ u) :
    (∫ y, background Y Z (y-u) * background Y Z y * exp (-y)) =
      ∫ y in (0:ℝ)..Z, raw Y (y-u) * raw Y y * exp (-y) := by
  apply window_eq (hY.trans hz)
  · intro y hy
    have he : y-u < Z := lt_of_le_of_lt (sub_le_self _ hu) hy.2
    simp [background, hy.2, he]
  · intro y hy
    simp [outside_zero hY hy]

/-- 单个实标量背景的完整下界。素数幂有限集可用任何精确枚举。 -/
theorem scalar_lower (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y Z : ℝ, 0 ≤ Y → Y ≤ Z → Z ≤ Y + log 2 →
      ∀ s : Finset (ℕ × ℕ), Covers K Z s →
        (∫ y, background Y Z y) * (∫ y, background Y Z y * exp (-y)) - C*Z ≤
        ∑ q ∈ s, log q.1 * ∫ y, background Y Z (y-lag q) * background Y Z y * exp (-y) := by
  refine ⟨3 * cost K, mul_nonneg (by norm_num) (cost_nonneg K), ?_⟩
  intro Y Z hY hz hZ s hs
  let R := ∫ t in (0:ℝ)..Z, background Y Z t * exp (-t)
  have hi : IntervalIntegrable (fun y => ∑ q ∈ s, contribution Y q y) volume 0 Z := by
    have he : (fun y => ∑ q ∈ s, contribution Y q y) = ∑ q ∈ s, contribution Y q := by
      funext y
      rw [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum s (fun q _ => contribution_integrable Y Z q)
  have hleft : IntervalIntegrable (fun y => raw Y y * R) volume 0 Z :=
    (raw_mono Y).intervalIntegrable.mul_const _
  have ht := intervalIntegral.integral_mono_on (hY.trans hz)
    (hleft.sub (intervalIntegrable_const (c := 3 * cost K))) hi
    (fun _ hy => pointwise_lower hs hY hz hZ hy)
  rw [intervalIntegral.integral_sub hleft intervalIntegrable_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_comm Z (3 * cost K), intervalIntegral.integral_finsetSum
      (f := contribution Y) (fun q _ => contribution_integrable Y Z q)] at ht
  rw [unweighted_window hY hz, mass_window hY hz]
  apply ht.trans
  apply le_of_eq
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hp, -, hj, -⟩ := (hs q).mp hq
  unfold contribution
  rw [intervalIntegral.integral_const_mul, shifted_window hY hz (lag_pos hp hj).le]

end Goldbach.Arithmetic.Carry
end
end FileGBMass

section FileTriangleAttach
/-!
# 算术下界与抽样的无条件接入

共同背景已经覆盖所有底素数超过截止值的幂。抽样只使用每个延时至少为
一个整块宽度这一事实，其余条件全由三角权的有限指标集提供。
-/

noncomputable section
namespace Goldbach.Triangle.Phase
open NumberField Goldbach.Quotient.Window Goldbach.Quotient
open Goldbach.Compositum.Continuation
open scoped Classical

theorem scalar_base (K : ℕ) : ScalarLower K := by
  obtain ⟨C,hC,h⟩ := Goldbach.Arithmetic.Carry.scalar_lower K
  refine ⟨C,hC,fun T ht m hl hu => ?_⟩
  have hp : 0 ≤ Real.log 2 + T := add_nonneg log_two_pos.le (log_two_pos.le.trans ht)
  have hc : Goldbach.Arithmetic.Carry.Covers K (spanEnd m) (powers K (spanEnd m)) :=
    fun _ => mem_powers
  exact h (Real.log 2 + T) (spanEnd m) hp hl hu _ hc

theorem lift_one {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    {K : ℕ} {C : ℝ} (hC : 0 ≤ C) (h : Upper F K C) (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ Mix.loss Gal(F/ℚ) C ∧ ∀ U, Test m U →
      cost (E := F) K m U ≤ Mix.loss Gal(F/ℚ) C * m ∧ Good U := by
  have hx : ∀ i ∈ samples F K m, Real.log 2 ≤ lag i := fun _ hi => (sample_data hi).2
  exact simple_to_test (w := price) (σ := rotate) (m := m) hC hx (h m hm)

theorem extend_scalar : Enlarge := by
  intro F _ _ _ K C hC h
  refine ⟨Mix.loss Gal(F/ℚ) C,(lift_one hC h 1 le_rfl).1,?_⟩
  intro m hm U hu
  exact And.symm ((lift_one hC h m hm).2 U hu)

theorem arithmetic_of_upper (upper : ScalarUpper) : ArithmeticTest :=
  arithmetic_of_scalar extend_scalar scalar_base upper

theorem joint_of_upper (supply : Supply) (upper : ScalarUpper) :
    continuationStatement ∧ compositumStatement ∧
      ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
        EntireDivides (dedekindZeta k) (dedekindZeta K) :=
  arithmetic_joint supply (arithmetic_of_upper upper)

end Goldbach.Triangle.Phase
end
end FileTriangleAttach

section FileTriangleProducts
/-!
# 把有理权对数和换成整数幂的有理积

公分母按实际系数取。即便额外出现负权，指数仍是整数，
不需要把实代数幂引入到算术输入中。
-/

namespace Goldbach.Triangle.Products

variable {ι κ : Type*}

def denom (s : Finset ι) (u : ι → ℚ) : ℕ := ∏ i ∈ s, (u i).den
def mult (D : ℕ) (q : ℚ) : ℤ := q.num * (D / q.den : ℕ)
def amount (s : Finset ι) (p u : ι → ℚ) (D : ℕ) : ℚ :=
  ∏ i ∈ s, p i ^ mult D (u i)

def Compare (s : Finset ι) (t : Finset κ) (p u : ι → ℚ) (r v : κ → ℚ) (L m : ℕ) : Prop :=
  let D := denom s u * denom t v
  amount s p u D ≤ 2^(D * (L*m)) * amount t r v D

noncomputable def weighted (s : Finset ι) (p u : ι → ℚ) : ℝ :=
  ∑ i ∈ s, (u i : ℝ) * Real.log (p i)

theorem denom_pos (s : Finset ι) (u : ι → ℚ) : 0 < denom s u :=
  Finset.prod_pos fun i _ => (u i).den_pos

theorem clears (s : Finset ι) (u : ι → ℚ) {i : ι} (hi : i ∈ s) :
    (u i).den ∣ denom s u :=
  Finset.dvd_prod_of_mem (fun k => (u k).den) hi

theorem cast_mult {D : ℕ} {q : ℚ} (h : q.den ∣ D) :
    (mult D q : ℝ) = D * (q:ℝ) := by
  have hd : (q.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have he : ((D/q.den:ℕ):ℝ) * q.den = D := by
    exact_mod_cast Nat.div_mul_cancel h
  rw [mult, Int.cast_mul, Int.cast_natCast, Rat.cast_def, ← mul_div_assoc, eq_div_iff hd]
  rw [mul_assoc, he, mul_comm]

theorem amount_pos {s : Finset ι} {p : ι → ℚ} (hp : ∀ i ∈ s, 0 < p i)
    (u : ι → ℚ) (D : ℕ) : 0 < (amount s p u D : ℝ) :=
  Rat.cast_pos.mpr (Finset.prod_pos fun i hi => zpow_pos (hp i hi) _)

theorem log_amount {s : Finset ι} {p u : ι → ℚ} {D : ℕ}
    (hp : ∀ i ∈ s, 0 < p i) (hd : denom s u ∣ D) :
    Real.log (amount s p u D) = D * weighted s p u := by
  unfold amount weighted
  rw [Rat.cast_prod,Real.log_prod,Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Rat.cast_zpow,Real.log_zpow,cast_mult ((clears s u hi).trans hd),mul_assoc]
  · intro i hi
    exact (Rat.cast_pos.mpr (zpow_pos (hp i hi) (mult D (u i)))).ne'

theorem compare_iff {s : Finset ι} {t : Finset κ} {p : ι → ℚ} {r : κ → ℚ}
    (hp : ∀ i ∈ s, 0 < p i) (hr : ∀ j ∈ t, 0 < r j)
    (u : ι → ℚ) (v : κ → ℚ) (L m : ℕ) :
    Compare s t p u r v L m ↔
      weighted s p u - weighted t r v ≤ (L:ℝ) * Real.log 2 * m := by
  let D := denom s u * denom t v
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (mul_pos (denom_pos s u) (denom_pos t v))
  have hs : denom s u ∣ D := dvd_mul_right _ _
  have ht : denom t v ∣ D := dvd_mul_left _ _
  change amount s p u D ≤ 2^(D*(L*m)) * amount t r v D ↔ _
  rw [← Rat.cast_le (K := ℝ),Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  have h₂ : (0:ℝ) < 2^(D*(L*m)) := by positivity
  have hv := amount_pos hr v D
  rw [← Real.log_le_log_iff (amount_pos hp u D) (mul_pos h₂ hv),
    Real.log_mul h₂.ne' hv.ne', log_amount hp hs, log_amount hr ht,Real.log_pow]
  simp only [Nat.cast_mul]
  conv_rhs => rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hd,mul_add]
  ring_nf

end Goldbach.Triangle.Products
end FileTriangleProducts
