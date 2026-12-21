import Conjectures.Goldbach.RoughOddPositiveTailCap.Definitions
import Mathlib
import Conjectures.Goldbach.RoughFixedRadiusSieveRectangle
import Conjectures.Goldbach.RoughLabelledFullPrefix.DyadicContraction
import Conjectures.Goldbach.RoughVariablePrimeRowsSieve
import Conjectures.Goldbach.RoughContinuousSimplexSieve
import Conjectures.Goldbach.RoughSelbergWeightTransfer

/-! # Transfer from an integrated positive mass to the prime sieve -/

section OSArithPart

noncomputable section
open Finset MeasureTheory Real
open scoped Classical BigOperators Topology
namespace OTail
namespace OS

def pf (k n : ℕ) (i : Fin (k+1)) : ℕ :=
  n.primeFactorsList[i.val]?.getD 1

def profile (k n : ℕ) (i : Fin (k+1)) : ℝ :=
  log (pf k n i : ℝ) / log (n:ℝ)

def coeff (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
    (max (1-2*log (d:ℝ)/log (n:ℝ)) 0)^2

lemma pf_get {k n : ℕ} (hr : n.primeFactorsList.length=k+1) (i : Fin (k+1)) :
    pf k n i = n.primeFactorsList[i.val]'(by rw [hr]; exact i.isLt) := by
  simp [pf,List.getElem?_eq_getElem (by rw [hr]; exact i.isLt)]

lemma pf_mem {k n : ℕ} (hr : n.primeFactorsList.length=k+1) (i : Fin (k+1)) :
    pf k n i ∈ n.primeFactorsList := by
  rw [pf_get hr]
  exact List.getElem_mem _

lemma pf_prime {k n : ℕ} (hr : n.primeFactorsList.length=k+1) (i : Fin (k+1)) :
    (pf k n i).Prime := Nat.prime_of_mem_primeFactorsList (pf_mem hr i)

lemma pf_inj {k n : ℕ} (hr : n.primeFactorsList.length=k+1) (hs : Squarefree n) :
    Function.Injective (pf k n) := by
  intro i j he
  rw [pf_get hr,pf_get hr] at he
  exact Fin.ext (hs.nodup_primeFactorsList.getElem_inj_iff.mp he)

lemma pf_image {k n : ℕ} (hr : n.primeFactorsList.length=k+1) (hs : Squarefree n) :
    univ.map (⟨pf k n,pf_inj hr hs⟩ : Fin (k+1) ↪ ℕ) = n.primeFactors := by
  ext p
  rw [← Nat.toFinset_factors,List.mem_toFinset]
  simp only [mem_map,mem_univ,true_and,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i,rfl⟩
    exact pf_mem hr i
  · intro hp
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
    let j : Fin (k+1) := ⟨i,by simpa [hr] using hi⟩
    exact ⟨j,(pf_get hr j).trans he⟩

lemma pf_prod {k n : ℕ} (hr : n.primeFactorsList.length=k+1) (hs : Squarefree n) :
    ∏ i, pf k n i = n := by
  calc
    _ = ∏ p ∈ univ.map (⟨pf k n,pf_inj hr hs⟩ : Fin (k+1) ↪ ℕ), p := by rw [prod_map]; rfl
    _ = n := by rw [pf_image hr hs,Nat.prod_primeFactors_of_squarefree hs]

lemma divisor_eq {k n : ℕ} (hr : n.primeFactorsList.length=k+1) (hs : Squarefree n) :
    coeff n = v (profile k n) := by
  let p := pf k n
  let e : Fin (k+1) ↪ ℕ := ⟨p,pf_inj hr hs⟩
  let product := fun J : Finset (Fin (k+1)) => ∏ i ∈ J, p i
  have hprime (i : Fin (k+1)) : (p i).Prime := pf_prime hr i
  have hfac (J : Finset (Fin (k+1))) : (product J).primeFactors = J.map e := by
    have he : product J = ∏ q ∈ J.map e,q := by rw [prod_map]; rfl
    rw [he,Nat.primeFactors_prod]
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hq
    exact hprime i
  have hdiv (J : Finset (Fin (k+1))) : product J ∣ n := by
    rw [← pf_prod hr hs]
    exact prod_dvd_prod_of_subset _ _ _ (subset_univ J)
  have hsurj (d : ℕ) (hd : d ∈ n.divisors) : ∃ J, product J=d := by
    let J := univ.filter (fun i : Fin (k+1) => p i ∈ d.primeFactors)
    have he : J.map e = d.primeFactors := by
      ext q
      simp only [J,mem_map,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact hi
      · intro hq
        have hqn : q ∈ n.primeFactors :=
          Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hs.ne_zero hq
        have hqi : q ∈ univ.map e := (pf_image hr hs).symm ▸ hqn
        obtain ⟨i,_,rfl⟩ := mem_map.mp hqi
        exact ⟨i,hq,rfl⟩
    refine ⟨J,?_⟩
    have hsq := hs.squarefree_of_dvd (hdiv J)
    rw [← Nat.prod_primeFactors_of_squarefree hsq,hfac,he,
      Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]
  unfold coeff v
  symm
  apply sum_bij (fun J _ => product J)
  · intro J hJ
    exact Nat.mem_divisors.mpr ⟨hdiv J,hs.ne_zero⟩
  · intro J hJ K hK he
    exact Finset.map_injective e (show J.map e=K.map e by rw [← hfac,← hfac,he])
  · intro d hd
    obtain ⟨J,hJ⟩ := hsurj d hd
    exact ⟨J,mem_powerset.mpr (subset_univ _),hJ⟩
  · intro J hJ
    have hsJ := hs.squarefree_of_dvd (hdiv J)
    have hcard : ArithmeticFunction.cardFactors (product J) = J.card := by
      rw [← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hsJ.ne_zero).mpr hsJ,
        ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,hfac,card_map]
    have hμ : (ArithmeticFunction.moebius (product J):ℝ) = (-1:ℝ)^J.card := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsJ,hcard]
      push_cast
      rfl
    have hlog : log (product J:ℝ) = ∑ i ∈ J, log (p i:ℝ) := by
      unfold product
      rw [Nat.cast_prod,Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hprime i).ne_zero)]
    rw [hμ,hlog]
    simp [profile,p,← sum_div,mul_div_assoc]

lemma perm_v {k : ℕ} (x : Fin (k+1) → ℝ) (σ : Equiv.Perm (Fin (k+1))) :
    v (x ∘ σ) = v x := by
  unfold v
  rw [Finset.powerset_univ]
  apply Fintype.sum_equiv σ.finsetCongr
  intro J
  simp [Finset.sum_map]

lemma continuous_v (k : ℕ) : Continuous (v (k := k)) := by
  unfold v
  fun_prop

end OS
end OTail
end

end OSArithPart

section OSPrefixPart

/- Adapted from Conjectures.Goldbach.RoughLabelledFullPrefix, by jaan1025.
   Uses the identical FactorSimplexCount declarations already supplied by the fixed-radius rectangle. -/

open Finset Filter MeasureTheory Real
open scoped Classical Topology

noncomputable section
namespace OTail.OS.Labelled
open RoughLabelledFullPrefix

section FixedParams
variable {k s : ℕ} {a : ℝ} {B : Fin s → Fin (k + 1) → ℝ} {c : Fin s → ℝ}

def polyPred (a : ℝ) (B : Fin s → Fin (k + 1) → ℝ) (c : Fin s → ℝ)
    (x : Fin (k + 1) → ℝ) : Prop :=
  (∀ i, a ≤ x i) ∧ ∀ j, (∑ i, B j i * x i) ≤ c j

def massIntegrand (a : ℝ) (B : Fin s → Fin (k + 1) → ℝ) (c : Fin s → ℝ)
    (y : Fin k → ℝ) : ℝ :=
  let x := PrimeSimplex.lift y
  if ∀ i, 0 < x i then
    (if polyPred a B c x then (1 : ℝ) else 0) / (((k + 1).factorial : ℝ) * ∏ i, x i)
  else 0

def fullPrefixSet (a : ℝ) (B : Fin s → Fin (k + 1) → ℝ) (c : Fin s → ℝ) (N : ℕ) :
    Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Icc 1 N)).filter (fun q =>
    let n := ∏ i, q i
    (∀ i, (q i).Prime) ∧ n ≤ N ∧
      polyPred a B c (fun i => Real.log (q i : ℝ) / Real.log (n : ℝ)))

lemma massIntegrand_eq_indicator (ha : 0 < a) :
    massIntegrand a B c =
      (PrimeSimplex.region (PrimeSimplex.S a B c)).indicator
        (fun w => (∏ i : Fin (k + 1), PrimeSimplex.lift w i)⁻¹ / ((k + 1).factorial : ℝ)) := by
  funext y
  dsimp only [massIntegrand]
  by_cases hy : y ∈ PrimeSimplex.region (PrimeSimplex.S a B c)
  · rw [Set.indicator_of_mem hy]
    have hS : PrimeSimplex.S a B c (PrimeSimplex.lift y) := hy
    have hpos : ∀ i, 0 < PrimeSimplex.lift y i := fun i => ha.trans_le (hS.1 i)
    have hP : polyPred a B c (PrimeSimplex.lift y) := ⟨hS.1, hS.2.2⟩
    rw [ite_eq_left hpos, ite_eq_left hP]
    ring
  · rw [Set.indicator_of_notMem hy]
    have hnotP : ¬ polyPred a B c (PrimeSimplex.lift y) := by
      intro hP
      exact hy ⟨hP.1, PrimeSimplex.lift_sum y, hP.2⟩
    rw [ite_eq_right hnotP, zero_div, ite_self]

lemma integrable_massIntegrand (ha : 0 < a) :
    MeasureTheory.Integrable (massIntegrand a B c) := by
  rw [massIntegrand_eq_indicator ha]
  have hm : MeasurableSet (PrimeSimplex.region (PrimeSimplex.S a B c)) :=
    (PrimeSimplex.region_closed (δ := a) (A := B) (c := c)).measurableSet
  have hf : volume (PrimeSimplex.region (PrimeSimplex.S a B c)) ≠ ⊤ :=
    (PrimeSimplex.small_volume (A := B) (c := c) ha).ne
  have hg : Measurable (fun w : Fin k → ℝ => (∏ i : Fin (k + 1), PrimeSimplex.lift w i)⁻¹) :=
    (continuous_finsetProd _ (fun i _ => PrimeSimplex.lift_cont i)).measurable.inv
  have hi_on : IntegrableOn (fun w : Fin k → ℝ => (∏ i : Fin (k + 1), PrimeSimplex.lift w i)⁻¹)
      (PrimeSimplex.region (PrimeSimplex.S a B c)) := by
    refine (integrableOn_const (C := (a ^ (k + 1))⁻¹) hf).mono' hg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hm] with w hw
    obtain ⟨h1, _⟩ := PrimeSimplex.density_bounds ha hw
    rwa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans h1)]
  exact IntegrableOn.integrable_indicator (hi_on.div_const ((k + 1).factorial : ℝ)) hm

lemma integral_massIntegrand (ha : 0 < a) :
    (∫ y, massIntegrand a B c y) = PrimeSimplex.mass (PrimeSimplex.S a B c) := by
  have hm : MeasurableSet (PrimeSimplex.region (PrimeSimplex.S a B c)) :=
    (PrimeSimplex.region_closed (δ := a) (A := B) (c := c)).measurableSet
  rw [massIntegrand_eq_indicator ha, MeasureTheory.integral_indicator hm,
    MeasureTheory.integral_div]
  rfl

lemma coords_sum_eq_one {q : Fin (k + 1) → ℕ} (hq : ∀ i, (q i).Prime) :
    (∑ i : Fin (k + 1), PrimeSimplex.coords q (PrimeSimplex.num q) i) = 1 := by
  have hnum_gt1 : 1 < PrimeSimplex.num q := by
    have hpos : 0 < ∏ i, q i := Finset.prod_pos fun i _ => (hq i).pos
    have hdvd : q 0 ∣ ∏ i, q i := Finset.dvd_prod_of_mem q (Finset.mem_univ 0)
    exact (hq 0).one_lt.trans_le (Nat.le_of_dvd hpos hdvd)
  have hlog_pos : 0 < Real.log (PrimeSimplex.num q : ℝ) :=
    Real.log_pos (by exact_mod_cast hnum_gt1)
  unfold PrimeSimplex.coords PrimeSimplex.num
  rw [← Finset.sum_div, ← Real.log_prod (fun i _ => by exact_mod_cast (hq i).ne_zero),
    ← Nat.cast_prod]
  exact div_self hlog_pos.ne'

lemma mem_fullPrefixSet_iff {N : ℕ} {q : Fin (k + 1) → ℕ} :
    q ∈ fullPrefixSet a B c N ↔
      PrimeSimplex.primes q ∧ PrimeSimplex.num q ≤ N ∧
        PrimeSimplex.S a B c (PrimeSimplex.coords q (PrimeSimplex.num q)) := by
  rw [fullPrefixSet, Finset.mem_filter]
  constructor
  · rintro ⟨_, hpr, hle, hP⟩
    refine ⟨hpr, hle, hP.1, coords_sum_eq_one hpr, hP.2⟩
  · rintro ⟨hpr, hle, hS⟩
    refine ⟨?_, hpr, hle, hS.1, hS.2.2⟩
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨(hpr i).one_le, ?_⟩
    have hpos : 0 < PrimeSimplex.num q := PrimeSimplex.num_pos hpr
    have hdvd : q i ∣ PrimeSimplex.num q :=
      Finset.dvd_prod_of_mem q (Finset.mem_univ i)
    exact (Nat.le_of_dvd hpos hdvd).trans hle

lemma fullPrefixSet_half_subset (N : ℕ) :
    fullPrefixSet a B c (N / 2) ⊆ fullPrefixSet a B c N := by
  intro q hq
  rw [mem_fullPrefixSet_iff] at hq ⊢
  exact ⟨hq.1, hq.2.1.trans (Nat.div_le_self N 2), hq.2.2⟩

lemma fullPrefixSet_sdiff_eq_ordered (N : ℕ) :
    fullPrefixSet a B c N \ fullPrefixSet a B c (N / 2) =
      PrimeSimplex.ordered (PrimeSimplex.S a B c) N := by
  ext q
  rw [Finset.mem_sdiff, mem_fullPrefixSet_iff, mem_fullPrefixSet_iff, PrimeSimplex.mem_ordered,
    Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hpr, hle, hS⟩, hnot⟩
    have hgt : N / 2 < PrimeSimplex.num q := by
      by_contra hng
      exact hnot ⟨hpr, Nat.le_of_not_lt hng, hS⟩
    exact ⟨hpr, ⟨hgt, hle⟩, hS⟩
  · rintro ⟨hpr, ⟨hgt, hle⟩, hS⟩
    exact ⟨⟨hpr, hle, hS⟩, fun h => (Nat.not_le_of_gt hgt) h.2.1⟩

lemma card_fullPrefixSet_sub (N : ℕ) :
    ((fullPrefixSet a B c N).card : ℝ) - ((fullPrefixSet a B c (N / 2)).card : ℝ) =
      ((PrimeSimplex.ordered (PrimeSimplex.S a B c) N).card : ℝ) := by
  have hsub := fullPrefixSet_half_subset (a := a) (B := B) (c := c) N
  rw [← fullPrefixSet_sdiff_eq_ordered N, Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub)]

theorem fullPrefix_convergence (ha : 0 < a) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      |Real.log (N : ℝ) / (N : ℝ) * ((fullPrefixSet a B c N).card : ℝ) /
        ((k + 1).factorial : ℝ) - PrimeSimplex.mass (PrimeSimplex.S a B c)| ≤ ε := by
  let S₀ := PrimeSimplex.S a B c
  let μ : ℝ := PrimeSimplex.mass S₀
  let F : ℕ → ℝ := fun N =>
    Real.log (N : ℝ) / (N : ℝ) * ((fullPrefixSet a B c N).card : ℝ) / ((k + 1).factorial : ℝ)
  let Δ : ℕ → ℝ := fun N =>
    Real.log (N : ℝ) / (N : ℝ) *
      (((fullPrefixSet a B c N).card : ℝ) - ((fullPrefixSet a B c (N / 2)).card : ℝ)) /
      ((k + 1).factorial : ℝ)
  let α : ℕ → ℝ := fun N =>
    (((N / 2 : ℕ) : ℝ) / (N : ℝ)) * (Real.log (N : ℝ) / Real.log ((N / 2 : ℕ) : ℝ))
  let e : ℕ → ℝ := fun N => F N - μ
  let r : ℕ → ℝ := fun N => Δ N + (α N - 1) * μ
  have hΔ_lim : Tendsto Δ atTop (𝓝 ((1 / 2 : ℝ) * μ)) := by
    have hord := (PrimeSimplex.ordered_limit (A := B) (c := c) ha).const_mul (1 / 2 : ℝ)
    refine hord.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k + 1)
    dsimp only [Δ, S₀, PrimeSimplex.score, PrimeSimplex.Z]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_fullPrefixSet_sub]
    field_simp
  have hα_lim : Tendsto α atTop (𝓝 (1 / 2 : ℝ)) := tendsto_half_scale
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have h := hΔ_lim.add ((hα_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul_const μ)
    have hzero : (1 / 2 : ℝ) * μ + ((1 / 2 : ℝ) - 1) * μ = 0 := by ring
    rwa [hzero] at h
  have hrec : ∀ N : ℕ, 4 ≤ N → e N = α N * e (N / 2) + r N := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hhalf_pos : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < N / 2)
    have hlog_half : 0 < Real.log ((N / 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N / 2))
    have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k + 1)
    have hαF : α N * F (N / 2) =
        Real.log (N : ℝ) / (N : ℝ) * ((fullPrefixSet a B c (N / 2)).card : ℝ) /
          ((k + 1).factorial : ℝ) := by
      dsimp only [α, F]
      field_simp
    have hF_split : F N = Δ N + α N * F (N / 2) := by
      rw [hαF]
      dsimp only [F, Δ]
      ring
    dsimp only [e, r]
    linarith [hF_split]
  exact tendsto_zero_of_dyadic_rec hrec hα_lim hr_lim

end FixedParams

end OTail.OS.Labelled
end

theorem OTail.OS.labelledCount : (by
  classical
  exact
    let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
    let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
    ∀ k : ℕ, 1 ≤ k → ∀ a : ℝ, 0 < a →
    ∀ (s : ℕ) (B : Fin s → Fin (k+1) → ℝ) (c : Fin s → ℝ),
      let P := fun x : Fin (k+1) → ℝ => (∀ i, a ≤ x i) ∧ ∀ j, (∑ i, B j i * x i) ≤ c j
      let I := mass k 1 (fun x => if P x then 1 else 0)
      let T := fun N : ℕ =>
        (Fintype.piFinset (fun _ : Fin (k+1) => Finset.Icc 1 N)).filter (fun q =>
          let n := ∏ i, q i
          (∀ i, (q i).Prime) ∧ n ≤ N ∧ P (fun i => Real.log (q i) / Real.log n))
      MeasureTheory.Integrable I ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
        |Real.log N / N * ((T N).card:ℝ) / (k+1).factorial - (∫ y, I y)| ≤ ε) := by
  classical
  intro lift₀ mass₀ k _hk a ha s B c P I T
  have hI_eq : I = OTail.OS.Labelled.massIntegrand a B c := by
    funext y
    dsimp only [I, mass₀, lift₀, PrimeSimplex.lift, OTail.OS.Labelled.massIntegrand,
      P, OTail.OS.Labelled.polyPred]
    by_cases hpos : ∀ i : Fin (k + 1), 0 < (if h : i.val < k then y ⟨i.val, h⟩ else 1 - ∑ j, y j)
    · by_cases hP :
        (∀ i : Fin (k + 1), a ≤ (if h : i.val < k then y ⟨i.val, h⟩ else 1 - ∑ j, y j)) ∧
          ∀ j : Fin s, (∑ i, B j i * (if h : i.val < k then y ⟨i.val, h⟩ else 1 - ∑ j, y j)) ≤ c j
      · simp [hpos, hP]
      · simp [hpos]
    · simp [hpos]
  have hT_eq : ∀ N : ℕ, T N = OTail.OS.Labelled.fullPrefixSet a B c N := by
    intro N
    ext q
    simp only [T, OTail.OS.Labelled.fullPrefixSet, Finset.mem_filter, P,
      OTail.OS.Labelled.polyPred]
  rw [hI_eq]
  refine ⟨OTail.OS.Labelled.integrable_massIntegrand ha, ?_⟩
  rw [OTail.OS.Labelled.integral_massIntegrand ha]
  intro ε hε
  obtain ⟨M, hM⟩ :=
    OTail.OS.Labelled.fullPrefix_convergence (B := B) (c := c) ha ε hε
  refine ⟨M, fun N hN => ?_⟩
  rw [hT_eq N]
  exact hM N hN

end OSPrefixPart

section OSBoundPart

noncomputable section
open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
namespace OTail
namespace OS

lemma rows : PrimeShape.Rows :=
  Conjectures.Goldbach.RoughVariablePrimeRowsSieve
    Conjectures.Goldbach.RoughFixedRadiusSieveRectangle

lemma cap_integral {k : ℕ} (hcap : Cap) (hk : 8 ≤ k) (hev : Even k) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 0.01) :
    ∫ y, PrimeShape.L k η (fun x => max (v x) 0) y ≤ ∫ y, positive k y := by
  have hInt : Integrable (PrimeShape.L k η (fun x => max (v x) 0)) :=
    (Conjectures.Goldbach.RoughContinuousSimplexSieve rows OTail.OS.labelledCount k (by omega)
      η hη hη' (fun x => max (v x) 0)
      ((continuous_v k).max continuous_const).continuousOn
      (fun _ _ => le_max_right _ _) (fun x _ σ => by rw [perm_v])).1
  apply integral_mono hInt (hcap.1 k hk hev)
  intro y
  change (if ∀ i, 0 < vec y i then
      (if ∀ i, η ≤ vec y i then max (v (vec y)) 0 else 0) /
        (((k+1).factorial:ℝ)*∏ i,vec y i) else 0) ≤ positive k y
  simp only [positive,mass]
  split_ifs with h h' <;> try rfl
  rw [zero_div]
  exact div_nonneg (le_max_right _ _) (mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ => (h i).le))

lemma pos_nonneg (k : ℕ) (y : Fin k → ℝ) : 0 ≤ positive k y := by
  simp only [positive,mass]
  split_ifs with hh
  · exact div_nonneg (le_max_right _ _) (mul_nonneg (by positivity) (prod_nonneg fun i _ => (hh i).le))
  · rfl

lemma rank_upper {k : ℕ} (hcap : Cap) (hk : 8 ≤ k) (hev : Even k)
    {η g δ : ℝ} (hη : 0 < η) (hη' : η ≤ 0.01) (hg : 0 < g) (hg' : g < 1/4) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      ∑ n ∈ PrimeShape.B k η N, max (coeff n) 0 * PrimeShape.H g N (N-n) ≤
        ((∫ y, positive k y)/g+δ)*PrimeShape.Y N := by
  have h := Conjectures.Goldbach.RoughContinuousSimplexSieve rows OTail.OS.labelledCount k (by omega)
      η hη hη' (fun x => max (v x) 0)
      ((continuous_v k).max continuous_const).continuousOn
      (fun _ _ => le_max_right _ _) (fun x _ σ => by rw [perm_v])
  have hle := cap_integral hcap hk hev η hη hη'
  obtain ⟨M,hM⟩ := h.2 g hg hg' δ hδ
  refine ⟨M,fun N hN hEven => ?_⟩
  have hterm (n : ℕ) (hn : n ∈ PrimeShape.B k η N) :
      coeff n = v (PrimeShape.X k n) := by
    have hmem := mem_filter.mp hn
    exact divisor_eq hmem.2 (mem_filter.mp hmem.1).2.1
  have hraw := hM N hN hEven
  change (∑ n ∈ PrimeShape.B k η N, max (v (PrimeShape.X k n)) 0 * PrimeShape.H g N (N-n)) ≤
    ((∫ y, PrimeShape.L k η (fun x => max (v x) 0) y)/g+δ)*PrimeShape.Y N at hraw
  calc
    _ = ∑ n ∈ PrimeShape.B k η N, max (v (PrimeShape.X k n)) 0 * PrimeShape.H g N (N-n) := by
      apply sum_congr rfl
      intro n hn
      rw [hterm n hn]
    _ ≤ _ := hraw.trans
      (mul_le_mul_of_nonneg_right (add_le_add (div_le_div_of_nonneg_right hle hg.le) le_rfl)
        (by unfold PrimeShape.Y; exact div_nonneg (mul_nonneg (PrimeShape.sPos N).le (by positivity)) (sq_nonneg _)))

lemma H_one {N m : ℕ} {g : ℝ} (hR : 1 ≤ ⌊(N:ℝ)^g⌋₊) (hm : m.Prime)
    (hsmall : ⌊(N:ℝ)^g⌋₊ < m) : PrimeShape.H g N m = 1 := by
  let R := ⌊(N:ℝ)^g⌋₊
  change (∑ d ∈ (ChenG3SwitchedUpper.Dset N R).filter (fun d => d∣m),
    ChenG3SwitchedUpper.lambda N R d)^2 = 1
  have hf : (ChenG3SwitchedUpper.Dset N R).filter (fun d => d∣m) = {1} := by
    ext d
    simp only [mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hd,hdm⟩
      exact (hm.eq_one_or_self_of_dvd d hdm).resolve_right (by
        have := (ChenG3SwitchedUpper.mem_Dset_iff.mp hd).2.1
        omega)
    · rintro rfl
      exact ⟨ChenG3SwitchedUpper.one_mem_Dset hR,one_dvd _⟩
  rw [hf,sum_singleton,ChenG3SwitchedUpper.lambda_one hR,one_pow]

lemma cutoff {g : ℝ} (hg : 0 < g) (hg' : g < 1/4) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ ⌊(N:ℝ)^g⌋₊ ∧
      ∀ m : ℕ, m.Prime → (N:ℝ) ≤ (m:ℝ)*(log (N:ℝ))^3 → PrimeShape.H g N m = 1 := by
  have hh := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (show 0 < 1-g by linarith)).def
    (show 0 < (1:ℝ)/2 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh,eventually_ge_atTop 2] with N hn hN
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : 1 < (N:ℝ) := by exact_mod_cast hN
  have hl : 0 < log (N:ℝ) := log_pos hN1
  have hR : 1 ≤ ⌊(N:ℝ)^g⌋₊ := Nat.le_floor (by simpa using Real.one_le_rpow hN1.le hg.le)
  refine ⟨hR,fun m hm hc => H_one hR hm ?_⟩
  change ‖(log (N:ℝ))^(3:ℝ)‖ ≤ (1:ℝ)/2*‖(N:ℝ)^(1-g)‖ at hn
  rw [norm_of_nonneg (by positivity),norm_of_nonneg (by positivity)] at hn
  have hn' : (log (N:ℝ))^3 ≤ (1:ℝ)/2*(N:ℝ)^(1-g) := by exact_mod_cast hn
  have hp : (N:ℝ)^g*(log (N:ℝ))^3 ≤ (N:ℝ)/2 := by
    calc
      _ ≤ (N:ℝ)^g*((1:ℝ)/2*(N:ℝ)^(1-g)) := mul_le_mul_of_nonneg_left hn' (by positivity)
      _ = _ := by
        rw [mul_left_comm,← Real.rpow_add hN0,show g+(1-g)=1 by ring,Real.rpow_one]
        ring
  have hr : (N:ℝ)^g < m := by
    exact lt_of_mul_lt_mul_right (by linarith only [hp,hc,hN0]) (by positivity : 0 ≤ (log (N:ℝ))^3)
  -- derive the strict product inequality from the cofactor lower bound
  exact_mod_cast (lt_of_le_of_lt (Nat.floor_le (by positivity : 0≤(N:ℝ)^g)) hr)

end OS
end OTail
end

end OSBoundPart

section OSPart

noncomputable section
open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
namespace OTail
namespace OS

def tailSet (η : ℝ) (N : ℕ) : Finset ℕ :=
  (PrimeShape.A η N).filter (fun n =>
    (N-n).Prime ∧ 9≤n.primeFactorsList.length ∧ Odd n.primeFactorsList.length)

def fiberRank (n : ℕ) : ℕ := (n.primeFactorsList.length-9)/2

lemma tail_rank {η : ℝ} (hη : 0<η) {N n : ℕ} (hn : n ∈ tailSet η N) :
    n.primeFactorsList.length = 2*fiberRank n+9 ∧ fiberRank n < ⌈1/η⌉₊+1 := by
  obtain ⟨ha,_,h9,ho⟩ := mem_filter.mp hn
  have hbound := SelTr.rankBound η hη N n ha
  change n.primeFactorsList.length ≤ ⌈1/η⌉₊ at hbound
  obtain ⟨j,hj⟩ := ho
  unfold fiberRank
  constructor <;> omega

set_option maxHeartbeats 1200000 in
lemma finalBound (hcap : Cap) {η ε : ℝ} (hη : 0<η) (hη' : η≤0.01) (he : 0<ε) :
    ∃ M : ℕ, ∀ N : ℕ, M≤N → Even N →
      ∑ n ∈ tailSet η N, max (coeff n) 0 ≤ (0.051+ε)*PrimeShape.Y N := by
  let K := ⌈1/η⌉₊+1
  let g : ℝ := 0.01275/(0.051+ε/2)
  let δ : ℝ := ε/(2*(K:ℝ))
  have hK : 0 < (K:ℝ) := by dsimp [K]; positivity
  have hg : 0<g := by dsimp [g]; positivity
  have hg' : g<1/4 := by
    unfold g
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hRank (j : ℕ) := rank_upper (k:=2*j+8) hcap (by omega)
    (by exact ⟨j+4,by omega⟩) hη hη' hg hg' hδ
  choose m hm using hRank
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (cutoff hg hg')
  refine ⟨max m₀ (∑ j ∈ range K,m j),fun N hN hEven => ?_⟩
  have hcut := hm₀ N (le_trans (le_max_left _ _) hN)
  have hy : 0 ≤ PrimeShape.Y N := by
    unfold PrimeShape.Y
    exact div_nonneg (mul_nonneg (PrimeShape.sPos _).le (by positivity)) (sq_nonneg _)
  have hrow (j : ℕ) (hj : j ∈ range K) :
      ∑ n ∈ (tailSet η N).filter (fun n => fiberRank n=j), max (coeff n) 0 ≤
        ((∫ y, positive (2*j+8) y)/g+δ)*PrimeShape.Y N := by
    have hMj : m j ≤ N := (single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) hj).trans
      ((le_max_right _ _).trans hN)
    apply le_trans _ (hm j N hMj hEven)
    have hsubset : (tailSet η N).filter (fun n => fiberRank n=j) ⊆ PrimeShape.B (2*j+8) η N := by
      intro n hn
      obtain ⟨hn₁,hn₂⟩ := mem_filter.mp hn
      have hr := (tail_rank hη hn₁).1
      exact mem_filter.mpr ⟨(mem_filter.mp hn₁).1,by omega⟩
    calc
      _ = ∑ n ∈ (tailSet η N).filter (fun n => fiberRank n=j),
          max (coeff n) 0*PrimeShape.H g N (N-n) := by
        apply sum_congr rfl
        intro n hn
        have hn' := mem_filter.mp (mem_filter.mp hn).1
        have hp := hn'.2.1
        have hl := (mem_filter.mp hn'.1).2.2.2.2.1
        rw [hcut.2 _ hp hl,mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsubset
        (fun n _ _ => mul_nonneg (le_max_right _ _) (sq_nonneg _))
  have hsum : ∑ j ∈ range K, ∫ y, positive (2*j+8) y ≤ 0.01275 := hcap.2 K
  calc
    _ = ∑ j ∈ range K, ∑ n ∈ (tailSet η N).filter (fun n => fiberRank n=j), max (coeff n) 0 := by
      symm
      exact sum_fiberwise_of_maps_to (g:=fiberRank) (fun n hn => mem_range.mpr (tail_rank hη hn).2) (fun n => max (coeff n) 0)
    _ ≤ ∑ j ∈ range K, ((∫ y, positive (2*j+8) y)/g+δ)*PrimeShape.Y N := sum_le_sum hrow
    _ = ((∑ j ∈ range K, ∫ y, positive (2*j+8) y)/g+(K:ℝ)*δ)*PrimeShape.Y N := by
      rw [← sum_mul,sum_add_distrib,← sum_div,sum_const,card_range,nsmul_eq_mul]
    _ ≤ (0.01275/g+(K:ℝ)*δ)*PrimeShape.Y N :=
      mul_le_mul_of_nonneg_right (add_le_add (div_le_div_of_nonneg_right hsum hg.le) le_rfl) hy
    _ = _ := by
      have h₁ : (0.01275:ℝ)/g = 0.051+ε/2 := by dsimp [g]; field_simp
      have h₂ : (K:ℝ)*δ=ε/2 := by dsimp only [δ]; field_simp
      rw [h₁,h₂]
      ring

end OS

theorem transfer : Cap → (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N-n).Prime)
    let good := fun (N n : ℕ) (η : ℝ) =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ)^η ≤ (n.minFac:ℝ)
    let E := fun (η : ℝ) (N : ℕ) => (I N).filter (fun n => good N n η)
    let W := fun n d : ℕ => (max (1 - 2 * Real.log (d:ℝ) / Real.log (n:ℝ)) 0)^2
    let D := fun n : ℕ => ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ)*W n d
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ (E η N).filter (fun n => 9 ≤ n.primeFactorsList.length ∧ Odd n.primeFactorsList.length),
        max (D n) 0) ≤ (0.051+ε)*Y N) := by
  intro hcap
  dsimp only
  intro η hη hη' ε he
  obtain ⟨M,hM⟩ := OS.finalBound hcap hη hη' he
  refine ⟨M,fun N hN hEven => ?_⟩
  have hset : OS.tailSet η N =
      (((Finset.Ico 2 N).filter (fun n : ℕ => (N-n).Prime)).filter (fun n : ℕ =>
        Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(log (N:ℝ))^3 ∧
        (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ))).filter
        (fun n => 9≤n.primeFactorsList.length ∧ Odd n.primeFactorsList.length) := by
    ext n
    simp only [OS.tailSet,PrimeShape.A,mem_filter]
    tauto
  simpa only [hset,OS.coeff,PrimeShape.Y,PrimeShape.S,PrimeShape.C] using hM N hN hEven

end OTail
end

end OSPart
