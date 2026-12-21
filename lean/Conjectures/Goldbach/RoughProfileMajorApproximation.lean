import Conjectures.Goldbach.RoughProfileMajorApproximation.Volume
import Conjectures.Goldbach.RoughProfileMajorApproximation.Assembly
import Conjectures.Goldbach.RoughProfileMajorApproximation.Phases

/-! # Major arcs for the four rough profiles

Work with the prime measure of weight log(p)/p in the variable log(p). Its
continuous model in each reduced residue class is length divided by the totient.
Use the approved Siegel-Walfisz theorem and Abel summation for its discrepancy,
then a coordinatewise bounded variation argument for the product. Keeping the
true sum of the logarithms as the radial variable gives an exact density.
A second discrepancy argument recovers the phase. The simplex and unit sum
computations use RoughTwoThreeSimplexMasses, RoughOneSidedShapeLimit and
AlpogeWangRamanujanSumDivisorPhaseIdentity.

Worked out by allezgavin in Codex with GPT-6.3 Astra (principal proof, including
distribution, transfer, variation and factorization) and GPT-6.2 Sol (explicit
masses and passage from cumulative sums to phases). -/

set_option maxRecDepth 4096 in
theorem Conjectures.Goldbach.RoughProfileMajorApproximation : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)
    let Q := fun X : ℕ => ⌊(Real.log (X:ℝ))^500⌋₊
    let D := fun (X : ℕ) (β : ℝ) =>
      ∑ n ∈ Finset.Icc (2:ℕ) (2*X), e (n*β)/((Real.log (n:ℝ)):ℂ)
    let approx := fun (X : ℕ) (G : ℝ → ℂ) (c : ℝ) =>
      ∀ q a : ℕ, 1 ≤ q → q ≤ Q X → a ≤ q → a.Coprime q →
      ∀ β : ℝ, |β| ≤ (Q X:ℝ)/X →
        ‖G ((a:ℝ)/q + β) - (c:ℂ)*((ArithmeticFunction.moebius q:ℝ):ℂ) /
          ((q.totient:ℝ):ℂ) * D X β‖ ≤ (X:ℝ)/(Real.log (X:ℝ))^3000
    let rank := fun n : ℕ => n.primeFactorsList.length
    let W := fun n : ℕ => max (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
      (max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0)^2) 0
    let J := fun m : ℕ =>
      let x := Real.log (m.minFac:ℝ) / Real.log (m:ℝ)
      (0.2*min (x/0.249) 1 + 1.6*x)^2
    let big := fun n : ℕ => n ≤ (n.primeFactors.sup id)^2
    let f := fun i n : ℕ =>
      if i = 3 then (if rank n = 2 then J n else 0)
      else if ((i = 0 ∧ rank n = 2) ∨
        (rank n = 3 ∧ ((i = 1 ∧ big n) ∨ (i = 2 ∧ ¬big n)))) then W n else 0
    let F := fun (i X : ℕ) (t : ℝ) =>
      ∑ n ∈ (Finset.Icc 2 (2*X)).filter (fun n : ℕ =>
        Squarefree n ∧ (n:ℝ)^(0.000001:ℝ) ≤ (n.minFac:ℝ)), (f i n:ℂ) * e (n*t)
    let b := fun i : ℕ => if i=0 then (1.99999:ℝ) else if i=1 then 0.7725 else
      if i=2 then 0.355 else 0.919
    ∀ i : ℕ, i ≤ 3 → ∃ c : ℝ, b i ≤ c ∧ c ≤ 3 ∧
      ∃ K : ℕ, ∀ X : ℕ, K ≤ X → approx X (F i X) c) := by
  dsimp only
  intro i hi
  have hm :
      (if i=0 then (1.99999:ℝ) else if i=1 then 0.7725 else if i=2 then 0.355 else 0.919)
        ≤ RPM.mass (RPM.rnk i) i ∧ RPM.mass (RPM.rnk i) i ≤ 3 := by
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · exact RPM.b0
    · exact RPM.b1
    · exact RPM.b2
    · exact RPM.b3
  have hp : 0 ≤ RPM.mass (RPM.rnk i) i := by
    refine le_trans ?_ hm.1
    split_ifs <;> norm_num
  refine ⟨_,hm.1,hm.2,?_⟩
  let f₀ := fun (i n : ℕ) =>
    if i = 3 then (if RPM.rank n = 2 then RPM.J n else 0)
    else if ((i = 0 ∧ RPM.rank n = 2) ∨
      (RPM.rank n = 3 ∧ ((i = 1 ∧ n ≤ (n.primeFactors.sup id)^2) ∨
        (i = 2 ∧ ¬ n ≤ (n.primeFactors.sup id)^2)))) then RPM.W n else 0
  have hf (n : ℕ) : RPM.f i n = f₀ i n := by
    unfold RPM.f f₀ RPM.big
    split_ifs <;> rfl
  have hphase := RPM.phase_final i _ hp (RPM.f_nonneg i) (RPM.profiles hi rfl hp hm.2)
  unfold RPM.F at hphase
  simp_rw [hf] at hphase
  exact hphase
