import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
noncomputable section
namespace PrimeShape
open scoped Classical
open MeasureTheory Finset Filter Topology
def A := fun (η : ℝ) (N : ℕ) => (Finset.Ico (2:ℕ) N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ))
def lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
def mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
def Prefix : Prop :=
      ∀ k : ℕ, 1 ≤ k → ∀ a : ℝ, 0 < a →
      ∀ (s : ℕ) (B : Fin s → Fin (k+1) → ℝ) (c : Fin s → ℝ),
        let P := fun x : Fin (k+1) → ℝ => (∀ i, a ≤ x i) ∧ ∀ j, (∑ i, B j i * x i) ≤ c j
        let I := mass k 1 (fun x => if P x then 1 else 0)
        let T := fun N : ℕ =>
          (Fintype.piFinset (fun _ : Fin (k+1) => Finset.Icc 1 N)).filter (fun q =>
            let n := ∏ i, q i
            (∀ i, (q i).Prime) ∧ n ≤ N ∧ P (fun i => Real.log (q i) / Real.log n))
        MeasureTheory.Integrable I ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
          |Real.log N / N * ((T N).card:ℝ) / (k+1).factorial - (∫ y, I y)| ≤ ε
def shape (k : ℕ) (q : Fin (k+1) → ℕ) := fun i => Real.log (q i) / Real.log (∏ j, q j : ℕ)
def U (k : ℕ) := {x : Fin (k+1) → ℝ | (∀ i, 0 < x i) ∧ (∑ i, x i) = 1}
def K (k : ℕ) (a : ℝ) := {x : Fin (k+1) → ℝ | (∀ i, a ≤ x i) ∧ (∑ i, x i) = 1}
def T (k : ℕ) (a : ℝ) (N : ℕ) :=
    (Fintype.piFinset (fun _ : Fin (k+1) => Finset.Icc 1 N)).filter (fun q =>
      (∀ i, (q i).Prime) ∧ (∏ i, q i) ≤ N ∧ ∀ i, a ≤ shape k q i)
def B (k : ℕ) (a : ℝ) (N : ℕ) := (A a N).filter (fun n => n.primeFactorsList.length = k+1)
def X (k n : ℕ) (i : Fin (k+1)) := Real.log (n.primeFactorsList[i.val]?.getD 1) / Real.log n
def W (k : ℕ) (a : ℝ) (N : ℕ) (f : (Fin (k+1) → ℝ) → ℝ) :=
  Real.log N / N * (∑ q ∈ T k a N, f (shape k q)) / (k+1).factorial
def L (k : ℕ) (a : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) :=
  mass k 1 (fun x => if ∀ i, a ≤ x i then f x else 0)
def V (k : ℕ) (a : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) := ∫ y, L k a f y
def R (k : ℕ) (a : ℝ) (N : ℕ) (f : (Fin (k+1) → ℝ) → ℝ) :=
  Real.log N / N * (∑ n ∈ B k a N, f (X k n))
def fiber (k : ℕ) (a : ℝ) (N n : ℕ) := (T k a N).filter (fun q => (∏ i, q i) = n)
def C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
def S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
def Y := fun N : ℕ => S N*N/(Real.log (N:ℝ))^2
def D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
def ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
def Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
def H := fun (g : ℝ) (N m : ℕ) =>
      let R := ⌊(N:ℝ)^g⌋₊
      let c := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
        ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
      (∑ d ∈ (D N R).filter (fun d => d ∣ m), c d)^2
def box := fun (a : ℝ) (N d : ℕ) => (N:ℝ)^a ≤ d ∧ (d:ℝ) ≤ (N:ℝ)^(1-a)
def row := fun (a : ℝ) (N d : ℕ) => box a N d ∧ (N:ℝ)^a ≤ (d.minFac:ℝ)
def Rows : Prop :=
      ∀ a g : ℝ, 0 < a → a < 1/4 → 0 < g → g < 1/4 →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      ∀ (F : Finset ℕ) (l h : ℕ → ℕ) (c : ℕ → ℝ),
        let Q := fun d => (Finset.Icc (l d) (h d)).filter Nat.Prime
        (∀ d ∈ F, row a N d ∧ 0 ≤ c d ∧ c d ≤ 1 ∧
          ∀ q ∈ Q d, box a N q ∧ ((d*q:ℕ):ℝ)+(N:ℝ)/(Real.log N)^3 ≤ (N:ℝ)) →
        Real.log N / S N * (∑ d ∈ F, c d * ∑ q ∈ Q d, H g N (N-d*q)) ≤
          (1/g+ε)*(∑ d ∈ F, c d * ((Q d).card:ℝ)) + ε * N / Real.log N
def dOf (n : ℕ) := n / n.minFac
def ds (k : ℕ) (a : ℝ) (N : ℕ) := (B k a N).image dOf
def qs (k : ℕ) (a : ℝ) (N d : ℕ) := ((B k a N).filter (fun n => dOf n = d)).image Nat.minFac
def lo (k : ℕ) (a : ℝ) (N d : ℕ) := if h : (qs k a N d).Nonempty then (qs k a N d).min' h else 0
def hi (k : ℕ) (a : ℝ) (N d : ℕ) := if h : (qs k a N d).Nonempty then (qs k a N d).max' h else 0
def Q (k : ℕ) (a : ℝ) (N d : ℕ) := (Finset.Icc (lo k a N d) (hi k a N d)).filter Nat.Prime


private lemma pmPrimeList {k N n : ℕ} {a : ℝ} {q : Fin (k+1) → ℕ}
    (hq : q ∈ fiber k a N n) : List.Perm (List.ofFn q) n.primeFactorsList := by
  obtain ⟨ht, he⟩ := mem_filter.mp hq
  apply Nat.primeFactorsList_unique
  · rwa [Fin.prod_ofFn]
  · exact List.forall_mem_ofFn_iff.mpr (mem_filter.mp ht).2.1

private lemma pmSort {k N n : ℕ} {a : ℝ} {q : Fin (k+1) → ℕ}
    (hq : q ∈ fiber k a N n) :
    List.ofFn (q ∘ Tuple.sort q) = n.primeFactorsList :=
  (((Tuple.sort q).ofFn_comp_perm q).trans (pmPrimeList hq)).eq_of_pairwise'
    (Tuple.monotone_sort q).sortedLE_ofFn.pairwise (Nat.primeFactorsList_sorted n).pairwise

private lemma pmAct {k N n : ℕ} {a : ℝ} {q : Fin (k+1) → ℕ}
    (hq : q ∈ fiber k a N n) (σ : Equiv.Perm (Fin (k+1))) : q ∘ σ ∈ fiber k a N n := by
  obtain ⟨ht, he⟩ := mem_filter.mp hq
  obtain ⟨hq', hpq, hle, ha⟩ := mem_filter.mp ht
  have hprod : (∏ i, (q ∘ σ) i) = ∏ i, q i := Equiv.prod_comp σ q
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, fun i => hpq (σ i), hprod.trans_le hle, ?_⟩,
    hprod.trans he⟩
  · exact Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hq' (σ i))
  · intro i
    unfold shape
    rw [hprod]
    exact ha (σ i)

lemma fibers (k N n : ℕ) (a : ℝ) :
    (fiber k a N n).card ≤ (k+1).factorial ∧
    (Squarefree n → (fiber k a N n).Nonempty → (fiber k a N n).card = (k+1).factorial) := by
  classical
  have hc : (univ : Finset (Equiv.Perm (Fin (k+1)))).card = (k+1).factorial := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  have hupper : (fiber k a N n).card ≤ (k+1).factorial := by
    rw [← hc]
    apply card_le_card_of_injOn (fun q => Tuple.sort q)
    · exact fun q _ => mem_univ _
    · intro q hq r hr he
      change Tuple.sort q = Tuple.sort r at he
      have heq := List.ofFn_injective ((pmSort hq).trans (pmSort hr).symm)
      rw [he] at heq
      exact (Tuple.sort r).surjective.injective_comp_right heq
  refine ⟨hupper, ?_⟩
  rintro hs ⟨q, hq⟩
  have hu : Function.Injective q := List.nodup_ofFn.mp
    ((pmPrimeList hq).symm.nodup ((Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs))
  apply le_antisymm hupper
  rw [← hc]
  apply card_le_card_of_injOn (fun σ : Equiv.Perm (Fin (k+1)) => q ∘ σ)
  · exact fun σ _ => pmAct hq σ
  · intro σ _ τ _ he
    exact Equiv.ext (fun i => hu (congrFun he i))

lemma shapePerm (k N n : ℕ) (a : ℝ) (q : Fin (k+1) → ℕ)
    (hq : q ∈ fiber k a N n) : n.primeFactorsList.length = k+1 ∧
      ∃ σ : Equiv.Perm (Fin (k+1)), shape k q = X k n ∘ σ := by
  have he := pmSort hq
  refine ⟨by rw [← he, List.length_ofFn], (Tuple.sort q).symm, ?_⟩
  have hval (i : Fin (k+1)) : n.primeFactorsList[i.val]?.getD 1 = q (Tuple.sort q i) := by
    rw [← he, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt)]
    rw [List.getElem_ofFn]; rfl
  funext i
  unfold shape
  rw [(mem_filter.mp hq).2, Function.comp_apply, X, hval, Equiv.apply_symm_apply]

lemma exactSum
    (sm : ∀ (k N : ℕ) (a : ℝ) (q : Fin (k+1) → ℕ), q ∈ T k a N →
      shape k q ∈ K k a ∧ shape k q ∈ U k)
    (k N n : ℕ) (a : ℝ) (f : (Fin (k+1) → ℝ) → ℝ)
    (hf : ∀ x ∈ U k, ∀ σ : Equiv.Perm (Fin (k+1)), f (x ∘ σ) = f x)
    (hs : Squarefree n) (hne : (fiber k a N n).Nonempty) :
    (∑ q ∈ fiber k a N n, f (shape k q)) / (k+1).factorial = f (X k n) := by
  have hval : ∀ q ∈ fiber k a N n, f (shape k q) = f (X k n) := by
    intro q hq
    obtain ⟨_, σ, hσ⟩ := shapePerm k N n a q hq
    have hu := (sm k N a q (mem_filter.mp hq).1).2
    have he : shape k q ∘ σ.symm = X k n := by
      funext i
      rw [hσ, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply]
    exact (hf _ hu σ.symm).symm.trans (congrArg f he)
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
    (fibers k N n a).2 hs hne, mul_comm]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast (Nat.factorial_ne_zero (k+1)))


private lemma supportLower {n p : ℕ} (a : ℝ) (hn : 2 ≤ n) (hp : Nat.Prime p) :
    a ≤ Real.log p / Real.log n ↔ (n:ℝ)^a ≤ (p:ℝ) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [le_div_iff₀ (Real.log_pos hn'),
    ← Real.log_le_log_iff (Real.rpow_pos_of_pos hn0 a) hp0, Real.log_rpow hn0]

private lemma supportProd {k : ℕ} {q : Fin (k+1) → ℕ} (hq : ∀ i, (q i).Prime) :
    2 ≤ ∏ i, q i := by
  have hp : 0 < ∏ i, q i := Finset.prod_pos fun i _ ↦ (hq i).pos
  exact (hq 0).two_le.trans (Nat.le_of_dvd hp (Finset.dvd_prod_of_mem q (mem_univ 0)))

lemma support (k N n : ℕ) (a : ℝ) (ha : 0 < a) :
    (fiber k a N n).Nonempty ↔ 2 ≤ n ∧ n ≤ N ∧
      n.primeFactorsList.length = k+1 ∧ (n:ℝ)^a ≤ (n.minFac:ℝ) := by
  constructor
  · rintro ⟨q,hq⟩
    have ht : q ∈ T k a N := (mem_filter.mp hq).1
    have eq : ∏ i, q i = n := (mem_filter.mp hq).2
    subst n
    have hpr : ∀ i, (q i).Prime := (mem_filter.mp ht).2.1
    have hN := (mem_filter.mp ht).2.2.1
    have hx := (mem_filter.mp ht).2.2.2
    have hlow := supportProd hpr
    let m := ∏ i, q i
    have hp : (List.ofFn q).Perm m.primeFactorsList :=
      Nat.primeFactorsList_unique (List.prod_ofFn (f := q))
        (List.forall_mem_ofFn_iff.mpr hpr)
    refine ⟨hlow,hN,?_,?_⟩
    · exact hp.length_eq.symm.trans List.length_ofFn
    · have h2 : 2 ≤ m := hlow
      have hm : m.minFac ∈ List.ofFn q := hp.mem_iff.mpr
        ((Nat.mem_primeFactorsList (by omega : m ≠ 0)).mpr
          ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩)
      obtain ⟨i, hi⟩ := (List.mem_ofFn' q _).mp hm
      have ht := (supportLower a hlow (hpr i)).mp (hx i)
      rw [hi] at ht
      exact ht
  · rintro ⟨hn,hnN,hL,hlo⟩
    let q := fun i : Fin (k+1) ↦ n.primeFactorsList.get (Fin.cast hL.symm i)
    have he : List.ofFn q = n.primeFactorsList :=
      (List.ofFn_congr hL n.primeFactorsList.get).symm.trans (List.ofFn_get _)
    have hprod : (∏ i, q i) = n := by
      rw [← List.prod_ofFn, he, Nat.prod_primeFactorsList (by omega : n ≠ 0)]
    have hmem (i : Fin (k+1)) : q i ∈ n.primeFactorsList :=
      List.get_mem _ _
    have hpr (i : Fin (k+1)) := Nat.prime_of_mem_primeFactorsList (hmem i)
    refine ⟨q, mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,
        hpr,hprod.le.trans hnN,?_⟩,hprod⟩⟩
    · intro i
      exact mem_Icc.mpr ⟨(hpr i).pos,(Nat.le_of_mem_primeFactorsList (hmem i)).trans hnN⟩
    · intro i
      unfold shape
      rw [hprod, supportLower a hn (hpr i)]
      have hmin := Nat.minFac_le_of_dvd (hpr i).two_le (Nat.dvd_of_mem_primeFactorsList (hmem i))
      exact hlo.trans (by exact_mod_cast hmin)

lemma shapeMem (k N : ℕ) (a : ℝ) (q : Fin (k+1) → ℕ) (hq : q ∈ T k a N) :
    shape k q ∈ K k a ∧ shape k q ∈ U k := by
  obtain ⟨-, hpr, -, hlow⟩ := mem_filter.mp hq
  have hn : (1:ℝ) < (∏ i, q i : ℕ) := by
    exact_mod_cast (show 1 < ∏ i, q i from supportProd hpr)
  have hp (i : Fin (k+1)) : (1:ℝ) < q i := by exact_mod_cast (hpr i).one_lt
  have hs : ∑ i, shape k q i = 1 := by
    unfold shape
    rw [← Finset.sum_div]
    have he : Real.log (∏ i, q i : ℕ) = ∑ i, Real.log (q i) := by
      rw [Nat.cast_prod, Real.log_prod (fun i _ ↦ (zero_lt_one.trans (hp i)).ne')]
    rw [← he, div_self (Real.log_pos hn).ne']
  exact ⟨⟨hlow, hs⟩, ⟨fun i ↦ div_pos (Real.log_pos (hp i)) (Real.log_pos hn), hs⟩⟩


private lemma liftSumOne (k : ℕ) (y : Fin k → ℝ) :
    ∑ i, lift k 1 y i = 1 := by
  rw [Fin.sum_univ_castSucc]
  have he (i : Fin k) : lift k 1 y i.castSucc = y i := by simp [lift, i.isLt]
  simp only [he]
  simp [lift]

private lemma liftDifference {k : ℕ} {a δ : ℝ}
    {f g : (Fin (k+1) → ℝ) → ℝ} (hg : ∀ x ∈ K k a, |f x-g x| ≤ δ)
    (y : Fin k → ℝ) :
    |L k a f y - L k a g y| ≤ δ * L k a (fun _ => 1) y := by
  unfold L mass
  dsimp only
  by_cases hpos : ∀ i, 0 < lift k 1 y i
  · simp only [ite_eq_left hpos]
    by_cases hcut : ∀ i, a ≤ lift k 1 y i
    · have hd : 0 ≤ (((k+1).factorial : ℝ) * ∏ i, lift k 1 y i) :=
        mul_nonneg (by positivity) (prod_nonneg (fun i _ => (hpos i).le))
      simp only [ite_eq_left hcut]
      rw [← sub_div, abs_div, abs_of_nonneg hd, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (hg _ ⟨hcut, liftSumOne k y⟩) hd
    · simp [hcut]
  · simp [hpos]

private lemma weightDifference {k N : ℕ} {a δ : ℝ}
    {f g : (Fin (k+1) → ℝ) → ℝ} (hg : ∀ x ∈ K k a, |f x-g x| ≤ δ)
    (hs : ∀ q ∈ T k a N, shape k q ∈ K k a ∧ shape k q ∈ U k) (hN : 1 ≤ N) :
    |W k a N f - W k a N g| ≤ δ * W k a N (fun _ => 1) := by
  have ht : 0 ≤ Real.log N / N :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hN)) (by positivity)
  have hsum :
      |∑ q ∈ T k a N, (f (shape k q) - g (shape k q))| ≤
      δ * ∑ _q ∈ T k a N, (1:ℝ) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro q hq
    simpa using hg _ (hs q hq).1
  unfold W
  rw [← sub_div, ← mul_sub, ← Finset.sum_sub_distrib, abs_div, abs_mul,
    abs_of_nonneg ht, abs_of_nonneg (by positivity : 0 ≤ ((k+1).factorial:ℝ)),
    ← mul_div_assoc, mul_left_comm δ]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum ht) (by positivity)

lemma continuousLimit (h : Prefix) (k : ℕ) (hk : 1 ≤ k) (a : ℝ) (ha : 0 < a)
    (f : (Fin (k+1) → ℝ) → ℝ) (hf : ContinuousOn f (U k))
    (ap : ∀ ε : ℝ, 0 < ε → ∃ g : (Fin (k+1) → ℝ) → ℝ,
      (∀ x ∈ K k a, |f x-g x| ≤ ε) ∧ ∀ h : Prefix, 1 ≤ k →
        Integrable (L k a g) ∧ Tendsto (fun N => W k a N g) atTop (𝓝 (V k a g)))
    (one : Integrable (L k a (fun _ => 1)) ∧
      Tendsto (fun N => W k a N (fun _ => 1)) atTop (𝓝 (V k a (fun _ => 1))))
    (sm : ∀ (N : ℕ) (q : Fin (k+1) → ℕ), q ∈ T k a N → shape k q ∈ K k a ∧ shape k q ∈ U k) :
    Integrable (L k a f) ∧ Tendsto (fun N => W k a N f) atTop (𝓝 (V k a f)) := by
  let u : (Fin (k+1) → ℝ) → ℝ := fun _ => 1
  -- The approximants give a measurable representative by pointwise convergence.
  have meas : AEStronglyMeasurable (L k a f) volume := by
    let d := fun n : ℕ => 1 / ((n : ℝ) + 1)
    have hd (n : ℕ) : 0 < d n := by unfold d; positivity
    choose g hg hg' using fun n : ℕ => ap _ (hd n)
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hg' n h hk).1.aestronglyMeasurable) (Eventually.of_forall ?_)
    intro y
    have hlim : Tendsto (fun n => d n * L k a u y) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (show Tendsto d atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).mul_const
          (L k a u y)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_comm, Real.dist_eq]
    exact (liftDifference (hg n) y).trans_lt hn
  have hi : Integrable (L k a f) := by
    obtain ⟨g, hg, hg'⟩ := ap 1 zero_lt_one
    have ig := (hg' h hk).1
    have hi' : Integrable (L k a f - L k a g) := by
      apply one.1.mono' (meas.sub ig.aestronglyMeasurable)
      apply Eventually.of_forall
      intro y
      simpa only [Pi.sub_apply, Real.norm_eq_abs, one_mul] using liftDifference hg y
    simpa using hi'.add ig
  refine ⟨hi, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let d := ε / (3 + 2 * |V k a u|)
  have hd : 0 < d := by unfold d; positivity
  have he : d * (3 + 2 * |V k a u|) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨g, hg, hg'⟩ := ap d hd
  obtain ⟨ig, hconv⟩ := hg' h hk
  have hV : |V k a f - V k a g| ≤ d * V k a u := by
    unfold V
    rw [← integral_sub hi ig, ← integral_const_mul, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (one.1.const_mul d)
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs]
    exact liftDifference hg y
  filter_upwards [eventually_ge_atTop 1,
    one.2.eventually (gt_mem_nhds (show V k a u < V k a u + 1 by linarith)),
    Metric.tendsto_nhds.mp hconv d hd] with N hN h1 h2
  have hw := weightDifference hg (sm N) hN
  change W k a N u < V k a u + 1 at h1
  have hw' := hw.trans (mul_le_mul_of_nonneg_left h1.le hd.le)
  rw [Real.dist_eq] at h2 ⊢
  have hm := mul_le_mul_of_nonneg_left (le_abs_self (V k a u)) hd.le
  change |W k a N g - V k a g| < d at h2
  change |W k a N f - V k a f| < ε
  rw [abs_lt] at h2 ⊢
  rw [abs_le] at hw' hV
  constructor <;> linarith


lemma indicator (h : Prefix) (k : ℕ) (hk : 1 ≤ k) (a : ℝ) (ha : 0 < a)
    (P : (Fin (k+1) → ℝ) → Prop) [DecidablePred P]
    (hP : ∃ (s : ℕ) (b : Fin s → Fin (k+1) → ℝ) (c : Fin s → ℝ),
      ∀ x, P x ↔ ∀ j, (∑ i, b j i * x i) ≤ c j) :
    let f := fun x => if P x then (1:ℝ) else 0
    Integrable (L k a f) ∧ Tendsto (fun N => W k a N f) atTop (𝓝 (V k a f)) := by
  classical
  obtain ⟨s,b,c,hp⟩ := hP
  let Q := fun x : Fin (k+1) → ℝ => (∀ i, a ≤ x i) ∧ ∀ j, (∑ i, b j i * x i) ≤ c j
  let I := mass k 1 (fun x => if Q x then 1 else 0)
  let F := fun N : ℕ =>
    (Fintype.piFinset (fun _ : Fin (k+1) => Finset.Icc 1 N)).filter (fun q =>
      (∀ i, (q i).Prime) ∧ (∏ i, q i) ≤ N ∧ Q (shape k q))
  let f := fun x => if P x then (1:ℝ) else 0
  have hL : L k a f = I := by
    unfold L I
    apply congrArg (mass k 1)
    funext x
    by_cases hx : ∀ i, a ≤ x i
    · simp [f, Q, hx, hp x]
    · simp [f, Q, hx]
  have hF (N : ℕ) : (T k a N).filter (fun q => P (shape k q)) = F N := by
    ext q
    simp only [T,F,mem_filter,Q,hp]
    tauto
  have hw (N : ℕ) :
      W k a N f = Real.log N / N * ((F N).card:ℝ) / (k+1).factorial := by
    unfold W f
    rw [sum_boole,hF]
  obtain ⟨hi,ht⟩ := h k hk a ha s b c
  change Integrable I at hi
  change Integrable (L k a f) ∧ Tendsto (fun N => W k a N f) atTop (𝓝 (V k a f))
  refine ⟨hL.symm ▸ hi, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨M,hM⟩ := ht (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop M] with N hN
  rw [Real.dist_eq, hw,V,hL]
  exact lt_of_le_of_lt (hM N hN) (by linarith)

private def apGood (k : ℕ) (a : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) : Prop :=
  Integrable (L k a f) ∧ Tendsto (fun N => W k a N f) atTop (𝓝 (V k a f))

private lemma apLin {k : ℕ} {a : ℝ} {f g u : (Fin (k+1) → ℝ) → ℝ} (r : ℝ)
    (hf : apGood k a f) (hg : apGood k a g) (hu : apGood k a u) :
    apGood k a (fun x => f x - g x + r*u x) := by
  have hL : L k a (fun x => f x - g x + r*u x) =
      fun y => L k a f y - L k a g y + r*L k a u y := by
    funext y
    simp only [L,mass]
    split_ifs <;> ring
  have hw (N : ℕ) : W k a N (fun x => f x - g x + r*u x) =
      W k a N f - W k a N g + r*W k a N u := by
    unfold W
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
    ring
  have hV : V k a (fun x => f x - g x + r*u x) = V k a f - V k a g + r*V k a u := by
    unfold V
    have hfg : Integrable (fun y => L k a f y - L k a g y) := hf.1.sub hg.1
    rw [hL,integral_add hfg (hu.1.const_mul r),
      integral_sub hf.1 hg.1,integral_const_mul]
  unfold apGood
  rw [hL,hV]
  simp only [hw]
  exact ⟨(hf.1.sub hg.1).add (hu.1.const_mul r), (hf.2.sub hg.2).add (hu.2.const_mul r)⟩

private def apPoly {k : ℕ} (P : (Fin (k+1) → ℝ) → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → Fin (k+1) → ℝ) (c : ι → ℝ),
    ∀ x, P x ↔ ∀ j, (∑ i, b j i * x i) ≤ c j

private lemma apInd {k : ℕ} {a : ℝ} (h : Prefix) (hk : 1 ≤ k) (ha : 0 < a)
    (P : (Fin (k+1) → ℝ) → Prop) [DecidablePred P] (hp : apPoly P) :
    apGood k a (fun x => if P x then 1 else 0) := by
  apply indicator h k hk a ha P
  obtain ⟨ι,hι,b,c,hbc⟩ := hp
  let : Fintype ι := hι
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, fun j => b (e j), fun j => c (e j), fun x => ?_⟩
  rw [hbc]
  exact ⟨fun hh j => hh _, fun hh j => by simpa using hh (e.symm j)⟩

private lemma apBoth {k : ℕ} {P Q : (Fin (k+1) → ℝ) → Prop}
    (hp : apPoly P) (hq : apPoly Q) : apPoly (fun x => P x ∧ Q x) := by
  obtain ⟨ι,hι,b,c,hbc⟩ := hp
  obtain ⟨κ,hκ,d,e,hde⟩ := hq
  let : Fintype ι := hι
  let : Fintype κ := hκ
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim b d, Sum.elim c e, ?_⟩
  intro x
  change (P x ∧ Q x) ↔ _
  rw [hbc,hde]
  constructor
  · rintro ⟨hb,hd⟩ (i|j)
    · exact hb i
    · exact hd j
  · intro h
    exact ⟨fun i => h (.inl i), fun j => h (.inr j)⟩

private lemma apBall {k : ℕ} (y : Fin (k+1) → ℝ) (r : ℝ) (hr : 0 < r) :
    apPoly (fun x => dist x y ≤ r) := by
  let U := fun x : Fin (k+1) → ℝ => ∀ i, x i ≤ r+y i
  let V := fun x : Fin (k+1) → ℝ => ∀ i, -x i ≤ r-y i
  have he : (fun x => dist x y ≤ r) = (fun x => U x ∧ V x) := by
    funext x
    apply propext
    rw [dist_pi_le_iff hr.le]
    constructor
    · intro h
      constructor
      · intro i
        have hh := h i
        rw [Real.dist_eq,abs_le] at hh
        linarith
      · intro i
        have hh := h i
        rw [Real.dist_eq,abs_le] at hh
        linarith
    · rintro ⟨hu,hv⟩ i
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [hu i,hv i]
  rw [he]
  apply apBoth
  · refine ⟨Fin (k+1), inferInstance, fun j i => if j=i then 1 else 0, fun j => r+y j, ?_⟩
    intro x
    simp [U,ite_mul]
  · refine ⟨Fin (k+1), inferInstance, fun j i => if j=i then -1 else 0, fun j => r-y j, ?_⟩
    intro x
    simp [V,ite_mul]

private lemma apCompact (k : ℕ) (a : ℝ) (ha : 0 < a) : IsCompact (K k a) := by
  apply (isCompact_Icc (a:=fun _ : Fin (k+1) => a) (b:=fun _ => (1:ℝ))).of_isClosed_subset
  · have h1 : IsClosed {x : Fin (k+1) → ℝ | ∀ i, a ≤ x i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin (k+1) → ℝ | (∑ i, x i) = 1} :=
      isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
    exact h1.inter h2
  · rintro x ⟨hx,hx'⟩
    refine ⟨hx,fun i => ?_⟩
    exact (single_le_sum (f:=x) (fun j _ => ha.le.trans (hx j)) (mem_univ i)).trans_eq hx'

private lemma apCover {k : ℕ} {a : ℝ} (ha : 0 < a)
    (f : (Fin (k+1) → ℝ) → ℝ) (ε r : ℝ) (hr : 0 < r)
    (hh : ∀ x ∈ K k a, ∀ y ∈ K k a, dist x y ≤ r → |f x - f y| ≤ ε)
    (s : Finset (K k a)) :
    ∃ g : (Fin (k+1) → ℝ) → ℝ,
      (∀ x ∈ K k a, (∃ y ∈ s, dist x y.val ≤ r) → |f x-g x| ≤ ε) ∧
      ∀ _h : Prefix, 1 ≤ k → ∀ (P : (Fin (k+1) → ℝ) → Prop) [DecidablePred P],
        apPoly P → apGood k a (fun x => if P x then g x else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, ?_, ?_⟩
    · simp
    · intro h hk P _ hp
      exact apInd h hk ha P hp
  | @insert y s _ ih =>
    obtain ⟨g,hg,hl⟩ := ih
    let Q := fun x => dist x y.val ≤ r
    refine ⟨fun x => if Q x then f y.val else g x, ?_, ?_⟩
    · intro x hx hc
      change |f x - (if Q x then f y.val else g x)| ≤ ε
      by_cases hq : Q x
      · rw [ite_eq_left hq]
        exact hh x hx y.val y.property hq
      · rw [ite_eq_right hq]
        apply hg x hx
        obtain ⟨z,hz,hxz⟩ := hc
        rcases mem_insert.mp hz with he|hz'
        · subst z
          exact (hq hxz).elim
        · exact ⟨z,hz',hxz⟩
    · intro h hk P _ hp
      let U := fun x => P x ∧ Q x
      have hu : apPoly U := apBoth hp (apBall y.val r hr)
      have hl' := apLin (f y.val) (hl h hk P hp) (hl h hk U hu) (apInd h hk ha U hu)
      have he : (fun x => if P x then (if Q x then f y.val else g x) else 0) =
          (fun x => (if P x then g x else 0) - (if U x then g x else 0)
            + f y.val * (if U x then 1 else 0)) := by
        funext x
        by_cases h1 : P x <;> by_cases h2 : Q x <;> simp [U,h1,h2]
      rw [he]
      exact hl'

lemma approx (k : ℕ) (a : ℝ) (ha : 0 < a)
    (f : (Fin (k+1) → ℝ) → ℝ) (hf : ContinuousOn f (U k)) (ε : ℝ) (he : 0 < ε) :
    ∃ g : (Fin (k+1) → ℝ) → ℝ, (∀ x ∈ K k a, |f x-g x| ≤ ε) ∧
      ∀ h : Prefix, 1 ≤ k → Integrable (L k a g) ∧
        Tendsto (fun N => W k a N g) atTop (𝓝 (V k a g)) := by
  have hc := apCompact k a ha
  have hsub : K k a ⊆ U k := by
    rintro x ⟨hx,hs⟩
    exact ⟨fun i => ha.trans_le (hx i),hs⟩
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous (hf.mono hsub)) ε he
  have hr : 0 < δ/2 := by positivity
  have hm : ∀ x ∈ K k a, ∀ y ∈ K k a, dist x y ≤ δ/2 → |f x-f y| ≤ ε := by
    intro x hx y hy hxy
    rw [← Real.dist_eq]
    exact (hmod x hx y hy (by linarith)).le
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover
    (fun y : K k a => Metric.ball y.val (δ/2)) (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self hr⟩)
  obtain ⟨g,hg,hl⟩ := apCover ha f ε (δ/2) hr hm s
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hs hx)
    obtain ⟨hy',hy''⟩ := Set.mem_iUnion.mp hy
    exact hg x hx ⟨y,hy',(Metric.mem_ball.mp hy'').le⟩
  · intro h hk
    have ht : apPoly (k:=k) (fun _ => True) := by
      refine ⟨Fin 0,inferInstance,fun _ _ => 0,fun _ => 0,?_⟩
      simp
    have hG := hl h hk _ ht
    simp only [ite_true] at hG
    exact hG
private lemma oeCPos : 0 < C := by
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1)^2 else 0
  have hs : Summable f := by
    have h := (Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)).mul_left 4
    refine h.of_nonneg_of_le ?_ ?_
    · intro p
      unfold f
      split <;> positivity
    · intro p
      unfold f
      split
      · next hp =>
          have h2 : 2 < (p : ℝ) := by exact_mod_cast hp.2
          have h1 : 0 < (p : ℝ) - 1 := by linarith
          have h0 : 0 < (p : ℝ) := by linarith
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg ((p : ℝ) - 2)]
      · positivity
  have hp : ∀ p, 0 < 1 + -f p := by
    intro p
    unfold f
    split
    · next hp =>
        have h2 : 2 < (p : ℝ) := by exact_mod_cast hp.2
        have hsq : 1 < ((p : ℝ) - 1)^2 := by nlinarith
        rw [← sub_eq_add_neg, sub_pos]
        exact (div_lt_one (by linarith)).mpr hsq
    · simp
  have heq : C = ∏' p : ℕ, (1 + -f p) := by
    unfold C
    congr 1
    funext p
    unfold f
    split <;> simp [sub_eq_add_neg]
  rw [heq, ← Real.rexp_tsum_eq_tprod hp (Real.summable_log_one_add_of_summable hs.neg)]
  exact Real.exp_pos _

lemma sPos (N : ℕ) : 0 < S N := by
  unfold S
  refine mul_pos (mul_pos (by norm_num) oeCPos) (Finset.prod_pos ?_)
  intro p hp
  have h2 : 2 < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_pos (by linarith) (by linarith)

private lemma weightBound (k : ℕ) (a : ℝ) (ha : 0 < a)
    (f : (Fin (k+1) → ℝ) → ℝ) (hf : ContinuousOn f (U k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K k a, f x ≤ C := by
  have hk : IsCompact (K k a) := by
    have sub : K k a ⊆ Set.Icc (fun _ => (0:ℝ)) (fun _ => (1:ℝ)) := by
      intro x hx
      have nn : ∀ i, 0 ≤ x i := fun i => ha.le.trans (hx.1 i)
      exact ⟨nn,fun i => (single_le_sum (f := x) (fun j _ => nn j) (mem_univ i)).trans hx.2.le⟩
    have hc : IsClosed (K k a) := by
      have eq : K k a = (⋂ i, {x : Fin (k+1) → ℝ | a ≤ x i}) ∩ {x | (∑ i, x i) = 1} := by
        ext x; simp [K]
      rw [eq]
      exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
        (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
    exact isCompact_Icc.of_isClosed_subset hc sub
  obtain ⟨C,hC⟩ := hk.bddAbove_image (hf.mono (show K k a ⊆ U k from
    fun x hx => ⟨fun i => ha.trans_le (hx.1 i),hx.2⟩))
  exact ⟨max C 0,le_max_right _ _,fun x hx => (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)⟩

def contrib (k : ℕ) (a : ℝ) (N n : ℕ) (f : (Fin (k+1) → ℝ) → ℝ) :=
  (∑ q ∈ fiber k a N n, f (shape k q)) / (k+1).factorial

private lemma regroup (k : ℕ) (a : ℝ) (N : ℕ) (f : (Fin (k+1) → ℝ) → ℝ)
    (hs : ∀ n, (fiber k a N n).Nonempty → 2 ≤ n ∧ n ≤ N) :
    W k a N f = Real.log N / N * ∑ n ∈ Icc 2 N, contrib k a N n f := by
  have proj : ∀ q ∈ T k a N, (∏ i, q i) ∈ Icc 2 N :=
    fun q hq => mem_Icc.mpr (hs _ ⟨q, mem_filter.mpr ⟨hq,rfl⟩⟩)
  unfold W contrib fiber
  rw [← sum_div, sum_fiberwise_of_maps_to (g := fun q : Fin (k+1) → ℕ => ∏ i, q i) proj (fun q => f (shape k q)), mul_div_assoc]

private lemma coNN (k N n : ℕ) (a : ℝ) (f : (Fin (k+1) → ℝ) → ℝ)
    (hn : ∀ x ∈ U k, 0 ≤ f x) : 0 ≤ contrib k a N n f :=
  div_nonneg (sum_nonneg fun q hq => hn _ (shapeMem k N a q (mem_filter.mp hq).1).2)
    (Nat.cast_nonneg _)

private lemma coRG (k N : ℕ) (a : ℝ) (ha : 0 < a) (f : (Fin (k+1) → ℝ) → ℝ) :
    W k a N f = Real.log N / N * ∑ n ∈ Icc 2 N, contrib k a N n f := by
  apply regroup
  intro n hn
  obtain ⟨hl,hh,_⟩ := (support k N n a ha).mp hn
  exact ⟨hl,hh⟩


private lemma fullShape (h : Prefix) (k : ℕ) (hk : 1 ≤ k) (a : ℝ) (ha : 0 < a)
    (f : (Fin (k+1) → ℝ) → ℝ) (hf : ContinuousOn f (U k)) :
    Integrable (L k a f) ∧ Tendsto (fun N => W k a N f) atTop (𝓝 (V k a f)) := by
  apply continuousLimit h k hk a ha f hf (approx k a ha f hf) _ (fun N => shapeMem k N a)
  simpa only [ite_true] using indicator h k hk a ha (fun _ => True)
    ⟨0, fun _ _ => 0, fun _ => 0, by simp⟩



lemma vadd (k : ℕ) (a : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (t : ℝ)
    (hf : Integrable (L k a f)) (hi : Integrable (L k a (fun _ => 1))) :
    V k a (fun x => f x + 2*t) = V k a f + 2*t * V k a (fun _ => 1) := by
  have he : L k a (fun x => f x + 2*t) =
      fun y => L k a f y + 2*t * L k a (fun _ => 1) y := by
    funext y
    unfold L mass
    dsimp only
    by_cases hp : ∀ i, 0 < lift k 1 y i
    · by_cases ha : ∀ i, a ≤ lift k 1 y i
      · simp only [ite_eq_left hp, ite_eq_left ha, add_div, ← mul_div_assoc, mul_one]
      · simp [hp, ha]
    · simp [hp]
  unfold V
  rw [he, integral_add hf (hi.const_mul (2*t)), integral_const_mul]

lemma xm (k N n : ℕ) (a : ℝ) (ha : 0 < a) (hr : n.primeFactorsList.length = k+1)
    (hn : 2 ≤ n) (hu : n ≤ N) (hp : (N:ℝ)^a ≤ (n.minFac:ℝ)) :
    X k n ∈ K k a ∧ X k n ∈ U k := by
  obtain ⟨q,hq⟩ := (support k N n a ha).mpr
    ⟨hn, hu, hr, (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) ha.le).trans hp⟩
  obtain ⟨_,σ,he⟩ := shapePerm k N n a q hq
  have hm := (shapeMem k N a q (mem_filter.mp hq).1).1
  have low (i : Fin (k+1)) : a ≤ X k n i := by
    have hb := hm.1 (σ.symm i)
    rwa [he, Function.comp_apply, Equiv.apply_symm_apply] at hb
  have hs : ∑ i, X k n i = 1 := by
    rw [← Equiv.sum_comp σ (X k n)]
    simpa only [he, Function.comp_apply] using hm.2
  exact ⟨⟨low,hs⟩,⟨fun i => ha.trans_le (low i),hs⟩⟩


private lemma boxCore {k N d p : ℕ} {a : ℝ} (hk : 1 ≤ k)
    (hp : p ∈ qs k a N d) :
    p.Prime ∧ 2 ≤ d ∧ d.primeFactorsList.length = k ∧ Squarefree d ∧ p < d.minFac ∧
      (N:ℝ)^a ≤ (p:ℝ) ∧ d*p ≤ N ∧
      ((d*p:ℕ):ℝ)+(N:ℝ)/(Real.log N)^3 ≤ (N:ℝ) ∧
      (N:ℝ) ≤ ((d*p:ℕ):ℝ)*(Real.log N)^3 := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
  obtain ⟨hB,rfl⟩ := mem_filter.mp hn
  obtain ⟨hA,hr⟩ := mem_filter.mp hB
  obtain ⟨hi,hs,_,hl,hu,hp⟩ := mem_filter.mp hA
  obtain ⟨hn,hN⟩ := mem_Ico.mp hi
  have prime := Nat.minFac_prime (by omega : n ≠ 1)
  have prod : dOf n * n.minFac = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have hpos : 0 < dOf n := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ prod) (by omega)
  have sf : Squarefree (dOf n * n.minFac) := by rwa [prod]
  obtain ⟨hcp,hs',_⟩ := Nat.squarefree_mul_iff.mp sf
  have hlen := (Nat.perm_primeFactorsList_mul hpos.ne' prime.ne_zero).length_eq
  rw [prod,hr,List.length_append,Nat.primeFactorsList_prime prime,List.length_singleton] at hlen
  have hdk : (dOf n).primeFactorsList.length = k := by omega
  have hd : 2 ≤ dOf n := (Nat.primeFactorsList_ne_nil _).mp (by
    intro h
    rw [h,List.length_nil] at hdk
    omega)
  have hf : n.minFac < (dOf n).minFac := by
    have hd' := Nat.minFac_prime (by omega : dOf n ≠ 1)
    have hle : n.minFac ≤ (dOf n).minFac := Nat.minFac_le_of_dvd hd'.two_le
      ((Nat.minFac_dvd _).trans (dvd_of_mul_right_eq _ prod))
    refine lt_of_le_of_ne hle ?_
    intro he
    exact prime.coprime_iff_not_dvd.mp hcp.symm (he.symm ▸ Nat.minFac_dvd _)
  refine ⟨prime,hd,hdk,hs',hf,hp,?_,?_,?_⟩
  · rw [prod]; exact hN.le
  · rw [prod, add_comm, ← le_sub_iff_add_le]
    have hlog := Real.log_pos (by exact_mod_cast (by omega : 1 < N) : (1:ℝ) < N)
    rw [div_le_iff₀ (by positivity), ← Nat.cast_sub hN.le]
    exact hu
  · rwa [prod]

private lemma boxUpper {a : ℝ} {N d q : ℕ} (hN : 2 ≤ N)
    (hl : (N:ℝ)^a ≤ (q:ℝ)) (hu : d*q ≤ N) : (d:ℝ) ≤ (N:ℝ)^(1-a) := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [Real.rpow_sub hn', Real.rpow_one, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d)).trans (by exact_mod_cast hu)

private lemma boxMin {d q : ℕ} (hd : 2 ≤ d) (hq : q.Prime) (hf : q < d.minFac) :
    (d*q).minFac = q := by
  have hprod := Nat.mul_le_mul hd hq.two_le
  have hp := Nat.minFac_prime (by omega : d*q ≠ 1)
  rcases hp.dvd_mul.mp (Nat.minFac_dvd _) with h|h
  · have hle := Nat.minFac_le_of_dvd hp.two_le h
    have hle' := Nat.minFac_le_of_dvd hq.two_le (dvd_mul_left q d)
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h

lemma boxes (k : ℕ) (hk : 1 ≤ k) (a : ℝ) (ha : 0 < a) (N : ℕ) (hN : 2 ≤ N)
    (d : ℕ) (hd : d ∈ ds k a N) :
    row a N d ∧ 2 ≤ d ∧ d.primeFactorsList.length = k ∧ lo k a N d ∈ Q k a N d ∧
    ∀ q ∈ Q k a N d, box a N q ∧ ((d*q:ℕ):ℝ)+(N:ℝ)/(Real.log N)^3 ≤ (N:ℝ) ∧
    d*q ≤ N ∧ (N:ℝ) ≤ ((d*q:ℕ):ℝ)*(Real.log N)^3 ∧ q < d.minFac ∧ (d*q).minFac = q ∧
    Squarefree (d*q) ∧ (d*q).primeFactorsList.length = k+1 := by
  have ne : (qs k a N d).Nonempty := by
    obtain ⟨n,hn,he⟩ := mem_image.mp hd
    exact ⟨n.minFac,mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,he⟩,rfl⟩⟩
  have hlow : lo k a N d ∈ qs k a N d := by
    rw [lo, dite_eq_left ne]
    exact min'_mem _ _
  have hhi : hi k a N d ∈ qs k a N d := by
    rw [hi, dite_eq_left ne]
    exact max'_mem _ _
  have hle : lo k a N d ≤ hi k a N d := by
    rw [lo, dite_eq_left ne]
    exact min'_le _ _ hhi
  obtain ⟨pl,hd2,hrank,hs,hf,hl,hub,_,hb⟩ := boxCore hk hlow
  obtain ⟨_,_,_,_,hf',_,hub',hw,_⟩ := boxCore hk hhi
  have dmin : (N:ℝ)^a ≤ (d.minFac:ℝ) := hl.trans (by exact_mod_cast hf.le)
  have dl : (N:ℝ)^a ≤ (d:ℝ) := dmin.trans (by
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < d) (Nat.minFac_dvd d))
  refine ⟨⟨⟨dl,boxUpper hN hl hub⟩,dmin⟩,hd2,hrank,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hle⟩,pl⟩,?_⟩
  intro q hq
  obtain ⟨hiqp,pq⟩ := mem_filter.mp hq
  obtain ⟨hql,hqu⟩ := mem_Icc.mp hiqp
  have hqu' := Nat.mul_le_mul_left d hqu
  have qN := hqu'.trans hub'
  have ql := hl.trans (show (lo k a N d:ℝ) ≤ q by exact_mod_cast hql)
  have qf := hqu.trans_lt hf'
  have cp := pq.coprime_iff_not_dvd.mpr
    (fun dv ↦ (not_le_of_gt qf) (Nat.minFac_le_of_dvd pq.two_le dv))
  refine ⟨⟨ql,boxUpper hN dl (by rwa [Nat.mul_comm])⟩,?_,qN,?_,qf,boxMin hd2 pq qf,
    Nat.squarefree_mul_iff.mpr ⟨cp.symm,hs,pq.prime.squarefree⟩,?_⟩
  · exact le_trans (add_le_add_left (by exact_mod_cast hqu') _) hw
  · exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left d hql)
      (pow_nonneg (Real.log_natCast_nonneg _) _))
  · rw [(Nat.perm_primeFactorsList_mul (by omega : d ≠ 0) pq.ne_zero).length_eq,
      List.length_append, hrank,Nat.primeFactorsList_prime pq,List.length_singleton]


private lemma headPrimeList {d q : ℕ} (hd : 2 ≤ d) (hq : q.Prime) (hle : q ≤ d.minFac) :
    (d*q).primeFactorsList = q :: d.primeFactorsList := by
  have hp : List.Perm (d*q).primeFactorsList (q :: d.primeFactorsList) := by
    rw [mul_comm]
    simpa [Nat.primeFactorsList_prime hq] using
      (Nat.perm_primeFactorsList_mul hq.ne_zero (show d ≠ 0 by omega))
  apply hp.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise
  rw [List.pairwise_cons]
  exact ⟨fun p h => hle.trans (Nat.minFac_le_of_dvd
    (Nat.prime_of_mem_primeFactorsList h).two_le (Nat.dvd_of_mem_primeFactorsList h)),
    (Nat.primeFactorsList_sorted _).pairwise⟩

private lemma firstRep (d q : ℕ) (hd : 2 ≤ d) (hq : q.Prime) :
    Real.log q / Real.log (d*q : ℕ) = 1 - Real.log d * (Real.log (d*q : ℕ))⁻¹ := by
  have hp : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d from hd)
  have hp' : 1 < (q:ℝ) := by exact_mod_cast hq.one_lt
  rw [Nat.cast_mul, Real.log_mul (by linarith) (by linarith)]
  have hx := add_pos (Real.log_pos hp) (Real.log_pos hp')
  field_simp
  ring

private lemma varyFirst (k d q r : ℕ) (hd : 2 ≤ d) (hq : q.Prime) (hr : r.Prime)
    (hle : q ≤ d.minFac) (hle' : r ≤ d.minFac) :
    dist (X k (d*q)) (X k (d*r)) ≤
      dist (Real.log q / Real.log (d*q : ℕ)) (Real.log r / Real.log (d*r : ℕ)) := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  unfold X
  rw [headPrimeList hd hq hle, headPrimeList hd hr hle']
  cases hi : i.val with
  | zero => simp
  | succ j =>
    simp only [List.getElem?_cons_succ, Real.dist_eq]
    let p := d.primeFactorsList[j]?.getD 1
    have hp : 1 ≤ p ∧ p ≤ d := by
      by_cases hj : j < d.primeFactorsList.length
      · unfold p
        rw [List.getElem?_eq_getElem hj]
        have hmem := List.getElem_mem hj
        exact ⟨(Nat.prime_of_mem_primeFactorsList hmem).pos, Nat.le_of_mem_primeFactorsList hmem⟩
      · simp [p, List.getElem?_eq_none (by omega : d.primeFactorsList.length ≤ j)]
        omega
    have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.1
    have hp2 : (p:ℝ) ≤ (d:ℝ) := by exact_mod_cast hp.2
    have hp3 := Real.log_le_log (by linarith : 0 < (p:ℝ)) hp2
    rw [firstRep d q hd hq, firstRep d r hd hr]
    let A := (Real.log (d*q : ℕ))⁻¹
    let B := (Real.log (d*r : ℕ))⁻¹
    change |Real.log p / _ - Real.log p / _| ≤ |1 - Real.log d * A - (1 - Real.log d * B)|
    rw [show 1 - Real.log d * A - (1 - Real.log d * B) = -(Real.log d * (A-B)) by ring,
      abs_neg, div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, abs_mul, abs_mul,
      abs_of_nonneg (Real.log_nonneg hp1), abs_of_nonneg (Real.log_nonneg (hp1.trans hp2))]
    exact mul_le_mul_of_nonneg_right hp3 (abs_nonneg _)

private lemma vrCompact (k : ℕ) (a : ℝ) (ha : 0 < a) : IsCompact (K k a) := by
  apply (isCompact_Icc (a:=fun _ : Fin (k+1) => a) (b:=fun _ => (1:ℝ))).of_isClosed_subset
  · have h1 : IsClosed {x : Fin (k+1) → ℝ | ∀ i, a ≤ x i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : Fin (k+1) → ℝ | (∑ i, x i) = 1} :=
      isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
    exact h1.inter h2
  · rintro x ⟨hx,hx'⟩
    refine ⟨hx,fun i => ?_⟩
    exact (single_le_sum (f:=x) (fun j _ => ha.le.trans (hx j)) (mem_univ i)).trans_eq hx'


private lemma vrWindow (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ d q : ℕ, 2 ≤ d → q.Prime → d*q ≤ N →
      (N:ℝ) ≤ ((d*q:ℕ):ℝ)*(Real.log N)^3 →
      let z := Real.log d / Real.log (d*q:ℕ) - Real.log d / Real.log N
      0 ≤ z ∧ z ≤ δ := by
  have hh := (isLittleO_log_rpow_rpow_atTop 3 hδ).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh, eventually_ge_atTop 2] with N hn hn'
  intro d q hd hq hu hl
  have hp : 1 < (N:ℝ) := by exact_mod_cast hn'
  have dp : 1 < (d:ℝ) := by exact_mod_cast hd
  have np : 0 < (N:ℝ) := zero_lt_one.trans hp
  have ld : (d:ℝ) ≤ ((d*q : ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right d hq.pos
  have mp : 0 < ((d*q : ℕ):ℝ) := zero_lt_one.trans (dp.trans_le ld)
  have low : (Real.log N)^3 ≤ (N:ℝ)^δ := by
    have eq : (Real.log N)^(3:ℝ) = (Real.log N)^3 := by norm_cast
    rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_pos (Real.rpow_pos_of_pos np _),eq] at hn
    exact (le_abs_self _).trans hn
  have z := hl.trans (mul_le_mul_of_nonneg_left low mp.le)
  have hz : (N:ℝ)^(1-δ) ≤ ((d*q:ℕ):ℝ) := by
    rw [Real.rpow_sub np, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos np δ)]
    exact z
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos np _) hz
  rw [Real.log_rpow np] at hlog
  have hm := Real.log_pos (dp.trans_le ld)
  have hnlog := Real.log_pos hp
  have ml := Real.log_le_log mp (show ((d*q:ℕ):ℝ) ≤ N by exact_mod_cast hu)
  have dl := Real.log_le_log (zero_lt_one.trans dp) ld
  have dl0 := Real.log_pos dp
  constructor
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_left dl0.le hm ml)
  · calc
      _ = Real.log d / Real.log (d*q : ℕ) * (1 - Real.log (d*q : ℕ) / Real.log N) := by
        field_simp
      _ ≤ 1 * δ := by
        apply mul_le_mul ((div_le_one hm).mpr dl) _ (sub_nonneg.mpr ((div_le_one hnlog).mpr ml)) zero_le_one
        exact sub_le_comm.mp ((le_div_iff₀ hnlog).mpr hlog)
      _ = _ := one_mul _

lemma variation (k : ℕ) (a : ℝ) (ha : 0 < a)
    (f : (Fin (k+1) → ℝ) → ℝ) (hf : ContinuousOn f (U k)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d q r : ℕ, q.Prime → r.Prime →
      q < d.minFac → r < d.minFac → 2 ≤ d → d*q ≤ N → d*r ≤ N →
      (N:ℝ) ≤ ((d*q:ℕ):ℝ)*(Real.log N)^3 → (N:ℝ) ≤ ((d*r:ℕ):ℝ)*(Real.log N)^3 →
      X k (d*q) ∈ K k a → X k (d*r) ∈ K k a → |f (X k (d*q))-f (X k (d*r))| ≤ ε := by
  have hc := vrCompact k a ha
  have hsub : K k a ⊆ U k := by
    rintro x ⟨hx,hs⟩
    exact ⟨fun i => ha.trans_le (hx i),hs⟩
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous (hf.mono hsub)) ε he
  filter_upwards [vrWindow (δ/2) (by positivity)] with N hn
  intro d q r hq hr hql hrl hd hqu hru hqn hrn hqk hrk
  rw [← Real.dist_eq]
  apply (hmod _ hqk _ hrk _).le
  apply lt_of_le_of_lt (varyFirst k d q r hd hq hr hql.le hrl.le)
  rw [Real.dist_eq, firstRep d q hd hq, firstRep d r hd hr, ← div_eq_mul_inv, ← div_eq_mul_inv]
  obtain ⟨hq₁,hq₂⟩ := hn d q hd hq hqu hqn
  obtain ⟨hr₁,hr₂⟩ := hn d r hd hr hru hrn
  rw [abs_lt]
  constructor <;> linarith


private lemma coRowMem {k N n : ℕ} {a : ℝ} (hn : n ∈ B k a N) :
    dOf n ∈ ds k a N ∧ n.minFac ∈ Q k a N (dOf n) := by
  have hq : n.minFac ∈ qs k a N (dOf n) :=
    mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,rfl⟩,rfl⟩
  have hne : (qs k a N (dOf n)).Nonempty := ⟨_,hq⟩
  have hlow := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
  refine ⟨mem_image_of_mem dOf hn, mem_filter.mpr ⟨?_,Nat.minFac_prime (by omega)⟩⟩
  rw [lo, hi, dite_eq_left hne, dite_eq_left hne]
  exact mem_Icc.mpr ⟨Finset.min'_le _ _ hq, Finset.le_max' _ _ hq⟩

lemma groupUp (k : ℕ) (a : ℝ) (N : ℕ) (w : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
    (nn : ∀ d ∈ ds k a N, ∀ q ∈ Q k a N d, 0 ≤ u d q)
    (hb : ∀ d ∈ ds k a N, ∀ q ∈ Q k a N d, w (d*q) ≤ u d q) :
    (∑ n ∈ B k a N, w n) ≤ ∑ d ∈ ds k a N, ∑ q ∈ Q k a N d, u d q := by
  have hmul (n : ℕ) : dOf n * n.minFac = n := Nat.div_mul_cancel (Nat.minFac_dvd _)
  rw [Finset.sum_sigma' (σ := fun _ : ℕ => ℕ) _ _ u]
  apply Finset.sum_le_sum_of_injOn
    (fun n : ℕ => (⟨dOf n,n.minFac⟩ : Σ _d : ℕ, ℕ))
  · intro n _ m _ h
    have he := congrArg (fun p : Σ _d : ℕ, ℕ => p.1 * p.2) h
    change dOf n * n.minFac = dOf m * m.minFac at he
    rwa [hmul,hmul] at he
  · intro p hp
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr (coRowMem hn)
  · intro n hn
    obtain ⟨hd,hq⟩ := coRowMem hn
    exact (congrArg w (hmul n).symm).trans_le (hb _ hd _ hq)
  · intro p hp _
    obtain ⟨hd,hq⟩ := mem_sigma.mp hp
    exact nn _ hd _ hq

lemma groupDown (k : ℕ) (a : ℝ) (N : ℕ) (w : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
    (nn : ∀ n ∈ Icc 2 N, 0 ≤ w n)
    (hb : ∀ d ∈ ds k a N, ∀ q ∈ Q k a N d,
      d*q ∈ Icc 2 N ∧ (d*q).minFac = q ∧ u d q ≤ w (d*q)) :
    (∑ d ∈ ds k a N, ∑ q ∈ Q k a N d, u d q) ≤ ∑ n ∈ Icc 2 N, w n := by
  rw [Finset.sum_sigma' (σ := fun _ : ℕ => ℕ) _ _ u]
  apply Finset.sum_le_sum_of_injOn (fun p : Σ _d : ℕ, ℕ => p.1 * p.2)
  · rintro ⟨d,q⟩ h ⟨e,r⟩ h' he
    change d*q = e*r at he
    obtain ⟨hd,hq⟩ := mem_sigma.mp h
    obtain ⟨he',hr⟩ := mem_sigma.mp h'
    have hqr : q = r := (hb d hd q hq).2.1.symm.trans
      ((congrArg Nat.minFac he).trans (hb e he' r hr).2.1)
    subst r
    have hp : q.Prime := (mem_filter.mp hq).2
    have hde := Nat.eq_of_mul_eq_mul_right hp.pos he
    subst e
    rfl
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hd,hq⟩ := mem_sigma.mp hp
    exact (hb _ hd _ hq).1
  · intro p hp
    obtain ⟨hd,hq⟩ := mem_sigma.mp hp
    exact (hb _ hd _ hq).2.2
  · exact fun n hn _ => nn n hn


lemma balance (g ε v u M : ℝ) (hg : 0 < g) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (1/g+t)*(v+2*t*u+t)+M*t ≤ v/g+ε := by
  let p (t : ℝ) := (1/g+t)*(v+2*t*u+t)+M*t
  have hp : Continuous p := by unfold p; fun_prop
  have hzero : p 0 < v/g + ε := by
    have hz : p 0 = v/g := by unfold p; ring
    rw [hz]
    exact lt_add_of_pos_right _ he
  have hlim : Tendsto p (𝓝[>] (0:ℝ)) (𝓝 (p 0)) :=
    hp.continuousWithinAt
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,htm,htp⟩ := (hpos.and ((hid.eventually_le_const (lt_min zero_lt_one hg)).and
    (hlim.eventually_le_const hzero))).exists
  exact ⟨t,ht,htm.trans (min_le_left _ _),htp⟩

lemma scale (N : ℕ) (s g t M F A W v u ε : ℝ)
    (hn : 0 < (N:ℝ)) (hl : 0 < Real.log N) (hs : 0 < s)
    (hg : 0 < g) (ht : 0 < t) (hm : 0 < M)
    (hv : (1/g+t)*(v+2*t*u+t)+M*t ≤ v/g+ε)
    (hr : Real.log N/s * A ≤ (1/g+t)*W + t*N/Real.log N)
    (hw : Real.log N/N * (M*W) ≤ v+2*t*u+t)
    (hf : F ≤ M*A) : F ≤ (v/g+ε)*(s*N/(Real.log N)^2) := by
  calc
    F ≤ M*A := hf
    _ = M * (s/Real.log N) * (Real.log N/s * A) := by field_simp
    _ ≤ M * (s/Real.log N) * ((1/g+t)*W + t*N/Real.log N) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = ((1/g+t)*(Real.log N/N * (M*W))+M*t)*(s*N/(Real.log N)^2) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((add_le_add (mul_le_mul_of_nonneg_left hw (by positivity)) le_rfl).trans hv)
      (by positivity)


set_option maxHeartbeats 1800000 in
private lemma sieveBound (rows : Rows) (h : Prefix) (k : ℕ) (hk : 1 ≤ k)
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 0.01)
    (f : (Fin (k+1) → ℝ) → ℝ) (hf : ContinuousOn f (U k))
    (fnn : ∀ x ∈ U k, 0 ≤ f x)
    (fsym : ∀ x ∈ U k, ∀ σ : Equiv.Perm (Fin (k+1)), f (x ∘ σ) = f x)
    (g : ℝ) (hg : 0 < g) (hg' : g < 1/4) (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      (∑ n ∈ B k a N, f (X k n) * H g N (N-n)) ≤ (V k a f/g+ε)*Y N := by
  obtain ⟨C₀,hc,hbound⟩ := weightBound k a ha f hf
  let M := C₀+1
  have mp : 0 < M := by unfold M; linarith
  let u := V k a (fun _ => 1)
  let v := V k a f
  obtain ⟨t,ht,ht1,heps⟩ := balance g ε v u M hg he
  let F := fun x => f x + 2*t
  have fh : ContinuousOn F (U k) := hf.add continuousOn_const
  have fp (x) (hx : x ∈ U k) : 0 ≤ F x := add_nonneg (fnn x hx) (by positivity)
  have fs (x) (hx : x ∈ U k) (σ : Equiv.Perm (Fin (k+1))) : F (x ∘ σ) = F x := by
    simp only [F,fsym x hx σ]
  have fit := fullShape h k hk a ha f hf
  have const := fullShape h k hk a ha (fun _ => 1) continuousOn_const
  have vl : V k a F = v+2*t*u := vadd k a f t fit.1 const.1
  have hw := (fullShape h k hk a ha F fh).2
  have hw' : ∀ᶠ N : ℕ in atTop, W k a N F ≤ v+2*t*u+t :=
    hw.eventually (ge_mem_nhds (by rw [vl]; linarith))
  obtain ⟨m,hm⟩ := rows a g ha (by linarith) hg hg' t ht
  obtain ⟨m',hm'⟩ := eventually_atTop.mp (hw'.and (variation k a ha f hf t ht))
  refine ⟨max 2 (max m m'),?_⟩
  intro N hn hEven
  have hN : 2 ≤ N := by omega
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have lp := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : 1 < (N:ℝ))
  obtain ⟨hwN,hvar⟩ := hm' N (by omega)
  have bx := fun d hd => boxes k hk a ha N hN d hd
  have inK (d : ℕ) (hd : d ∈ ds k a N) (q : ℕ) (hq : q ∈ Q k a N d) :
      2 ≤ d*q ∧ X k (d*q) ∈ K k a ∧ X k (d*q) ∈ U k ∧
      contrib k a N (d*q) F = F (X k (d*q)) := by
    obtain ⟨_,hd2,_,_,hqs⟩ := bx d hd
    obtain ⟨hbox,_,hle,_,_,hmin,hsq,hr⟩ := hqs q hq
    have hq1 := (mem_filter.mp hq).2.pos
    have hdq : 2 ≤ d*q := hd2.trans (Nat.le_mul_of_pos_right _ hq1)
    have hp : (N:ℝ)^a ≤ ((d*q).minFac:ℝ) := by rw [hmin]; exact hbox.1
    obtain ⟨hK,hU⟩ := xm k N (d*q) a ha hr hdq hle hp
    have hne : (fiber k a N (d*q)).Nonempty := (support k N (d*q) a ha).mpr
      ⟨hdq,hle,hr,(Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) ha.le).trans hp⟩
    exact ⟨hdq,hK,hU,exactSum shapeMem k N (d*q) a F fs hsq hne⟩
  let c (d : ℕ) := (f (X k (d * lo k a N d)) + t)/M
  have cB (d : ℕ) (hd : d ∈ ds k a N) : 0 ≤ c d ∧ c d ≤ 1 := by
    obtain ⟨_,hK,hU,_⟩ := inK d hd _ (bx d hd).2.2.2.1
    exact ⟨div_nonneg (add_nonneg (fnn _ hU) ht.le) mp.le,
      (div_le_one mp).mpr (add_le_add (hbound _ hK) ht1)⟩
  have cv (d : ℕ) (hd : d ∈ ds k a N) (q : ℕ) (hq : q ∈ Q k a N d) :
      f (X k (d*q)) ≤ M*c d ∧ M*c d ≤ F (X k (d*q)) := by
    obtain ⟨_,hd2,_,hl,hqs⟩ := bx d hd
    obtain ⟨_,_,hle,hw,hdq,_⟩ := hqs q hq
    obtain ⟨_,_,hle',hw',hdl,_⟩ := hqs _ hl
    have hh := hvar d q _ (mem_filter.mp hq).2 (mem_filter.mp hl).2 hdq hdl hd2
      hle hle' hw hw' (inK d hd q hq).2.1 (inK d hd _ hl).2.1
    obtain ⟨hh1,hh2⟩ := abs_le.mp hh
    unfold c F
    rw [mul_div_cancel₀ _ mp.ne']
    constructor <;> linarith
  have upper := hm N (by omega) hEven (ds k a N) (lo k a N) (hi k a N) c (by
    intro d hd
    obtain ⟨hr,_,_,_,hqs⟩ := bx d hd
    refine ⟨hr,(cB d hd).1,(cB d hd).2,?_⟩
    intro q hq
    exact ⟨(hqs q hq).1,(hqs q hq).2.1⟩)
  apply scale N (S N) g t M _ _ _ v u ε np lp (sPos N) hg ht mp heps upper
  · apply le_trans _ hwN
    rw [coRG k N a ha F]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg lp.le np.le)
    have hh := groupDown k a N (fun n => contrib k a N n F) (fun d _ => M*c d)
      (fun n _ => coNN k N n a F fp) (by
        intro d hd q hq
        obtain ⟨_,_,hle,_,_,hmin,_⟩ := (bx d hd).2.2.2.2 q hq
        obtain ⟨h2,_,_,hco⟩ := inK d hd q hq
        exact ⟨mem_Icc.mpr ⟨h2,hle⟩,hmin,hco.symm ▸ (cv d hd q hq).2⟩)
    apply le_trans _ hh
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [sum_const, nsmul_eq_mul]
    change M*(c d * ((Q k a N d).card:ℝ)) ≤ _
    exact le_of_eq (by ring)
  · have nn (d : ℕ) (hd : d ∈ ds k a N) (q : ℕ) (_ : q ∈ Q k a N d) :
        0 ≤ M*c d*H g N (N-d*q) :=
      mul_nonneg (mul_nonneg mp.le (cB d hd).1) (sq_nonneg _)
    apply le_trans (groupUp k a N (fun n => f (X k n)*H g N (N-n))
      (fun d q => M*c d*H g N (N-d*q)) nn
      (fun d hd q hq => mul_le_mul_of_nonneg_right (cv d hd q hq).1 (sq_nonneg _)))
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [← mul_sum, mul_assoc]
    exact le_rfl
end PrimeShape
end
open PrimeShape

theorem Conjectures.Goldbach.RoughContinuousSimplexSieve : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    let Y := fun N : ℕ => S N*N/(Real.log (N:ℝ))^2
    let A := fun (η : ℝ) (N : ℕ) => (Finset.Ico (2:ℕ) N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ))
    let D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
    let Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
    let H := fun (g : ℝ) (N m : ℕ) =>
      let R := ⌊(N:ℝ)^g⌋₊
      let c := fun d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
        ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
      (∑ d ∈ (D N R).filter (fun d => d ∣ m), c d)^2
    let box := fun (a : ℝ) (N d : ℕ) => (N:ℝ)^a ≤ d ∧ (d:ℝ) ≤ (N:ℝ)^(1-a)
    let row := fun (a : ℝ) (N d : ℕ) => box a N d ∧ (N:ℝ)^a ≤ (d.minFac:ℝ)
    let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
    let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
    let Rows : Prop :=
      ∀ a g : ℝ, 0 < a → a < 1/4 → 0 < g → g < 1/4 →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      ∀ (F : Finset ℕ) (l h : ℕ → ℕ) (c : ℕ → ℝ),
        let Q := fun d => (Finset.Icc (l d) (h d)).filter Nat.Prime
        (∀ d ∈ F, row a N d ∧ 0 ≤ c d ∧ c d ≤ 1 ∧
          ∀ q ∈ Q d, box a N q ∧ ((d*q:ℕ):ℝ)+(N:ℝ)/(Real.log N)^3 ≤ (N:ℝ)) →
        Real.log N / S N * (∑ d ∈ F, c d * ∑ q ∈ Q d, H g N (N-d*q)) ≤
          (1/g+ε)*(∑ d ∈ F, c d * ((Q d).card:ℝ)) + ε * N / Real.log N
    let Prefix : Prop :=
      ∀ k : ℕ, 1 ≤ k → ∀ a : ℝ, 0 < a →
      ∀ (s : ℕ) (B : Fin s → Fin (k+1) → ℝ) (c : Fin s → ℝ),
        let P := fun x : Fin (k+1) → ℝ => (∀ i, a ≤ x i) ∧ ∀ j, (∑ i, B j i * x i) ≤ c j
        let I := mass k 1 (fun x => if P x then 1 else 0)
        let T := fun N : ℕ =>
          (Fintype.piFinset (fun _ : Fin (k+1) => Finset.Icc 1 N)).filter (fun q =>
            let n := ∏ i, q i
            (∀ i, (q i).Prime) ∧ n ≤ N ∧ P (fun i => Real.log (q i) / Real.log n))
        MeasureTheory.Integrable I ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
          |Real.log N / N * ((T N).card:ℝ) / (k+1).factorial - (∫ y, I y)| ≤ ε
    Rows → Prefix →
    ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ f : (Fin (k+1) → ℝ) → ℝ,
      let U := {x : Fin (k+1) → ℝ | (∀ i, 0 < x i) ∧ (∑ i, x i) = 1}
      ContinuousOn f U → (∀ x ∈ U, 0 ≤ f x) →
      (∀ x ∈ U, ∀ σ : Equiv.Perm (Fin (k+1)), f (x ∘ σ) = f x) →
      let B := fun N => (A η N).filter (fun n => n.primeFactorsList.length = k+1)
      let X := fun (n : ℕ) (i : Fin (k+1)) => Real.log (n.primeFactorsList[i.val]?.getD 1) / Real.log n
      let I := mass k 1 (fun x => if ∀ i, η ≤ x i then f x else 0)
      MeasureTheory.Integrable I ∧
      ∀ g : ℝ, 0 < g → g < 1/4 →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
       (∑ n ∈ B N, f (X n) * H g N (N-n)) ≤ ((∫ y, I y)/g+ε)*Y N) := by
  classical
  intro C' S' Y' A' D' ψ' Z' H' box' row' lift' mass' rs pr hr h k hk a ha ha' f U' hf hn hs B' X' I'
  exact ⟨(fullShape h k hk a ha f hf).1, sieveBound hr h k hk a ha ha' f hf hn hs⟩
