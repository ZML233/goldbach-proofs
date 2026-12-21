import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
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


private lemma bdLift (k : ℕ) (hk : 1 ≤ k) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ y : Fin k → ℝ, ∀ i, lift k 1 y i ≠ a := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  simp only [not_not]
  let s : AffineSubspace ℝ (Fin k → ℝ) :=
    { carrier := {y | lift k 1 y i = a}
      smul_vsub_vadd_mem' := by
        intro c p q r hp hq hr
        change lift k 1 p i = a at hp
        change lift k 1 q i = a at hq
        change lift k 1 r i = a at hr
        change lift k 1 (c • (p - q) + r) i = a
        by_cases h : i.val < k
        · simp only [lift, dif_pos h, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            at hp hq hr ⊢
          rw [hp,hq,hr]
          ring
        · simp only [lift, dif_neg h, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hp hq hr ⊢
          rw [show (∑ i, p i) = ∑ i, q i by linarith]
          simpa using hr }
  have hn : s ≠ ⊤ := by
    intro ht
    have hy : (fun _ : Fin k => (1:ℝ)) ∈ s := by rw [ht]; trivial
    have hz : (fun _ : Fin k => (0:ℝ)) ∈ s := by rw [ht]; trivial
    change lift k 1 (fun _ => 1) i = a at hy
    change lift k 1 (fun _ => 0) i = a at hz
    by_cases h : i.val < k
    · simp [lift,h] at hz
      linarith
    · simp [lift,h] at hz hy
      have hkp : (0:ℝ) < k := by exact_mod_cast hk
      linarith
  exact Measure.addHaar_affineSubspace volume s hn

lemma rightLimit (k : ℕ) (hk : 1 ≤ k) (a : ℝ) (ha : 0 < a)
    (f : (Fin (k+1) → ℝ) → ℝ) (hf : ContinuousOn f (U k))
    (hi : ∀ b : ℝ, 0 < b → Integrable (L k b f)) :
    Tendsto (fun b : ℝ => V k b f) (nhdsWithin a (Set.Ioi a)) (𝓝 (V k a f)) := by
  have hba : ∀ᶠ b : ℝ in 𝓝[>] a, a < b := self_mem_nhdsWithin
  unfold V
  apply tendsto_integral_filter_of_dominated_convergence (F := fun b : ℝ => L k b f)
    (fun y => ‖L k a f y‖) _ _ (hi a ha).norm
  · filter_upwards [bdLift k hk a ha] with y hy
    apply tendsto_const_nhds.congr'
    by_cases h : ∀ i, a ≤ lift k 1 y i
    · have ha' : ∀ᶠ b : ℝ in 𝓝[>] a, ∀ i, b ≤ lift k 1 y i := by
        rw [eventually_all]
        intro i
        exact (eventually_lt_nhds ((h i).lt_of_ne (hy i).symm)).filter_mono
          nhdsWithin_le_nhds |>.mono (fun _ hlt => hlt.le)
      filter_upwards [ha'] with b hb
      simp [L,mass,h,hb]
    · filter_upwards [hba] with b hb
      have h' : ¬∀ i, b ≤ lift k 1 y i := fun hn => h fun i => hb.le.trans (hn i)
      simp [L,mass,h,h']
  · filter_upwards [hba] with b hb using (hi b (ha.trans hb)).aestronglyMeasurable
  · filter_upwards [hba] with b hb
    apply Filter.Eventually.of_forall
    intro y
    by_cases h : ∀ i, b ≤ lift k 1 y i
    · have h' : ∀ i, a ≤ lift k 1 y i := fun i => hb.le.trans (h i)
      simp [L,mass,h,h']
    · have hz : L k b f y = 0 := by simp [L,mass,h]
      rw [hz,norm_zero]
      exact norm_nonneg _


lemma squeezeShape (k : ℕ) (a : ℝ) (ha : 0 < a)
    (f : (Fin (k+1) → ℝ) → ℝ)
    (wh : ∀ b : ℝ, 0 < b → Tendsto (fun N => W k b N f) atTop (𝓝 (V k b f)))
    (vh : Tendsto (fun b : ℝ => V k b f) (nhdsWithin a (Set.Ioi a)) (𝓝 (V k a f)))
    (up : ∀ᶠ N in atTop, R k a N f ≤ W k a N f)
    (low : ∀ b : ℝ, a < b → ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, W k b N f ≤ R k a N f + E N) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      |R k a N f - V k a f| ≤ ε := by
  intro ε he
  have hba : ∀ᶠ b : ℝ in 𝓝[>] a, a < b := self_mem_nhdsWithin
  have near : ∀ᶠ b : ℝ in 𝓝[>] a, V k a f - ε < V k b f :=
    vh.eventually (Ioi_mem_nhds (sub_lt_self _ he))
  obtain ⟨b, hb, hnear⟩ := (hba.and near).exists
  obtain ⟨E, hE, hlow⟩ := low b hb
  have hn : Tendsto (fun N => W k b N f - E N) atTop (𝓝 (V k b f)) := by
    simpa using (wh b (ha.trans hb)).sub hE
  have hbl : ∀ᶠ N in atTop, V k a f - ε < W k b N f - E N :=
    hn.eventually (Ioi_mem_nhds hnear)
  have hau : ∀ᶠ N in atTop, W k a N f < V k a f + ε :=
    (wh a ha).eventually (Iio_mem_nhds (lt_add_of_pos_right _ he))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hbl.and (hau.and (up.and hlow)))
  refine ⟨M, ?_⟩
  intro N hN _
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hM N hN
  rw [abs_le]
  constructor <;> linarith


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


private def oeMult (N d : ℕ) := (Icc 1 (N/d)).image (fun j => d*j)
private def oeNear (N : ℕ) := range (⌊(N:ℝ) / (Real.log N)^3⌋₊ + 1)
private def oeLarge (a : ℝ) (N : ℕ) := N.primeFactors.filter (fun p : ℕ => (N:ℝ)^a ≤ (p:ℝ))
private def oeSq (a : ℝ) (N : ℕ) :=
  (Ico ⌈(N:ℝ)^a⌉₊ (N+1)).biUnion fun p => oeMult N (p*p)
private def oeBad (a : ℝ) (N : ℕ) :=
  (oeNear N ∪ (oeNear N).image (fun j => N-j)) ∪
    (oeSq a N ∪ (oeLarge a N).biUnion (oeMult N))

private lemma oeMemMult (N n d : ℕ) (hn : 0 < n) (hle : n ≤ N) (hd : d ∣ n) :
    n ∈ oeMult N d := by
  rcases hd with ⟨j,rfl⟩
  have hp := Nat.pos_of_mul_pos_left hn
  have hd := Nat.pos_of_mul_pos_right hn
  refine mem_image.mpr ⟨j, mem_Icc.mpr ⟨hp, ?_⟩, rfl⟩
  rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
  exact hle

private lemma oeMultCount (N d : ℕ) :
    ((oeMult N d).card : ℝ) ≤ (N:ℝ)/d := by
  apply le_trans _ Nat.cast_div_le
  have h : (oeMult N d).card ≤ N/d := by
    simpa only [oeMult, Nat.card_Icc, Nat.add_sub_cancel] using
      (card_image_le (s := Icc 1 (N/d)) (f := fun j => d*j))
  exact_mod_cast h

private lemma oeBiCount (s : Finset ℕ) (g : ℕ → ℕ) (N : ℕ) :
    ((s.biUnion (fun i => oeMult N (g i))).card : ℝ) ≤ ∑ i ∈ s, (N:ℝ)/(g i) := by
  calc
    _ ≤ ((∑ i ∈ s, (oeMult N (g i)).card : ℕ) : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := s) (t := fun i => oeMult N (g i)))
    _ ≤ _ := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun i _ => oeMultCount N _

private lemma oeSqCount (a : ℝ) (N : ℕ) (hn : 0 < N) :
    ((oeSq a N).card : ℝ) ≤ 2*N/(N:ℝ)^a := by
  let d := ⌈(N:ℝ)^a⌉₊
  have hx : 0 < (N:ℝ)^a := by positivity
  have hd : (N:ℝ)^a ≤ (d:ℝ) := Nat.le_ceil _
  by_cases h : d ≤ N+1
  · let F := fun j : ℕ => 2*(N:ℝ)/j
    calc
      _ ≤ ∑ p ∈ Ico d (N+1), (N:ℝ)/((p*p:ℕ):ℝ) :=
        oeBiCount _ (fun p => p*p) N
      _ ≤ ∑ p ∈ Ico d (N+1), (F p - F (p+1)) := by
        apply sum_le_sum
        intro p hp
        have hp' : 0 < (p:ℝ) := lt_of_lt_of_le (hx.trans_le hd)
          (by exact_mod_cast (mem_Ico.mp hp).1)
        have hp1 : 1 ≤ (p:ℝ) := by
          have : 0 < p := by exact_mod_cast hp'
          exact_mod_cast (show 1 ≤ p from this)
        unfold F
        push_cast
        field_simp
        nlinarith
      _ = F d - F (N+1) := by
        rw [sum_Ico_eq_sub _ h, sum_range_sub' F, sum_range_sub' F]
        ring
      _ ≤ F d := sub_le_self _ (by unfold F; positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hx hd
  · have he : Ico d (N+1) = ∅ := Ico_eq_empty_of_le (by omega)
    change (((Ico d (N+1)).biUnion (fun p => oeMult N (p*p))).card : ℝ) ≤ _
    rw [he, biUnion_empty, card_empty, Nat.cast_zero]
    positivity

private lemma oeLargeCount (a : ℝ) (ha : 0 < a) (N : ℕ) (hn : 2 ≤ N) :
    (((oeLarge a N).biUnion (oeMult N)).card : ℝ) ≤ (1/a) * ((N:ℝ)/(N:ℝ)^a) := by
  let P := oeLarge a N
  have hN : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from hn)
  have hpow : (N:ℝ)^(a * P.card) ≤ (N:ℝ)^(1:ℝ) := by
    rw [Real.rpow_one, Real.rpow_mul_natCast (by positivity), ← Finset.prod_const]
    calc
      _ ≤ ∏ p ∈ P, (p:ℝ) := prod_le_prod₀ (fun _ _ => by positivity)
        (fun p hp => (mem_filter.mp hp).2)
      _ ≤ N := by
        rw [← Nat.cast_prod]
        have hs : P ⊆ N.primeFactors := filter_subset _ _
        have hd : (∏ p ∈ P, p) ∣ N := (prod_dvd_prod_of_subset _ _ _ hs).trans
          (Nat.prod_primeFactors_dvd N)
        exact_mod_cast Nat.le_of_dvd (by omega : 0 < N) hd
  have hc : (P.card : ℝ) ≤ 1/a := by
    rw [le_div_iff₀ ha, mul_comm]
    exact (Real.rpow_le_rpow_left_iff hN).mp hpow
  calc
    _ ≤ ∑ p ∈ P, (N:ℝ)/p := oeBiCount P id N
    _ ≤ ∑ _p ∈ P, (N:ℝ)/(N:ℝ)^a := sum_le_sum fun p hp =>
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mem_filter.mp hp).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

private lemma oeBadBound (a : ℝ) (ha : 0 < a) (N : ℕ) (hn : 2 ≤ N) :
    Real.log N / N * ((oeBad a N).card : ℝ) ≤
      2*((Real.log N)⁻¹)^2 + 2*(Real.log N/N) + (2+1/a)*(Real.log N/(N:ℝ)^a) := by
  have hN : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from hn)
  have hl : 0 < Real.log N := Real.log_pos hN
  have hp : 0 < (N:ℝ) := by linarith
  have hx : 0 < (N:ℝ)^a := by positivity
  have hnear : ((oeNear N).card : ℝ) ≤ (N:ℝ)/(Real.log N)^3 + 1 := by
    rw [oeNear, card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have hct : (oeBad a N).card ≤
      ((oeNear N).card + (oeNear N).card) +
      ((oeSq a N).card + ((oeLarge a N).biUnion (oeMult N)).card) :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) (card_union_le _ _))
  calc
    _ ≤ Real.log N / N * (((N:ℝ)/(Real.log N)^3 + 1 + ((N:ℝ)/(Real.log N)^3 + 1)) +
        (2*N/(N:ℝ)^a + 1/a*((N:ℝ)/(N:ℝ)^a))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hi := Nat.cast_le (α := ℝ) |>.mpr hct
      push_cast at hi
      exact hi.trans (add_le_add (add_le_add hnear hnear)
        (add_le_add (oeSqCount a N (by omega)) (oeLargeCount a ha N hn)))
    _ = _ := by field_simp; ring

private lemma oeGood (a : ℝ) (N : ℕ) (hN : 2 ≤ N) (n : ℕ) (hn : n ∈ Icc 2 N)
    (h : n ∉ oeBad a N) : n < N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log N)^3 ∧
    (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log N)^3 ∧
    ((N:ℝ)^a ≤ (n.minFac:ℝ) → Squarefree n ∧ n.Coprime N) := by
  obtain ⟨hn,hle⟩ := mem_Icc.mp hn
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N from hN))
  have hn1 : n ∉ oeNear N := fun hh => h (mem_union_left _ (mem_union_left _ hh))
  have hn2 : N-n ∉ oeNear N := fun hh => h (mem_union_left _
    (mem_union_right _ (mem_image.mpr ⟨N-n,hh, Nat.sub_sub_self hle⟩)))
  have hd (x : ℕ) (hx : x ∉ oeNear N) : (N:ℝ) ≤ (x:ℝ)*(Real.log N)^3 := by
    by_contra! he
    apply hx
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor (le_of_lt ((lt_div_iff₀ (by positivity)).mpr he))))
  refine ⟨?_, hd _ hn1, hd _ hn2, ?_⟩
  · by_contra! hle'
    apply hn2
    rw [Nat.sub_eq_zero_of_le hle']
    exact mem_range.mpr (Nat.succ_pos _)
  intro hmin
  have hp (p : ℕ) (hpp : p.Prime) (hd : p ∣ n) : (N:ℝ)^a ≤ (p:ℝ) :=
    hmin.trans (by exact_mod_cast Nat.minFac_le_of_dvd hpp.two_le hd)
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hpp hdv
    have hpp' : p.Prime := hpp
    have hdv' : p ∣ n := (dvd_mul_right p p).trans hdv
    apply h
    refine mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨p, ?_,
      oeMemMult N n (p*p) (by omega) hle hdv⟩))
    exact mem_Ico.mpr ⟨Nat.ceil_le.mpr (hp p hpp' hdv'),
      Nat.lt_succ_of_le ((Nat.le_of_dvd (by omega : 0 < n) hdv').trans hle)⟩
  · apply Nat.coprime_of_dvd
    intro p hpp hdv hdN
    apply h
    refine mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨p, ?_,
      oeMemMult N n p (by omega) hle hdv⟩))
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp,hdN,by omega⟩, hp p hpp hdv⟩

lemma badCount (a : ℝ) (ha : 0 < a) :
    ∃ bad : ℕ → Finset ℕ,
    Tendsto (fun N : ℕ => Real.log N / N * ((bad N).card : ℝ)) atTop (𝓝 0) ∧
    ∀ N : ℕ, 2 ≤ N → ∀ n ∈ Finset.Icc 2 N, n ∉ bad N →
      n < N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log N)^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log N)^3 ∧
      ((N:ℝ)^a ≤ (n.minFac:ℝ) → Squarefree n ∧ n.Coprime N) := by
  refine ⟨oeBad a, ?_, oeGood a⟩
  have hlog : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hlin : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)^a) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hb := (((hlog.pow 2).const_mul 2).add (hlin.const_mul 2)).add (hr.const_mul (2+1/a))
  norm_num only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_zero, add_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards with n
    have hnn := Real.log_natCast_nonneg n
    exact mul_nonneg (div_nonneg hnn (by positivity)) (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact oeBadBound a ha N hN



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

private lemma windowPow (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      (N:ℝ) ≤ (n:ℝ)*(Real.log N)^3 → (N:ℝ)^a ≤ (n:ℝ)^b := by
  have bp : 0 < b := ha.trans hab
  have h1 : 0 < 1-a/b := sub_pos.mpr ((div_lt_one bp).mpr hab)
  have hh := (isLittleO_log_rpow_rpow_atTop 3 h1).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh, eventually_ge_atTop 2] with N hn hn'
  intro n hnm hlow
  have np : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have mp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have low : (Real.log N)^3 ≤ (N:ℝ)^(1-a/b) := by
    have eq : (Real.log N)^(3:ℝ) = (Real.log N)^3 := by
      norm_cast
    rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_pos (Real.rpow_pos_of_pos np _),eq] at hn
    exact (le_abs_self _).trans hn
  have z := hlow.trans (mul_le_mul_of_nonneg_left low mp.le)
  rw [Real.rpow_sub np,Real.rpow_one,← mul_div_assoc,le_div_iff₀ (by positivity)] at z
  have zm : (N:ℝ)^(a/b) ≤ (n:ℝ) := by
    apply le_of_mul_le_mul_left _ np
    rwa [mul_comm (N:ℝ) (n:ℝ)]
  have h := Real.rpow_le_rpow (by positivity) zm bp.le
  rwa [← Real.rpow_mul np.le, div_mul_cancel₀ _ bp.ne'] at h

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

private lemma coBound (k N n : ℕ) (a : ℝ) (f : (Fin (k+1) → ℝ) → ℝ)
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ x ∈ K k a, f x ≤ C) : contrib k a N n f ≤ C := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < (k+1).factorial)).mpr
  calc
    _ ≤ ∑ _q ∈ fiber k a N n, C := sum_le_sum fun q hq =>
      hb _ (shapeMem k N a q (mem_filter.mp hq).1).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm C]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (fibers k N n a).1) hc

private lemma coRG (k N : ℕ) (a : ℝ) (ha : 0 < a) (f : (Fin (k+1) → ℝ) → ℝ) :
    W k a N f = Real.log N / N * ∑ n ∈ Icc 2 N, contrib k a N n f := by
  apply regroup
  intro n hn
  obtain ⟨hl,hh,_⟩ := (support k N n a ha).mp hn
  exact ⟨hl,hh⟩

private lemma coB (k N : ℕ) (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : n ∈ B k a N) :
    (fiber k a N n).Nonempty ∧ Squarefree n ∧ n ∈ Icc 2 N := by
  obtain ⟨hm,hr⟩ := mem_filter.mp hn
  obtain ⟨h,hs,_,_,_,hp⟩ := mem_filter.mp hm
  obtain ⟨hl,hh⟩ := mem_Ico.mp h
  exact ⟨(support k N n a ha).mpr ⟨hl,hh.le,hr,(Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast hh.le) ha.le).trans hp⟩,hs,mem_Icc.mpr ⟨hl,hh.le⟩⟩

private lemma coUpper (k : ℕ) (a : ℝ) (ha : 0 < a) (f : (Fin (k+1) → ℝ) → ℝ)
    (hn : ∀ x ∈ U k, 0 ≤ f x)
    (hs : ∀ x ∈ U k, ∀ σ : Equiv.Perm (Fin (k+1)), f (x ∘ σ) = f x) :
    ∀ᶠ N in atTop, R k a N f ≤ W k a N f := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [coRG k N a ha f]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Real.log_nonneg (by exact_mod_cast hN : (1:ℝ) ≤ N))
    (Nat.cast_nonneg _))
  calc
    _ = ∑ n ∈ B k a N, contrib k a N n f := by
      refine sum_congr rfl fun n h => ?_
      obtain ⟨hne,hsq,_⟩ := coB k N a ha n h
      exact (exactSum shapeMem k N n a f hs hsq hne).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun n h => (coB k N a ha n h).2.2)
      fun n _ _ => coNN k N n a f hn

set_option maxHeartbeats 800000 in
private lemma coLower (k : ℕ) (a : ℝ) (ha : 0 < a) (f : (Fin (k+1) → ℝ) → ℝ)
    (hf : ContinuousOn f (U k)) (hn : ∀ x ∈ U k, 0 ≤ f x)
    (hs : ∀ x ∈ U k, ∀ σ : Equiv.Perm (Fin (k+1)), f (x ∘ σ) = f x)
    (bad : ℕ → Finset ℕ)
    (ht : Tendsto (fun N : ℕ => Real.log N / N * ((bad N).card : ℝ)) atTop (𝓝 0))
    (hb : ∀ N : ℕ, 2 ≤ N → ∀ n ∈ Finset.Icc 2 N, n ∉ bad N → n < N ∧
      (N:ℝ) ≤ (n:ℝ)*(Real.log N)^3 ∧ (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log N)^3 ∧
      ((N:ℝ)^a ≤ (n.minFac:ℝ) → Squarefree n ∧ n.Coprime N))
    (b : ℝ) (hab : a < b) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ N in atTop, W k b N f ≤ R k a N f + E N := by
  have bp := ha.trans hab
  obtain ⟨C,hc,hC⟩ := weightBound k b bp f hf
  refine ⟨fun N => Real.log N / N * ((bad N).card : ℝ) * C,by simpa using ht.mul_const C,?_⟩
  filter_upwards [windowPow a b ha hab, eventually_ge_atTop 2] with N hw hn'
  have nn : 0 ≤ Real.log N / (N:ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (by positivity)
  let P := (Icc 2 N) \ bad N
  have ok (n : ℕ) (h : n ∈ P) (hne : (fiber k b N n).Nonempty) : n ∈ B k a N := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    obtain ⟨hl,_,hr,hmin⟩ := (support k N n b bp).mp hne
    obtain ⟨hu,lo,hi,hp⟩ := hb N hn' n h1 h2
    have hm := (hw n hl lo).trans hmin
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu⟩,(hp hm).1,(hp hm).2,lo,hi,hm⟩,hr⟩
  have base : (∑ n ∈ P, contrib k b N n f) ≤ ∑ n ∈ B k a N, f (X k n) := by
    let D := P.filter fun n => (fiber k b N n).Nonempty
    have ds : D ⊆ B k a N := fun n h => ok n (mem_filter.mp h).1 (mem_filter.mp h).2
    calc
      _ = ∑ n ∈ D, f (X k n) := by
        symm
        refine sum_subset_zero_on_sdiff (filter_subset _ _) ?_ ?_
        · intro n h
          obtain ⟨h1,h2⟩ := mem_sdiff.mp h
          have hem : fiber k b N n = ∅ := not_nonempty_iff_eq_empty.mp
            (fun hne => h2 (mem_filter.mpr ⟨h1,hne⟩))
          simp [contrib,hem]
        · intro n h
          exact (exactSum shapeMem k N n b f hs (coB k N a ha n (ds h)).2.1 (mem_filter.mp h).2).symm
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ds ?_
        intro n h _
        obtain ⟨hne,hsq,_⟩ := coB k N a ha n h
        rw [← exactSum shapeMem k N n a f hs hsq hne]
        exact coNN k N n a f hn
  have err : (∑ n ∈ Icc 2 N ∩ bad N, contrib k b N n f) ≤ (bad N).card * C := by
    calc
      _ ≤ ∑ _n ∈ Icc 2 N ∩ bad N, C := sum_le_sum fun n _ => coBound k N n b f C hc hC
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) hc
  rw [coRG k N b bp f, R, mul_assoc (Real.log N / N), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ nn
  rw [← sdiff_union_inter (Icc 2 N) (bad N), sum_union (by simp [Finset.disjoint_left]; grind : Disjoint (Icc 2 N \ bad N) (Icc 2 N ∩ bad N))]
  exact add_le_add base err

private lemma fullShape (h : Prefix) (k : ℕ) (hk : 1 ≤ k) (a : ℝ) (ha : 0 < a)
    (f : (Fin (k+1) → ℝ) → ℝ) (hf : ContinuousOn f (U k)) :
    Integrable (L k a f) ∧ Tendsto (fun N => W k a N f) atTop (𝓝 (V k a f)) := by
  apply continuousLimit h k hk a ha f hf (approx k a ha f hf) _ (fun N => shapeMem k N a)
  simpa only [ite_true] using indicator h k hk a ha (fun _ => True)
    ⟨0, fun _ _ => 0, fun _ => 0, by simp⟩

end PrimeShape
end
open PrimeShape

theorem Conjectures.Goldbach.RoughOneSidedShapeLimit : (by
  classical
  exact
    let A := fun (η : ℝ) (N : ℕ) => (Finset.Ico (2:ℕ) N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ))
    let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
    let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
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
    Prefix →
    ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ f : (Fin (k+1) → ℝ) → ℝ,
      let U := {x : Fin (k+1) → ℝ | (∀ i, 0 < x i) ∧ (∑ i, x i) = 1}
      ContinuousOn f U → (∀ x ∈ U, 0 ≤ f x) →
      (∀ x ∈ U, ∀ σ : Equiv.Perm (Fin (k+1)), f (x ∘ σ) = f x) →
      let B := fun N => (A η N).filter (fun n => n.primeFactorsList.length = k+1)
      let X := fun (n : ℕ) (i : Fin (k+1)) => Real.log (n.primeFactorsList[i.val]?.getD 1) / Real.log n
      let I := mass k 1 (fun x => if ∀ i, η ≤ x i then f x else 0)
      MeasureTheory.Integrable I ∧
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
       |Real.log N / N * (∑ n ∈ B N, f (X n)) - (∫ y, I y)| ≤ ε) := by
  classical
  intro A' lift' mass' pref h k hk a ha _ f U' hf hn hs B' X' I'
  have hw := fun b hb => fullShape h k hk b hb f hf
  obtain ⟨bad,ht,hb⟩ := badCount a ha
  exact ⟨(hw a ha).1,squeezeShape k a ha f (fun b h1 => (hw b h1).2)
    (rightLimit k hk a ha f hf (fun b h1 => (hw b h1).1))
    (coUpper k a ha f hn hs) (coLower k a ha f hf hn hs bad ht hb)⟩
