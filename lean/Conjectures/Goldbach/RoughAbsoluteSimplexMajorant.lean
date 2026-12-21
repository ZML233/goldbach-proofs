import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory
open scoped ENNReal

private def liftDef (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  if h : i.val < k then y ⟨i.val, h⟩ else u - ∑ j, y j

private def vDef (k : ℕ) (x : Fin (k + 1) → ℝ) : ℝ :=
  ∑ J ∈ (Finset.univ : Finset (Fin (k + 1))).powerset,
    (-1 : ℝ) ^ J.card * (max (1 - 2 * (∑ i ∈ J, x i)) 0) ^ 2

private def TDef (k : ℕ) (x : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
    (-1 : ℝ) ^ J.card * (max (t + (∑ i, x i) - 2 * (∑ i ∈ J, x i)) 0) ^ 2

private lemma measurable_abs_comp {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun a => |f a|) :=
  continuous_abs.measurable.comp hf

private lemma measurable_finset_prod' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a => ∏ i ∈ s, f i a) :=
  Finset.measurable_prod s hf

private lemma measurable_finset_sum' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a => ∑ i ∈ s, f i a) :=
  Finset.measurable_sum s hf

private lemma measurable_vDef (k : ℕ) : Measurable (vDef k) := by
  refine measurable_finset_sum' _ _ fun J _ => ?_
  refine measurable_const.mul ((Measurable.max ?_ measurable_const).pow_const 2)
  exact measurable_const.sub (measurable_const.mul (measurable_finset_sum' J (fun i (x : Fin (k + 1) → ℝ) => x i)
    fun i _ => measurable_pi_apply i))

private lemma measurable_TDef_comp {α : Type*} [MeasurableSpace α] (k : ℕ)
    {x : α → Fin k → ℝ} {t : α → ℝ} (hx : Measurable x) (ht : Measurable t) :
    Measurable (fun a => TDef k (x a) (t a)) := by
  refine measurable_finset_sum' _ _ fun J _ => ?_
  refine measurable_const.mul ((Measurable.max ?_ measurable_const).pow_const 2)
  refine (ht.add (measurable_finset_sum' Finset.univ (fun i a => x a i)
    fun i _ => (measurable_pi_apply i).comp hx)).sub ?_
  exact measurable_const.mul (measurable_finset_sum' J (fun i a => x a i)
    fun i _ => (measurable_pi_apply i).comp hx)

private lemma lintegral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.lintegral_add_left hf_a, ih hf_s]

-- 1. Alternating powerset sums of low-degree polynomials vanish
private lemma sum_powerset_neg_one_filter {k : ℕ} (S : Finset (Fin k)) (hS : S.card < k) :
    (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun J => S ⊆ J), (-1 : ℝ) ^ J.card) = 0 := by
  have hne : (Finset.univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := Finset.card_sdiff_of_subset (Finset.subset_univ S)
    rw [h, Finset.card_empty, Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨a, ha⟩ := hne
  have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
  let F := (Finset.univ : Finset (Fin k)).powerset.filter (fun J => S ⊆ J)
  let F0 := F.filter (fun J => a ∉ J)
  let F1 := F.filter (fun J => a ∈ J)
  have hsplit : F = F0 ∪ F1 := by
    ext J; simp [F0, F1]; tauto
  have hdisj : Disjoint F0 F1 := by
    rw [Finset.disjoint_left]
    intro J h0 h1
    exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  have hbij : (∑ J ∈ F1, (-1 : ℝ) ^ J.card) = -(∑ J ∈ F0, (-1 : ℝ) ^ J.card) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun J => J.erase a) ?_ ?_ ?_ ?_
    · intro J hJ
      have hJF : J ∈ F := (Finset.mem_filter.mp hJ).1
      have haJ : a ∈ J := (Finset.mem_filter.mp hJ).2
      have hSJ : S ⊆ J := (Finset.mem_filter.mp hJF).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩,
        Finset.notMem_erase a J⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxa => haS (hxa ▸ hx), hSJ hx⟩
    · intro J1 h1 J2 h2 heq
      dsimp only at heq
      have ha1 : a ∈ J1 := (Finset.mem_filter.mp h1).2
      have ha2 : a ∈ J2 := (Finset.mem_filter.mp h2).2
      have h1' : insert a (J1.erase a) = J1 := Finset.insert_erase ha1
      have h2' : insert a (J2.erase a) = J2 := Finset.insert_erase ha2
      rw [← h1', ← h2', heq]
    · intro K hK
      have hKF : K ∈ F := (Finset.mem_filter.mp hK).1
      have haK : a ∉ K := (Finset.mem_filter.mp hK).2
      have hSK : S ⊆ K := (Finset.mem_filter.mp hKF).2
      refine ⟨insert a K, ?_, Finset.erase_insert haK⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩,
        Finset.mem_insert_self a K⟩
      exact hSK.trans (Finset.subset_insert a K)
    · intro J hJ
      have haJ : a ∈ J := (Finset.mem_filter.mp hJ).2
      have hcard : J.card = (J.erase a).card + 1 := (Finset.card_erase_add_one haJ).symm
      rw [hcard, pow_succ]
      ring
  change (∑ J ∈ F, (-1 : ℝ) ^ J.card) = 0
  rw [hsplit, Finset.sum_union hdisj, hbij]
  ring

private lemma sum_powerset_quad_eq_zero {k : ℕ} (hk : 3 ≤ k) (c : ℝ) (x : Fin k → ℝ) :
    (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℝ) ^ J.card * (c - 2 * (∑ i ∈ J, x i)) ^ 2) = 0 := by
  have hexp : ∀ J : Finset (Fin k),
      (-1 : ℝ) ^ J.card * (c - 2 * (∑ i ∈ J, x i)) ^ 2 =
      c ^ 2 * (-1 : ℝ) ^ J.card -
      4 * c * (∑ i ∈ J, (-1 : ℝ) ^ J.card * x i) +
      4 * (∑ i ∈ J, ∑ j ∈ J, (-1 : ℝ) ^ J.card * (x i * x j)) := by
    intro J
    have hsq : (∑ i ∈ J, x i) ^ 2 = ∑ i ∈ J, ∑ j ∈ J, x i * x j := by
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    have hlin : (∑ i ∈ J, (-1 : ℝ) ^ J.card * x i) = (-1 : ℝ) ^ J.card * (∑ i ∈ J, x i) := by
      rw [← Finset.mul_sum]
    have hbil : (∑ i ∈ J, ∑ j ∈ J, (-1 : ℝ) ^ J.card * (x i * x j)) =
        (-1 : ℝ) ^ J.card * (∑ i ∈ J, ∑ j ∈ J, x i * x j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum]
    rw [hlin, hbil, ← hsq]
    ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h0 : (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card) = 0 := by
    have := sum_powerset_neg_one_filter (k := k) ∅ (by simp; omega)
    simpa using this
  have h1 : (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, ∑ i ∈ J, (-1 : ℝ) ^ J.card * x i) = 0 := by
    have hswap : (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, ∑ i ∈ J, (-1 : ℝ) ^ J.card * x i) =
        ∑ i : Fin k, x i * (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun J => ({i} : Finset (Fin k)) ⊆ J),
          (-1 : ℝ) ^ J.card) := by
      have hlhs : (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, ∑ i ∈ J, (-1 : ℝ) ^ J.card * x i) =
          ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset, ∑ i : Fin k, if i ∈ J then (-1 : ℝ) ^ J.card * x i else 0 := by
        apply Finset.sum_congr rfl; intro J _
        rw [← Finset.sum_filter]
        congr 1; ext i; simp
      rw [hlhs, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro J _
      simp only [Finset.singleton_subset_iff]
      split_ifs <;> ring
    rw [hswap]
    apply Finset.sum_eq_zero
    intro i _
    rw [sum_powerset_neg_one_filter {i} (by simp; omega), mul_zero]
  have h2 : (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
      ∑ i ∈ J, ∑ j ∈ J, (-1 : ℝ) ^ J.card * (x i * x j)) = 0 := by
    have hswap : (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
        ∑ i ∈ J, ∑ j ∈ J, (-1 : ℝ) ^ J.card * (x i * x j)) =
        ∑ i : Fin k, ∑ j : Fin k, (x i * x j) *
          (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun J => ({i, j} : Finset (Fin k)) ⊆ J),
            (-1 : ℝ) ^ J.card) := by
      have hlhs : (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
          ∑ i ∈ J, ∑ j ∈ J, (-1 : ℝ) ^ J.card * (x i * x j)) =
          ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
            ∑ i : Fin k, ∑ j : Fin k, if i ∈ J ∧ j ∈ J then (-1 : ℝ) ^ J.card * (x i * x j) else 0 := by
        apply Finset.sum_congr rfl; intro J _
        have hstep1 : (∑ i : Fin k, ∑ j : Fin k, if i ∈ J ∧ j ∈ J then (-1 : ℝ) ^ J.card * (x i * x j) else 0) =
            ∑ i : Fin k, if i ∈ J then ∑ j : Fin k, if j ∈ J then (-1 : ℝ) ^ J.card * (x i * x j) else 0 else 0 := by
          apply Finset.sum_congr rfl; intro i _
          by_cases hi : i ∈ J <;> simp [hi]
        rw [hstep1, ← Finset.sum_filter]
        have hsub : Finset.univ.filter (fun i : Fin k => i ∈ J) = J := by ext i; simp
        rw [hsub]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_filter, hsub]
      rw [hlhs, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro J _
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      split_ifs <;> ring
    rw [hswap]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    have hcard : ({i, j} : Finset (Fin k)).card < k := by
      have := Finset.card_le_two (a := i) (b := j)
      omega
    rw [sum_powerset_neg_one_filter {i, j} hcard, mul_zero]
  rw [h0, h1, h2]
  ring

-- 2. Properties of TDef and vDef
private lemma TDef_odd {k : ℕ} (hk : 3 ≤ k) (heven : Even k) (x : Fin k → ℝ) (t : ℝ) :
    TDef k x (-t) = -TDef k x t := by
  have hsum : TDef k x t + TDef k x (-t) = 0 := by
    simp only [TDef]
    have hcompl : (∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
        (-1 : ℝ) ^ J.card * (max (-t + (∑ i, x i) - 2 * (∑ i ∈ J, x i)) 0) ^ 2) =
        ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1 : ℝ) ^ J.card * (max (-(t + (∑ i, x i) - 2 * (∑ i ∈ J, x i))) 0) ^ 2 := by
      refine Finset.sum_nbij (fun J => Finset.univ \ J) ?_ ?_ ?_ ?_
      · intro J _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
      · intro J1 _ J2 _ heq
        ext i
        have := Finset.ext_iff.mp heq i
        simp at this
        tauto
      · intro J _
        refine ⟨Finset.univ \ J, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        ext i; simp
      · intro J _
        have hcard : (Finset.univ \ J).card = k - J.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
        have hle : J.card ≤ k := by simpa using Finset.card_le_univ J
        have hsign : (-1 : ℝ) ^ (k - J.card) = (-1 : ℝ) ^ J.card := by
          rcases heven with ⟨m, hm⟩
          have h1 : (-1 : ℝ) ^ (k - J.card) * (-1 : ℝ) ^ J.card = (-1 : ℝ) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          have h2 : (-1 : ℝ) ^ k = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
          have h3 : ((-1 : ℝ) ^ J.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          calc (-1 : ℝ) ^ (k - J.card)
              = (-1 : ℝ) ^ (k - J.card) * ((-1 : ℝ) ^ J.card) ^ 2 := by rw [h3, mul_one]
            _ = ((-1 : ℝ) ^ (k - J.card) * (-1 : ℝ) ^ J.card) * (-1 : ℝ) ^ J.card := by ring
            _ = (-1 : ℝ) ^ J.card := by rw [h1, h2, one_mul]
        have hsumc : (∑ i ∈ Finset.univ \ J, x i) = (∑ i, x i) - (∑ i ∈ J, x i) := by
          have := Finset.sum_sdiff (Finset.subset_univ J) (f := x)
          linarith
        rw [hcard, hsign, hsumc]
        congr 2
        ring
    rw [hcompl, ← Finset.sum_add_distrib]
    have hcomb : ∀ J : Finset (Fin k),
        (-1 : ℝ) ^ J.card * (max (t + (∑ i, x i) - 2 * (∑ i ∈ J, x i)) 0) ^ 2 +
        (-1 : ℝ) ^ J.card * (max (-(t + (∑ i, x i) - 2 * (∑ i ∈ J, x i))) 0) ^ 2 =
        (-1 : ℝ) ^ J.card * (t + (∑ i, x i) - 2 * (∑ i ∈ J, x i)) ^ 2 := by
      intro J
      set a := t + (∑ i, x i) - 2 * (∑ i ∈ J, x i)
      by_cases ha : 0 ≤ a
      · rw [max_eq_left ha, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    simp_rw [hcomb]
    exact sum_powerset_quad_eq_zero hk (t + ∑ i, x i) x
  linarith

private lemma TDef_eq_zero_of_ge {k : ℕ} (hk : 3 ≤ k) {x : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i)
    {t : ℝ} (ht : ∑ i, x i ≤ t) : TDef k x t = 0 := by
  simp only [TDef]
  have hmax : ∀ J ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℝ) ^ J.card * (max (t + (∑ i, x i) - 2 * (∑ i ∈ J, x i)) 0) ^ 2 =
      (-1 : ℝ) ^ J.card * (t + (∑ i, x i) - 2 * (∑ i ∈ J, x i)) ^ 2 := by
    intro J _
    have hsub : ∑ i ∈ J, x i ≤ ∑ i : Fin k, x i :=
      Finset.sum_le_univ_sum_of_nonneg hx
    rw [max_eq_left (by linarith)]
  rw [Finset.sum_congr rfl hmax]
  exact sum_powerset_quad_eq_zero hk (t + ∑ i, x i) x

private lemma TDef_smul {k : ℕ} {u : ℝ} (hu : 0 < u) (z : Fin k → ℝ) (t : ℝ) :
    TDef k (u • z) t = u ^ 2 * TDef k z (t / u) := by
  simp only [TDef]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  have hs1 : (∑ i : Fin k, (u • z) i) = u * ∑ i, z i := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hs2 : (∑ i ∈ J, (u • z) i) = u * ∑ i ∈ J, z i := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hu0 : u ≠ 0 := ne_of_gt hu
  have harg : t + (∑ i, (u • z) i) - 2 * (∑ i ∈ J, (u • z) i) =
      u * (t / u + (∑ i, z i) - 2 * (∑ i ∈ J, z i)) := by
    rw [hs1, hs2]; field_simp [hu0]
  rw [harg, ← mul_zero u, ← mul_max_of_nonneg _ _ hu.le]
  ring

private lemma vDef_eq_two_TDef {k : ℕ} (hk : 3 ≤ k) (heven : Even k) (y : Fin k → ℝ) :
    vDef k (liftDef k 1 y) = 2 * TDef k y (1 - ∑ i, y i) := by
  simp only [vDef]
  let P := (Finset.univ : Finset (Fin (k + 1))).powerset
  let P0 := P.filter (fun J => Fin.last k ∉ J)
  let P1 := P.filter (fun J => Fin.last k ∈ J)
  have hsplit : P = P0 ∪ P1 := by ext J; simp [P0, P1]; tauto
  have hdisj : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]; intro J h0 h1
    exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  have hP0 : (∑ J ∈ P0, (-1 : ℝ) ^ J.card * (max (1 - 2 * (∑ i ∈ J, liftDef k 1 y i)) 0) ^ 2) =
      TDef k y (1 - ∑ i, y i) := by
    simp only [TDef]
    symm
    refine Finset.sum_nbij (fun J => J.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
    · intro J _
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro i _ h
      exact Fin.castSucc_ne_last i h
    · intro J1 _ J2 _ h
      exact Finset.map_injective Fin.castSuccEmb h
    · intro K hK
      have hlast : Fin.last k ∉ K := (Finset.mem_filter.mp hK).2
      refine ⟨K.preimage Fin.castSucc (fun a _ b _ h => Fin.castSucc_injective k h),
        Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      ext i
      simp only [Finset.mem_map, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact Finset.mem_preimage.mp ha
      · intro hi
        have hlt : i.val < k := by
          have := i.isLt
          have hne : i ≠ Fin.last k := fun h => hlast (h ▸ hi)
          have hne' : i.val ≠ k := fun h => hne (Fin.ext h)
          omega
        refine ⟨⟨i.val, hlt⟩, Finset.mem_preimage.mpr ?_, by ext; rfl⟩
        convert hi using 1
        ext; rfl
    · intro J _
      rw [Finset.card_map, Finset.sum_map]
      have hsum : (∑ i ∈ J, liftDef k 1 y (Fin.castSuccEmb i)) = ∑ i ∈ J, y i := by
        apply Finset.sum_congr rfl; intro i _
        simp [liftDef, i.isLt]
      rw [hsum]
      congr 2; ring
  have hP1 : (∑ J ∈ P1, (-1 : ℝ) ^ J.card * (max (1 - 2 * (∑ i ∈ J, liftDef k 1 y i)) 0) ^ 2) =
      -TDef k y (-(1 - ∑ i, y i)) := by
    simp only [TDef, ← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_nbij (fun J => insert (Fin.last k) (J.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
    · intro J _
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.mem_insert_self _ _⟩
    · intro J1 _ J2 _ h
      have h1 : Fin.last k ∉ J1.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro i _ h'; exact Fin.castSucc_ne_last i h'
      have h2 : Fin.last k ∉ J2.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro i _ h'; exact Fin.castSucc_ne_last i h'
      have he := congrArg (fun S => S.erase (Fin.last k)) h
      rw [Finset.erase_insert h1, Finset.erase_insert h2] at he
      exact Finset.map_injective Fin.castSuccEmb he
    · intro K hK
      have hlast : Fin.last k ∈ K := (Finset.mem_filter.mp hK).2
      let K' := K.erase (Fin.last k)
      refine ⟨K'.preimage Fin.castSucc (fun a _ b _ h => Fin.castSucc_injective k h),
        Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      ext i
      simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
      constructor
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact hlast
        · exact (Finset.mem_erase.mp (Finset.mem_preimage.mp ha)).2
      · intro hi
        by_cases h : i = Fin.last k
        · exact Or.inl h
        · right
          have hlt : i.val < k := by
            have := i.isLt
            have hne : i.val ≠ k := fun h' => h (Fin.ext h')
            omega
          refine ⟨⟨i.val, hlt⟩, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨?_, ?_⟩), by ext; rfl⟩
          · exact Fin.castSucc_ne_last _
          · convert hi using 1; ext; rfl
    · intro J _
      have hnot : Fin.last k ∉ J.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro i _ h'; exact Fin.castSucc_ne_last i h'
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.sum_insert hnot, Finset.sum_map]
      have hsum : (∑ i ∈ J, liftDef k 1 y (Fin.castSuccEmb i)) = ∑ i ∈ J, y i := by
        apply Finset.sum_congr rfl; intro i _
        simp [liftDef, i.isLt]
      have hlastval : liftDef k 1 y (Fin.last k) = 1 - ∑ i, y i := by
        simp [liftDef]
      rw [hsum, hlastval, pow_succ]
      have harg : 1 - 2 * (1 - ∑ i, y i + ∑ i ∈ J, y i) =
          -(1 - ∑ i, y i) + ∑ i, y i - 2 * ∑ i ∈ J, y i := by ring
      rw [harg]
      ring
  change (∑ J ∈ P, (-1 : ℝ) ^ J.card * (max (1 - 2 * (∑ i ∈ J, liftDef k 1 y i)) 0) ^ 2) = _
  rw [hsplit, Finset.sum_union hdisj, hP0, hP1, TDef_odd hk heven]
  ring

private lemma vDef_perm {k : ℕ} (x : Fin (k + 1) → ℝ) (σ : Equiv.Perm (Fin (k + 1))) :
    vDef k (x ∘ σ) = vDef k x := by
  simp only [vDef]
  refine Finset.sum_nbij (fun J => J.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro J _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro J1 _ J2 _ h; exact Finset.map_injective σ.toEmbedding h
  · intro K _
    refine ⟨K.map σ.symm.toEmbedding, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    ext i; simp [Equiv.apply_symm_apply]
  · intro J _
    rw [Finset.card_map, Finset.sum_map]
    rfl

-- 3. Scaling and polar simplex lintegral
private lemma lintegral_comp_smul_fin {l : ℕ} {u : ℝ} (hu : 0 < u) (g : (Fin l → ℝ) → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ z : Fin l → ℝ, g z) = ENNReal.ofReal (u ^ l) * ∫⁻ w : Fin l → ℝ, g (u • w) := by
  have hmap : Measure.map (u • · : (Fin l → ℝ) → (Fin l → ℝ)) volume =
      ENNReal.ofReal |(u ^ Module.finrank ℝ (Fin l → ℝ))⁻¹| • volume :=
    Measure.map_addHaar_smul volume (ne_of_gt hu)
  have hfin : Module.finrank ℝ (Fin l → ℝ) = l := Module.finrank_fin_fun ℝ
  rw [hfin, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hu.le l))] at hmap
  have hmeas : Measurable (fun w : Fin l → ℝ => u • w) := measurable_const_smul u
  have hlint := MeasureTheory.lintegral_map (μ := volume) hg hmeas
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hlint
  rw [← hlint, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hu.le l),
      mul_inv_cancel₀ (ne_of_gt (pow_pos hu l)), ENNReal.ofReal_one, one_mul]

private lemma liftDef_smul {l : ℕ} (u : ℝ) (w : Fin l → ℝ) :
    liftDef l u (u • w) = u • liftDef l 1 w := by
  ext i
  simp only [liftDef, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rfl
  · rw [← Finset.mul_sum]; ring

private lemma measurable_liftDef (l : ℕ) :
    Measurable (fun p : ℝ × (Fin l → ℝ) => liftDef l p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [liftDef]
  split_ifs with h
  · exact (measurable_pi_apply (⟨i.val, h⟩ : Fin l)).comp measurable_snd
  · exact measurable_fst.sub (measurable_finset_sum' Finset.univ (fun j (p : ℝ × (Fin l → ℝ)) => p.2 j)
      fun j _ => (measurable_pi_apply j).comp measurable_snd)

private lemma measurable_liftDef_fixed (l : ℕ) (u : ℝ) :
    Measurable (fun w : Fin l → ℝ => liftDef l u w) :=
  (measurable_liftDef l).comp (measurable_const.prodMk measurable_id)

private lemma simplex_polar_lintegral {l : ℕ}
    (F : ℝ → (Fin (l + 1) → ℝ) → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    (∫⁻ y : Fin (l + 1) → ℝ,
      if ∀ i, 0 < y i then F (∑ i, y i) (fun i => y i / (∑ j, y j)) else 0) =
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ l) *
      ∫⁻ w : Fin l → ℝ, if ∀ i, 0 < liftDef l 1 w i then F u (liftDef l 1 w) else 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 1) => ℝ) (Fin.last l)
  have he : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (l + 1) => ℝ) (Fin.last l)
  let G : (Fin (l + 1) → ℝ) → ℝ≥0∞ :=
    fun y => if ∀ i, 0 < y i then F (∑ i, y i) (fun i => y i / (∑ j, y j)) else 0
  have hG_meas : Measurable G := by
    refine Measurable.ite ?_ ?_ measurable_const
    · have : {y : Fin (l + 1) → ℝ | ∀ i, 0 < y i} = ⋂ i : Fin (l + 1), {y | 0 < y i} := by
        ext y; simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    · change Measurable (Function.uncurry F ∘ fun y : Fin (l + 1) → ℝ => (∑ i, y i, fun i => y i / ∑ j, y j))
      refine hF.comp (Measurable.prodMk (measurable_finset_sum' Finset.univ (fun i (y : Fin (l + 1) → ℝ) => y i)
        fun i _ => measurable_pi_apply i) ?_)
      refine measurable_pi_iff.mpr fun i => ?_
      exact (measurable_pi_apply i).div (measurable_finset_sum' Finset.univ (fun j (y : Fin (l + 1) → ℝ) => y j)
        fun j _ => measurable_pi_apply j)
  have h1 : (∫⁻ y : Fin (l + 1) → ℝ, G y) = ∫⁻ p : ℝ × (Fin l → ℝ), G (e.symm p) := by
    have := he.symm.lintegral_comp_emb e.symm.measurableEmbedding G
    simpa using this.symm
  change (∫⁻ y : Fin (l + 1) → ℝ, G y) = _
  rw [h1, Measure.volume_eq_prod,
      MeasureTheory.lintegral_prod_symm (fun p => G (e.symm p)) (hG_meas.comp e.symm.measurable).aemeasurable]
  have hinsert : ∀ (s : ℝ) (z : Fin l → ℝ),
      e.symm (s, z) = liftDef l (s + ∑ j, z j) z := by
    intro s z
    ext i
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, liftDef]
    by_cases h : i.val < l
    · rw [dif_pos h]
      change @Fin.insertNth l (fun _ => ℝ) (Fin.last l) s z i = z ⟨i.val, h⟩
      have hlt : i = Fin.castSucc ⟨i.val, h⟩ := by ext; rfl
      conv_lhs => rw [hlt]
      simpa [Fin.succAbove_of_castSucc_lt, Fin.castSucc_lt_last] using
        @Fin.insertNth_apply_succAbove l (fun _ => ℝ) (Fin.last l) s z ⟨i.val, h⟩
    · rw [dif_neg h]
      change @Fin.insertNth l (fun _ => ℝ) (Fin.last l) s z i = s + ∑ j, z j - ∑ j, z j
      have hlast : i = Fin.last l := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      rw [hlast, Fin.insertNth_apply_same]
      ring
  have hsum_lift : ∀ (u : ℝ) (z : Fin l → ℝ), (∑ i : Fin (l + 1), liftDef l u z i) = u := by
    intro u z
    rw [Fin.sum_univ_castSucc]
    have h1' : (∑ i : Fin l, liftDef l u z i.castSucc) = ∑ i : Fin l, z i := by
      apply Finset.sum_congr rfl; intro i _; simp [liftDef, i.isLt]
    have h2' : liftDef l u z (Fin.last l) = u - ∑ i, z i := by simp [liftDef]
    rw [h1', h2']
    ring
  have hstep1 : ∀ z : Fin l → ℝ,
      (∫⁻ s : ℝ, G (e.symm (s, z))) =
      ∫⁻ u : ℝ, if 0 < u ∧ ∀ i, 0 < liftDef l u z i then F u (fun i => liftDef l u z i / u) else 0 := by
    intro z
    have hshift := MeasureTheory.lintegral_sub_right_eq_self (μ := volume)
      (fun s : ℝ => G (e.symm (s, z))) (∑ j, z j)
    rw [← hshift]
    apply lintegral_congr
    intro u
    rw [hinsert (u - ∑ j, z j) z]
    have hu : u - ∑ j, z j + ∑ j, z j = u := by ring
    rw [hu]
    simp only [G, hsum_lift]
    by_cases hall : ∀ i, 0 < liftDef l u z i
    · have hu_pos : 0 < u := by
        rw [← hsum_lift u z]
        exact Finset.sum_pos (fun i _ => hall i) Finset.univ_nonempty
      rw [if_pos hall, if_pos ⟨hu_pos, hall⟩]
    · rw [if_neg hall, if_neg (fun h => hall h.2)]
  simp_rw [hstep1]
  have hH_meas : Measurable (fun p : (Fin l → ℝ) × ℝ =>
      if 0 < p.2 ∧ ∀ i, 0 < liftDef l p.2 p.1 i then F p.2 (fun i => liftDef l p.2 p.1 i / p.2) else 0) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · have : {p : (Fin l → ℝ) × ℝ | 0 < p.2 ∧ ∀ i, 0 < liftDef l p.2 p.1 i} =
          {p | 0 < p.2} ∩ ⋂ i : Fin (l + 1), {p | 0 < liftDef l p.2 p.1 i} := by
        ext p; simp
      rw [this]
      refine (measurableSet_lt measurable_const measurable_snd).inter
        (MeasurableSet.iInter fun i => measurableSet_lt measurable_const ?_)
      exact (measurable_pi_apply i).comp ((measurable_liftDef l).comp (measurable_snd.prodMk measurable_fst))
    · change Measurable (Function.uncurry F ∘ fun p : (Fin l → ℝ) × ℝ => (p.2, fun i => liftDef l p.2 p.1 i / p.2))
      refine hF.comp (Measurable.prodMk measurable_snd ?_)
      refine measurable_pi_iff.mpr fun i => ?_
      exact ((measurable_pi_apply i).comp ((measurable_liftDef l).comp (measurable_snd.prodMk measurable_fst))).div
        measurable_snd
  rw [MeasureTheory.lintegral_lintegral_swap hH_meas.aemeasurable]
  have hstep2 : ∀ u : ℝ,
      (∫⁻ z : Fin l → ℝ,
        if 0 < u ∧ ∀ i, 0 < liftDef l u z i then F u (fun i => liftDef l u z i / u) else 0) =
      Set.indicator (Set.Ioi (0 : ℝ)) (fun u => ENNReal.ofReal (u ^ l) *
        ∫⁻ w : Fin l → ℝ, if ∀ i, 0 < liftDef l 1 w i then F u (liftDef l 1 w) else 0) u := by
    intro u
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem hu]
      have hmeas_z : Measurable (fun z : Fin l → ℝ =>
          if 0 < u ∧ ∀ i, 0 < liftDef l u z i then F u (fun i => liftDef l u z i / u) else 0) :=
        hH_meas.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_comp_smul_fin hu _ hmeas_z]
      congr 1
      apply lintegral_congr
      intro w
      rw [liftDef_smul u w]
      have hiff : (0 < u ∧ ∀ i, 0 < (u • liftDef l 1 w) i) ↔ ∀ i, 0 < liftDef l 1 w i := by
        simp only [Pi.smul_apply, smul_eq_mul]
        constructor
        · rintro ⟨_, h⟩ i; exact (mul_pos_iff_of_pos_left hu).mp (h i)
        · intro h; exact ⟨hu, fun i => mul_pos hu (h i)⟩
      by_cases hw : ∀ i, 0 < liftDef l 1 w i
      · rw [if_pos (hiff.mpr hw), if_pos hw]
        congr 1
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hu)]
      · rw [if_neg (fun h => hw (hiff.mp h)), if_neg hw]
    · rw [Set.indicator_of_notMem hu]
      have : ∀ z : Fin l → ℝ,
          (if 0 < u ∧ ∀ i, 0 < liftDef l u z i then F u (fun i => liftDef l u z i / u) else 0) = 0 := by
        intro z; exact if_neg (fun h => hu h.1)
      simp [this]
  simp_rw [hstep2]
  rw [MeasureTheory.lintegral_indicator measurableSet_Ioi]

-- 4. Gamma and Dirichlet simplex lintegral
private lemma ofReal_Gamma_eq_lintegral {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (Real.Gamma s) =
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x) * x ^ (s - 1)) := by
  rw [Real.Gamma_eq_integral hs, MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (Real.GammaIntegral_convergent hs)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hx) _)

private lemma lintegral_pi_prod_fin {n : ℕ} (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y : Fin n → ℝ, ∏ i : Fin n, f (y i)) = (∫⁻ x : ℝ, f x) ^ n := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, lintegral_const, one_mul]
    exact Measure.pi_univ _
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    have he : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    have h1 : (∫⁻ y : Fin (n + 1) → ℝ, ∏ i : Fin (n + 1), f (y i)) =
        ∫⁻ p : ℝ × (Fin n → ℝ), ∏ i : Fin (n + 1), f (e.symm p i) := by
      have := he.symm.lintegral_comp_emb e.symm.measurableEmbedding (fun y => ∏ i, f (y i))
      simpa using this.symm
    have hprod : ∀ p : ℝ × (Fin n → ℝ),
        (∏ i : Fin (n + 1), f (e.symm p i)) = f p.1 * ∏ j : Fin n, f (p.2 j) := by
      intro ⟨s, z⟩
      rw [Fin.prod_univ_castSucc, mul_comm]
      congr 1
      · simp [e]
      · apply Finset.prod_congr rfl; intro j _
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have := @Fin.insertNth_apply_succAbove n (fun _ => ℝ) (Fin.last n) s z j
        simpa [Fin.succAbove_of_castSucc_lt, Fin.castSucc_lt_last] using congrArg f this
    rw [h1]
    simp_rw [hprod]
    have hm : Measurable (fun p : ℝ × (Fin n → ℝ) => f p.1 * ∏ j : Fin n, f (p.2 j)) :=
      (hf.comp measurable_fst).mul (Finset.measurable_prod Finset.univ fun j _ => hf.comp ((measurable_pi_apply j).comp measurable_snd))
    have hm_z : Measurable (fun z : Fin n → ℝ => ∏ j : Fin n, f (z j)) :=
      Finset.measurable_prod Finset.univ fun j _ => hf.comp (measurable_pi_apply j)
    rw [Measure.volume_eq_prod, MeasureTheory.lintegral_prod _ hm.aemeasurable]
    have hinner : ∀ a : ℝ, (∫⁻ b : Fin n → ℝ, f a * ∏ j : Fin n, f (b j)) =
        f a * ∫⁻ b : Fin n → ℝ, ∏ j : Fin n, f (b j) := fun a =>
      MeasureTheory.lintegral_const_mul (f a) hm_z
    simp_rw [hinner]
    rw [MeasureTheory.lintegral_mul_const _ hf, ih, pow_succ']

private lemma dirichlet_simplex_lintegral {l : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ w : Fin l → ℝ,
      if ∀ i, 0 < liftDef l 1 w i then ENNReal.ofReal (∏ i, (liftDef l 1 w i) ^ (δ - 1)) else 0) =
    ENNReal.ofReal (Real.Gamma δ ^ (l + 1) / Real.Gamma (((l + 1 : ℕ) : ℝ) * δ)) := by
  let F : ℝ → (Fin (l + 1) → ℝ) → ℝ≥0∞ := fun u x =>
    ENNReal.ofReal (Real.exp (-u) * u ^ ((((l + 1 : ℕ) : ℝ) * δ) - ((l + 1 : ℕ) : ℝ)) *
      ∏ i : Fin (l + 1), (x i) ^ (δ - 1))
  have hF_meas : Measurable (Function.uncurry F) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine ((Real.measurable_exp.comp measurable_fst.neg).mul
      (measurable_fst.pow_const _)).mul ?_
    exact Finset.measurable_prod _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).pow_const _
  have hpolar := simplex_polar_lintegral F hF_meas
  -- Evaluate LHS as Gamma(δ)^(l+1)
  have hlhs : (∫⁻ y : Fin (l + 1) → ℝ,
      if ∀ i, 0 < y i then F (∑ i, y i) (fun i => y i / (∑ j, y j)) else 0) =
      ENNReal.ofReal (Real.Gamma δ ^ (l + 1)) := by
    let g1 : ℝ → ℝ≥0∞ := fun t => if 0 < t then ENNReal.ofReal (Real.exp (-t) * t ^ (δ - 1)) else 0
    have hg1_meas : Measurable g1 :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id)
        (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp measurable_id.neg).mul (measurable_id.pow_const _)))
        measurable_const
    have hpt : ∀ y : Fin (l + 1) → ℝ,
        (if ∀ i, 0 < y i then F (∑ i, y i) (fun i => y i / (∑ j, y j)) else 0) =
        ∏ i : Fin (l + 1), g1 (y i) := by
      intro y
      by_cases hy : ∀ i, 0 < y i
      · rw [if_pos hy]
        have hpos_sum : 0 < ∑ i, y i := Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty
        have hprod_g1 : (∏ i : Fin (l + 1), g1 (y i)) =
            ENNReal.ofReal (∏ i : Fin (l + 1), Real.exp (-y i) * (y i) ^ (δ - 1)) := by
          have h1 : ∀ i, g1 (y i) = ENNReal.ofReal (Real.exp (-y i) * (y i) ^ (δ - 1)) := fun i => if_pos (hy i)
          simp_rw [h1]
          rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hy i).le _))]
        rw [hprod_g1]
        simp only [F]
        congr 1
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
        have hdiv_prod : (∏ i : Fin (l + 1), (y i / ∑ j, y j) ^ (δ - 1)) =
            (∏ i : Fin (l + 1), (y i) ^ (δ - 1)) / (∑ j, y j) ^ ((((l + 1 : ℕ) : ℝ) * (δ - 1))) := by
          have hterm : ∀ i : Fin (l + 1), (y i / ∑ j, y j) ^ (δ - 1) =
              (y i) ^ (δ - 1) / (∑ j, y j) ^ (δ - 1) := fun i =>
            Real.div_rpow (hy i).le hpos_sum.le (δ - 1)
          simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_sum.le, mul_comm]
        rw [hdiv_prod]
        have hpow_eq : (∑ j, y j) ^ ((((l + 1 : ℕ) : ℝ) * δ) - ((l + 1 : ℕ) : ℝ)) =
            (∑ j, y j) ^ ((((l + 1 : ℕ) : ℝ) * (δ - 1))) := by congr 1; ring
        rw [hpow_eq]
        have hne : (∑ j, y j) ^ ((((l + 1 : ℕ) : ℝ) * (δ - 1))) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos_sum _)
        field_simp [hne]
      · rw [if_neg hy]
        push_neg at hy
        obtain ⟨i0, hi0⟩ := hy
        have h0 : g1 (y i0) = 0 := if_neg (not_lt.mpr hi0)
        exact (Finset.prod_eq_zero (Finset.mem_univ i0) h0).symm
    simp_rw [hpt]
    rw [lintegral_pi_prod_fin g1 hg1_meas]
    have hg1_int : (∫⁻ x : ℝ, g1 x) = ENNReal.ofReal (Real.Gamma δ) := by
      have : g1 = Set.indicator (Set.Ioi (0 : ℝ)) (fun t => ENNReal.ofReal (Real.exp (-t) * t ^ (δ - 1))) := by
        ext t; simp [g1, Set.indicator]
      rw [this, MeasureTheory.lintegral_indicator measurableSet_Ioi, ← ofReal_Gamma_eq_lintegral hδ]
    rw [hg1_int, ENNReal.ofReal_pow (Real.Gamma_pos_of_pos hδ).le]
  -- Evaluate RHS as Gamma((l+1)*δ) * D
  set D := ∫⁻ w : Fin l → ℝ,
    if ∀ i, 0 < liftDef l 1 w i then ENNReal.ofReal (∏ i, (liftDef l 1 w i) ^ (δ - 1)) else 0
  have hrhs : (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ l) *
      ∫⁻ w : Fin l → ℝ, if ∀ i, 0 < liftDef l 1 w i then F u (liftDef l 1 w) else 0) =
      ENNReal.ofReal (Real.Gamma (((l + 1 : ℕ) : ℝ) * δ)) * D := by
    have hinner : ∀ u ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ l) *
          (∫⁻ w : Fin l → ℝ, if ∀ i, 0 < liftDef l 1 w i then F u (liftDef l 1 w) else 0) =
        ENNReal.ofReal (Real.exp (-u) * u ^ ((((l + 1 : ℕ) : ℝ) * δ) - 1)) * D := by
      intro u hu
      have hu0 : 0 < u := hu
      have hfactor : ∀ w : Fin l → ℝ,
          (if ∀ i, 0 < liftDef l 1 w i then F u (liftDef l 1 w) else 0) =
          ENNReal.ofReal (Real.exp (-u) * u ^ ((((l + 1 : ℕ) : ℝ) * δ) - ((l + 1 : ℕ) : ℝ))) *
            (if ∀ i, 0 < liftDef l 1 w i then ENNReal.ofReal (∏ i, (liftDef l 1 w i) ^ (δ - 1)) else 0) := by
        intro w
        split_ifs with hw
        · simp only [F]
          rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu0.le _))]
        · simp
      simp_rw [hfactor]
      have hmeas_w : Measurable (fun w : Fin l → ℝ =>
          if ∀ i, 0 < liftDef l 1 w i then ENNReal.ofReal (∏ i, (liftDef l 1 w i) ^ (δ - 1)) else 0) := by
        refine Measurable.ite ?_ ?_ measurable_const
        · have : {w : Fin l → ℝ | ∀ i, 0 < liftDef l 1 w i} = ⋂ i : Fin (l + 1), {w | 0 < liftDef l 1 w i} := by
            ext w; simp
          rw [this]
          exact MeasurableSet.iInter fun i =>
            measurableSet_lt measurable_const ((measurable_pi_apply i).comp (measurable_liftDef_fixed l 1))
        · exact ENNReal.measurable_ofReal.comp
            (Finset.measurable_prod _ fun i _ => ((measurable_pi_apply i).comp (measurable_liftDef_fixed l 1)).pow_const _)
      rw [MeasureTheory.lintegral_const_mul _ hmeas_w, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hu0.le l)]
      congr 2
      have hmul : u ^ l * (Real.exp (-u) * u ^ ((((l + 1 : ℕ) : ℝ) * δ) - ((l + 1 : ℕ) : ℝ))) =
          Real.exp (-u) * (u ^ (l : ℝ) * u ^ ((((l + 1 : ℕ) : ℝ) * δ) - ((l + 1 : ℕ) : ℝ))) := by
        rw [Real.rpow_natCast]; ring
      rw [hmul, ← Real.rpow_add hu0]
      congr 2
      push_cast; ring
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hmeas_u : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x) * x ^ ((((l + 1 : ℕ) : ℝ) * δ) - 1))) :=
      ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp measurable_id.neg).mul (measurable_id.pow_const _))
    rw [MeasureTheory.lintegral_mul_const _ hmeas_u]
    have hpos : 0 < ((l + 1 : ℕ) : ℝ) * δ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos l)) hδ
    rw [← ofReal_Gamma_eq_lintegral hpos]
  rw [hlhs, hrhs] at hpolar
  have hpos : 0 < ((l + 1 : ℕ) : ℝ) * δ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos l)) hδ
  have hGpos : 0 < Real.Gamma (((l + 1 : ℕ) : ℝ) * δ) := Real.Gamma_pos_of_pos hpos
  have hGne0 : ENNReal.ofReal (Real.Gamma (((l + 1 : ℕ) : ℝ) * δ)) ≠ 0 := by
    simpa [ENNReal.ofReal_eq_zero] using hGpos
  have hGnet : ENNReal.ofReal (Real.Gamma (((l + 1 : ℕ) : ℝ) * δ)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hD : ENNReal.ofReal (Real.Gamma (((l + 1 : ℕ) : ℝ) * δ)) * D =
      ENNReal.ofReal (Real.Gamma (((l + 1 : ℕ) : ℝ) * δ)) *
      ENNReal.ofReal (Real.Gamma δ ^ (l + 1) / Real.Gamma (((l + 1 : ℕ) : ℝ) * δ)) := by
    rw [← hpolar, ← ENNReal.ofReal_mul hGpos.le, mul_div_cancel₀ _ (ne_of_gt hGpos)]
  exact (ENNReal.mul_right_inj hGne0 hGnet).mp hD

-- 5. Coordinate symmetry for deleting one factor in the denominator of mass
private lemma lintegral_erase_coord_eq {k : ℕ} (j : Fin (k + 1)) :
    (∫⁻ y : Fin k → ℝ,
      if ∀ i, 0 < liftDef k 1 y i then
        ENNReal.ofReal (|vDef k (liftDef k 1 y)| / ∏ i ∈ Finset.univ.erase j, liftDef k 1 y i)
      else 0) =
    ∫⁻ y : Fin k → ℝ,
      if ∀ i, 0 < liftDef k 1 y i then
        ENNReal.ofReal (|vDef k (liftDef k 1 y)| / ∏ i : Fin k, y i)
      else 0 := by
  have hlast_prod : ∀ y : Fin k → ℝ,
      (∏ i ∈ Finset.univ.erase (Fin.last k), liftDef k 1 y i) = ∏ i : Fin k, y i := by
    intro y
    symm
    refine Finset.prod_nbij Fin.castSucc ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩
    · intro i1 _ i2 _ h; exact Fin.castSucc_injective k h
    · intro i hi
      have hne : i ≠ Fin.last k := (Finset.mem_erase.mp hi).1
      have hlt : i.val < k := by
        have := i.isLt
        have hne' : i.val ≠ k := fun h => hne (Fin.ext h)
        omega
      exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _; simp [liftDef, i.isLt]
  by_cases hj : j = Fin.last k
  · subst hj
    apply lintegral_congr; intro y; rw [hlast_prod]
  · have hlt : j.val < k := by
      have := j.isLt
      have hne : j.val ≠ k := fun h => hj (Fin.ext h)
      omega
    let j0 : Fin k := ⟨j.val, hlt⟩
    have hj_eq : j = j0.castSucc := by ext; rfl
    rcases k with _ | m
    · exact (Nat.not_lt_zero _ hlt).elim
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j0
    have he : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j0
    let A : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun y =>
      if ∀ i, 0 < liftDef (m + 1) 1 y i then
        ENNReal.ofReal (|vDef (m + 1) (liftDef (m + 1) 1 y)| / ∏ i ∈ Finset.univ.erase j, liftDef (m + 1) 1 y i)
      else 0
    let B : (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun y =>
      if ∀ i, 0 < liftDef (m + 1) 1 y i then
        ENNReal.ofReal (|vDef (m + 1) (liftDef (m + 1) 1 y)| / ∏ i : Fin (m + 1), y i)
      else 0
    have hA_meas : Measurable A := by
      refine Measurable.ite ?_ ?_ measurable_const
      · have : {y : Fin (m + 1) → ℝ | ∀ i, 0 < liftDef (m + 1) 1 y i} =
            ⋂ i, {y | 0 < liftDef (m + 1) 1 y i} := by ext y; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          measurableSet_lt measurable_const ((measurable_pi_apply i).comp (measurable_liftDef_fixed (m + 1) 1))
      · refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
        · exact measurable_abs_comp ((measurable_vDef (m + 1)).comp (measurable_liftDef_fixed (m + 1) 1))
        · exact measurable_finset_prod' (Finset.univ.erase j) (fun i y => liftDef (m + 1) 1 y i)
            fun i _ => (measurable_pi_apply i).comp (measurable_liftDef_fixed (m + 1) 1)
    have hB_meas : Measurable B := by
      refine Measurable.ite ?_ ?_ measurable_const
      · have : {y : Fin (m + 1) → ℝ | ∀ i, 0 < liftDef (m + 1) 1 y i} =
            ⋂ i, {y | 0 < liftDef (m + 1) 1 y i} := by ext y; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          measurableSet_lt measurable_const ((measurable_pi_apply i).comp (measurable_liftDef_fixed (m + 1) 1))
      · refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
        · exact measurable_abs_comp ((measurable_vDef (m + 1)).comp (measurable_liftDef_fixed (m + 1) 1))
        · exact measurable_finset_prod' Finset.univ (fun i (y : Fin (m + 1) → ℝ) => y i)
            fun i _ => measurable_pi_apply i
    change (∫⁻ y, A y) = ∫⁻ y, B y
    have hA1 : (∫⁻ y, A y) = ∫⁻ p : ℝ × (Fin m → ℝ), A (e.symm p) :=
      (he.symm.lintegral_comp_emb e.symm.measurableEmbedding A).symm
    have hB1 : (∫⁻ y, B y) = ∫⁻ p : ℝ × (Fin m → ℝ), B (e.symm p) :=
      (he.symm.lintegral_comp_emb e.symm.measurableEmbedding B).symm
    rw [hA1, hB1, Measure.volume_eq_prod,
        MeasureTheory.lintegral_prod_symm (fun p => A (e.symm p)) (hA_meas.comp e.symm.measurable).aemeasurable,
        MeasureTheory.lintegral_prod_symm (fun p => B (e.symm p)) (hB_meas.comp e.symm.measurable).aemeasurable]
    apply lintegral_congr
    intro r
    have hshift := MeasureTheory.lintegral_sub_left_eq_self (μ := volume)
      (fun s : ℝ => A (e.symm (s, r))) (1 - ∑ i : Fin m, r i)
    rw [← hshift]
    apply lintegral_congr
    intro s
    let y1 := e.symm (1 - ∑ i : Fin m, r i - s, r)
    let y2 := e.symm (s, r)
    let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap j (Fin.last (m + 1))
    have hsum_ins : ∀ (t : ℝ), (∑ i : Fin (m + 1), e.symm (t, r) i) = t + ∑ i : Fin m, r i := by
      intro t
      simpa [e] using Fin.sum_univ_succAbove (fun i => Fin.insertNth j0 t r i) j0
    have hswap_lift : liftDef (m + 1) 1 y1 = (liftDef (m + 1) 1 y2) ∘ σ := by
      ext i
      simp only [Function.comp_apply, σ]
      by_cases hi1 : i = j
      · rw [hi1, Equiv.swap_apply_left]
        have h1 : liftDef (m + 1) 1 y1 j = 1 - ∑ i' : Fin m, r i' - s := by
          simp only [liftDef, hlt, ↓reduceDIte, y1, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          exact @Fin.insertNth_apply_same m (fun _ => ℝ) j0 (1 - ∑ i' : Fin m, r i' - s) r
        have h2 : liftDef (m + 1) 1 y2 (Fin.last (m + 1)) = 1 - ∑ i' : Fin m, r i' - s := by
          simp only [liftDef, Fin.val_last, lt_self_iff_false, ↓reduceDIte, y2]
          rw [hsum_ins s]; ring
        rw [h1, h2]
      · by_cases hi2 : i = Fin.last (m + 1)
        · rw [hi2, Equiv.swap_apply_right]
          have h1 : liftDef (m + 1) 1 y1 (Fin.last (m + 1)) = s := by
            simp only [liftDef, Fin.val_last, lt_self_iff_false, ↓reduceDIte, y1]
            rw [hsum_ins]; ring
          have h2 : liftDef (m + 1) 1 y2 j = s := by
            simp only [liftDef, hlt, ↓reduceDIte, y2, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
            exact @Fin.insertNth_apply_same m (fun _ => ℝ) j0 s r
          rw [h1, h2]
        · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          have hilt : i.val < m + 1 := by
            have := i.isLt
            have hne : i.val ≠ m + 1 := fun h => hi2 (Fin.ext h)
            omega
          let i0 : Fin (m + 1) := ⟨i.val, hilt⟩
          have hi0ne : i0 ≠ j0 := fun h => hi1 (Fin.ext (by simpa [i0, j0] using congrArg Fin.val h))
          obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hi0ne
          simp only [liftDef, hilt, ↓reduceDIte, y1, y2, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          change @Fin.insertNth m (fun _ => ℝ) j0 (1 - ∑ i' : Fin m, r i' - s) r i0 =
            @Fin.insertNth m (fun _ => ℝ) j0 s r i0
          rw [← hq, @Fin.insertNth_apply_succAbove m (fun _ => ℝ) j0,
              @Fin.insertNth_apply_succAbove m (fun _ => ℝ) j0]
    have hall_iff : (∀ i, 0 < liftDef (m + 1) 1 y1 i) ↔ (∀ i, 0 < liftDef (m + 1) 1 y2 i) := by
      rw [hswap_lift]
      constructor
      · intro h i; simpa using h (σ.symm i)
      · intro h i; exact h (σ i)
    have hprod_eq : (∏ i ∈ Finset.univ.erase j, liftDef (m + 1) 1 y1 i) = ∏ i : Fin (m + 1), y2 i := by
      rw [← hlast_prod y2, hswap_lift]
      refine Finset.prod_nbij (fun i => σ i) ?_ ?_ ?_ ?_
      · intro i hi
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have := σ.injective (heq.trans (Equiv.swap_apply_left j (Fin.last (m + 1))).symm)
        exact (Finset.mem_erase.mp hi).1 this
      · intro a _ b _ h; exact σ.injective h
      · intro b hb
        refine ⟨σ.symm b, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, σ.apply_symm_apply b⟩
        intro heq
        have : b = Fin.last (m + 1) := by
          have := congrArg σ heq
          rw [σ.apply_symm_apply] at this
          simpa [σ] using this
        exact (Finset.mem_erase.mp hb).1 this
      · intro i _; rfl
    simp only [A, B]
    by_cases h2 : ∀ i, 0 < liftDef (m + 1) 1 y2 i
    · rw [if_pos (hall_iff.mpr h2), if_pos h2, hprod_eq, hswap_lift, vDef_perm]
    · rw [if_neg (fun h => h2 (hall_iff.mp h)), if_neg h2]

-- 6. 1D integrals: change of variable u = 1/(1+t) and ∫₀¹ 1/(1+t)^6 dt = 31/160
private lemma lintegral_one_div_one_add_pow6 :
    (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (1 + t) ^ 6)) = ENNReal.ofReal (31 / 160 : ℝ) := by
  have hcont : ContinuousOn (fun t : ℝ => 1 / (1 + t) ^ 6) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    refine continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 6) (fun t ht => ?_)
    have h1t : 0 < 1 + t := by linarith [ht.1]
    exact ne_of_gt (pow_pos h1t 6)
  have hint_Ioc : IntegrableOn (fun t : ℝ => 1 / (1 + t) ^ 6) (Set.Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hcont.intervalIntegrable
  have hint_Ioo : IntegrableOn (fun t : ℝ => 1 / (1 + t) ^ 6) (Set.Ioo (0 : ℝ) 1) :=
    hint_Ioc.mono_set Set.Ioo_subset_Ioc_self
  have hval : (∫ t in Set.Ioo (0 : ℝ) 1, 1 / (1 + t) ^ 6) = 31 / 160 := by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num)]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => -(1 / (5 * (1 + x) ^ 5))) (1 / (1 + t) ^ 6) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have h1t : 1 + t ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
        simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => (1 + x) ^ 5) (5 * (1 + t) ^ 4) t := by
        convert (hasDerivAt_pow 5 (1 + t)).comp t h1 using 1
        · ext x; rfl
        · norm_num
      have h3 : HasDerivAt (fun x : ℝ => 5 * (1 + x) ^ 5) (5 * (5 * (1 + t) ^ 4)) t :=
        h2.const_mul 5
      have hden : 5 * (1 + t) ^ 5 ≠ 0 := by positivity
      have h4 := (h3.inv hden).neg
      have hF_eq : (fun x : ℝ => -(1 / (5 * (1 + x) ^ 5))) = fun x => -((5 * (1 + x) ^ 5)⁻¹) := by
        ext x; simp [one_div]
      rw [hF_eq]
      convert h4 using 1
      field_simp [h1t]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    norm_num
  rw [← hval, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Ioo]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1t : 0 < 1 + t := by linarith [ht.1]
  positivity

private lemma lintegral_u_to_t {k : ℕ} (hk : 3 ≤ k) {x : Fin k → ℝ} (hx : ∀ i, 0 < x i)
    (hsum : ∑ i, x i = 1) :
    (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (u * |TDef k x ((1 - u) / u)|)) =
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (|TDef k x t| / (1 + t) ^ 3) := by
  have hzero : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (u * |TDef k x ((1 - u) / u)|) = 0 := by
    intro u hu
    have hge : ∑ i, x i ≤ (1 - u) / u := by
      rw [hsum, le_div_iff₀ hu.1]; linarith [hu.2]
    rw [TDef_eq_zero_of_ge hk (fun i => (hx i).le) hge, abs_zero, mul_zero, ENNReal.ofReal_zero]
  have hrestrict : (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (u * |TDef k x ((1 - u) / u)|)) =
      ∫⁻ u in Set.Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (u * |TDef k x ((1 - u) / u)|) := by
    have hsplit : Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 2) ∪ ({(1 / 2 : ℝ)} ∪ Set.Ioo (1 / 2 : ℝ) 1) := by
      ext u; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_trichotomy u (1 / 2 : ℝ) with h | h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨h, h2⟩)
      · rintro (⟨h1, h2⟩ | rfl | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    rw [hsplit,
        MeasureTheory.lintegral_union ((measurableSet_singleton (1 / 2 : ℝ)).union measurableSet_Ioo)
          (Set.disjoint_left.mpr fun u h1 h2 => by
            rcases h2 with h2 | h2
            · rw [Set.mem_singleton_iff] at h2; linarith [h1.2]
            · linarith [h1.2, h2.1]),
        MeasureTheory.lintegral_union measurableSet_Ioo
          (Set.disjoint_left.mpr fun u h1 h2 => by
            rw [Set.mem_singleton_iff] at h1; linarith [h2.1])]
    have hz1 : (∫⁻ u in Set.Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (u * |TDef k x ((1 - u) / u)|)) = 0 := by
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hzero, lintegral_zero]
    have hz2 : (∫⁻ u in ({(1 / 2 : ℝ)} : Set ℝ), ENNReal.ofReal (u * |TDef k x ((1 - u) / u)|)) = 0 := by
      rw [MeasureTheory.Measure.restrict_eq_zero.mpr (by simp), lintegral_zero_measure]
    rw [hz1, hz2, zero_add, zero_add]
  rw [hrestrict]
  let φ : ℝ → ℝ := fun t => 1 / (1 + t)
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (1 / 2 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have h1t : 0 < 1 + t := by linarith
      refine ⟨?_, ?_⟩
      · rw [div_lt_div_iff₀ (by norm_num) h1t]; linarith
      · rw [div_lt_one h1t]; linarith
    · rintro ⟨hu1, hu2⟩
      have hu0 : 0 < u := by linarith
      refine ⟨(1 - u) / u, ⟨div_pos (by linarith) hu0, ?_⟩, ?_⟩
      · rw [div_lt_one hu0]; linarith
      · field_simp [ne_of_gt hu0]; ring
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (-(1 / (1 + t) ^ 2)) (Set.Ioo (0 : ℝ) 1) t := by
    intro t ht
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id' t).const_add (1 : ℝ)
    have h2 := h1.inv h1t
    refine (HasDerivAt.hasDerivWithinAt ?_)
    convert h2 using 1
    · ext s; simp [φ, one_div]
    · field_simp [h1t]
  have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := by
    intro t1 ht1 t2 ht2 heq
    have h1 : 1 + t1 ≠ 0 := by linarith [ht1.1]
    have h2 : 1 + t2 ≠ 0 := by linarith [ht2.1]
    simp only [φ] at heq
    rw [div_eq_div_iff h1 h2] at heq
    linarith
  rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  apply MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have habs : |-(1 / (1 + t) ^ 2)| = 1 / (1 + t) ^ 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  rw [habs, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have harg : (1 - φ t) / φ t = t := by
    simp only [φ]; field_simp [ne_of_gt h1t]; ring
  rw [harg]
  simp only [φ]
  field_simp [ne_of_gt h1t]

private lemma lintegral_B_polar {l : ℕ} (hk : 6 ≤ l + 1) (heven : Even (l + 1)) :
    (∫⁻ y : Fin (l + 1) → ℝ, ENNReal.ofReal (
      if ∀ i, 0 < liftDef (l + 1) 1 y i then
        |vDef (l + 1) (liftDef (l + 1) 1 y)| / (((l + 2).factorial : ℝ) * ∏ i, liftDef (l + 1) 1 y i)
      else 0)) =
    ∫⁻ w : Fin l → ℝ,
      if ∀ i, 0 < liftDef l 1 w i then
        ENNReal.ofReal (2 / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)) *
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (|TDef (l + 1) (liftDef l 1 w) t| / (1 + t) ^ 3)
      else 0 := by
  have hk3 : 3 ≤ l + 1 := by omega
  let B : (Fin (l + 1) → ℝ) → ℝ := fun y =>
    if ∀ i, 0 < liftDef (l + 1) 1 y i then
      |vDef (l + 1) (liftDef (l + 1) 1 y)| / (((l + 2).factorial : ℝ) * ∏ i, liftDef (l + 1) 1 y i)
    else 0
  change (∫⁻ y, ENNReal.ofReal (B y)) = _
  -- Step 1: Symmetry reduction of ∫⁻ ofReal(B y)
  have hB_sym : (∫⁻ y, ENNReal.ofReal (B y)) =
      ENNReal.ofReal (1 / ((l + 1).factorial : ℝ)) *
      ∫⁻ y : Fin (l + 1) → ℝ,
        if ∀ i, 0 < liftDef (l + 1) 1 y i then
          ENNReal.ofReal (|vDef (l + 1) (liftDef (l + 1) 1 y)| / ∏ i : Fin (l + 1), y i)
        else 0 := by
    have hpt : ∀ y : Fin (l + 1) → ℝ, ENNReal.ofReal (B y) =
        ENNReal.ofReal (1 / ((l + 2).factorial : ℝ)) *
        ∑ j : Fin (l + 2),
          if ∀ i, 0 < liftDef (l + 1) 1 y i then
            ENNReal.ofReal (|vDef (l + 1) (liftDef (l + 1) 1 y)| /
              ∏ i ∈ Finset.univ.erase j, liftDef (l + 1) 1 y i)
          else 0 := by
      intro y
      by_cases hy : ∀ i, 0 < liftDef (l + 1) 1 y i
      · simp only [B, if_pos hy]
        have hsum1 : (∑ i : Fin (l + 2), liftDef (l + 1) 1 y i) = 1 := by
          rw [Fin.sum_univ_castSucc]
          have h1' : (∑ i : Fin (l + 1), liftDef (l + 1) 1 y i.castSucc) = ∑ i, y i := by
            apply Finset.sum_congr rfl; intro i _; simp [liftDef, i.isLt]
          have h2' : liftDef (l + 1) 1 y (Fin.last (l + 1)) = 1 - ∑ i, y i := by simp [liftDef]
          rw [h1', h2']; ring
        have hnn_j : ∀ j : Fin (l + 2), 0 ≤ |vDef (l + 1) (liftDef (l + 1) 1 y)| /
            ∏ i ∈ Finset.univ.erase j, liftDef (l + 1) 1 y i := fun j =>
          div_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ => (hy i).le)
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn_j j),
            ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hinv : (1 : ℝ) / (∏ i : Fin (l + 2), liftDef (l + 1) 1 y i) =
            ∑ j : Fin (l + 2), 1 / ∏ i ∈ Finset.univ.erase j, liftDef (l + 1) 1 y i := by
          have hterm : ∀ j : Fin (l + 2),
              liftDef (l + 1) 1 y j / (∏ i : Fin (l + 2), liftDef (l + 1) 1 y i) =
              1 / ∏ i ∈ Finset.univ.erase j, liftDef (l + 1) 1 y i := by
            intro j
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            have hne : liftDef (l + 1) 1 y j ≠ 0 := ne_of_gt (hy j)
            field_simp [hne]
          calc (1 : ℝ) / (∏ i : Fin (l + 2), liftDef (l + 1) 1 y i)
              = (∑ i : Fin (l + 2), liftDef (l + 1) 1 y i) / (∏ i : Fin (l + 2), liftDef (l + 1) 1 y i) := by
                rw [hsum1]
            _ = ∑ j : Fin (l + 2), liftDef (l + 1) 1 y j / (∏ i : Fin (l + 2), liftDef (l + 1) 1 y i) :=
                Finset.sum_div _ _ _
            _ = ∑ j : Fin (l + 2), 1 / ∏ i ∈ Finset.univ.erase j, liftDef (l + 1) 1 y i :=
                Finset.sum_congr rfl fun j _ => hterm j
        have hsum_eq : (∑ j : Fin (l + 2), |vDef (l + 1) (liftDef (l + 1) 1 y)| /
            ∏ i ∈ Finset.univ.erase j, liftDef (l + 1) 1 y i) =
            |vDef (l + 1) (liftDef (l + 1) 1 y)| *
              ∑ j : Fin (l + 2), 1 / ∏ i ∈ Finset.univ.erase j, liftDef (l + 1) 1 y i := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        rw [hsum_eq, ← hinv]
        ring
      · simp [B, if_neg hy]
    simp_rw [hpt]
    have hmeas_j : ∀ j : Fin (l + 2), Measurable (fun y : Fin (l + 1) → ℝ =>
        if ∀ i, 0 < liftDef (l + 1) 1 y i then
          ENNReal.ofReal (|vDef (l + 1) (liftDef (l + 1) 1 y)| /
            ∏ i ∈ Finset.univ.erase j, liftDef (l + 1) 1 y i)
        else 0) := by
      intro j
      refine Measurable.ite ?_ ?_ measurable_const
      · have : {y : Fin (l + 1) → ℝ | ∀ i, 0 < liftDef (l + 1) 1 y i} =
            ⋂ i, {y | 0 < liftDef (l + 1) 1 y i} := by ext y; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          measurableSet_lt measurable_const ((measurable_pi_apply i).comp (measurable_liftDef_fixed (l + 1) 1))
      · refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
        · exact measurable_abs_comp ((measurable_vDef (l + 1)).comp (measurable_liftDef_fixed (l + 1) 1))
        · exact measurable_finset_prod' (Finset.univ.erase j) (fun i y => liftDef (l + 1) 1 y i)
            fun i _ => (measurable_pi_apply i).comp (measurable_liftDef_fixed (l + 1) 1)
    rw [MeasureTheory.lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hmeas_j j),
        lintegral_finset_sum' Finset.univ _ fun j _ => hmeas_j j]
    simp_rw [lintegral_erase_coord_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have hfac : ((l + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((l + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hfac, h2]
    ring
  -- Step 2: Polar reduction of ∫⁻ |v| / ∏ y_i
  rw [hB_sym]
  let F : ℝ → (Fin (l + 1) → ℝ) → ℝ≥0∞ := fun u z =>
    if u < 1 then
      ENNReal.ofReal (2 * (u / u ^ l) * |TDef (l + 1) z ((1 - u) / u)| / ∏ i, z i)
    else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) ?_ measurable_const
    refine ENNReal.measurable_ofReal.comp (Measurable.div ?_
      (measurable_finset_prod' Finset.univ (fun i (p : ℝ × (Fin (l + 1) → ℝ)) => p.2 i)
        fun i _ => (measurable_pi_apply i).comp measurable_snd))
    have hm1 : Measurable (fun p : ℝ × (Fin (l + 1) → ℝ) => 2 * (p.1 / p.1 ^ l)) :=
      measurable_const.mul (measurable_fst.div (measurable_fst.pow_const l))
    have ht_m : Measurable (fun p : ℝ × (Fin (l + 1) → ℝ) => (1 - p.1) / p.1) :=
      (measurable_const.sub measurable_fst).div measurable_fst
    have hm2 : Measurable (fun p : ℝ × (Fin (l + 1) → ℝ) => |TDef (l + 1) p.2 ((1 - p.1) / p.1)|) :=
      measurable_abs_comp (measurable_TDef_comp (l + 1) measurable_snd ht_m)
    exact hm1.mul hm2
  have hpt_y : ∀ y : Fin (l + 1) → ℝ,
      (if ∀ i, 0 < liftDef (l + 1) 1 y i then
        ENNReal.ofReal (|vDef (l + 1) (liftDef (l + 1) 1 y)| / ∏ i : Fin (l + 1), y i)
      else 0) =
      if ∀ i, 0 < y i then F (∑ i, y i) (fun i => y i / ∑ j, y j) else 0 := by
    intro y
    have hiff : (∀ i, 0 < liftDef (l + 1) 1 y i) ↔ (∀ i, 0 < y i) ∧ ∑ i, y i < 1 := by
      constructor
      · intro h
        refine ⟨fun i => by simpa [liftDef, i.isLt] using h i.castSucc, ?_⟩
        have hl := h (Fin.last (l + 1))
        simp only [liftDef, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at hl
        linarith
      · rintro ⟨hy, hsum⟩ i
        by_cases h : i.val < l + 1
        · simpa [liftDef, h] using hy ⟨i.val, h⟩
        · simp only [liftDef, h, ↓reduceDIte]; linarith
    by_cases hy : ∀ i, 0 < y i
    · rw [if_pos hy]
      by_cases hsum : ∑ i, y i < 1
      · rw [if_pos (hiff.mpr ⟨hy, hsum⟩)]
        simp only [F, if_pos hsum]
        congr 1
        set u := ∑ i, y i
        have hu : 0 < u := Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty
        have hu0 : u ≠ 0 := ne_of_gt hu
        have hz_smul : y = u • (fun i => y i / u) := by
          ext i; simp [Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ hu0]
        rw [vDef_eq_two_TDef hk3 heven y]
        have hT : TDef (l + 1) y (1 - u) = u ^ 2 * TDef (l + 1) (fun i => y i / u) ((1 - u) / u) := by
          conv_lhs => rw [hz_smul]
          exact TDef_smul hu _ _
        rw [hT, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (sq_pos_of_pos hu)]
        have hprod : (∏ i : Fin (l + 1), y i / u) = (∏ i : Fin (l + 1), y i) / u ^ (l + 1) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod]
        have hpr_ne : (∏ i : Fin (l + 1), y i) ≠ 0 :=
          ne_of_gt (Finset.prod_pos fun i _ => hy i)
        rw [pow_succ]
        field_simp [hu0, hpr_ne]
        ring
      · rw [if_neg (fun h => hsum (hiff.mp h).2)]
        simp [F, if_neg hsum]
    · rw [if_neg hy, if_neg (fun h => hy (hiff.mp h).1)]
  simp_rw [hpt_y]
  rw [simplex_polar_lintegral F hF_meas]
  have hstep_u : ∀ u ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (u ^ l) *
        (∫⁻ w : Fin l → ℝ, if ∀ i, 0 < liftDef l 1 w i then F u (liftDef l 1 w) else 0) =
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun u =>
        ∫⁻ w : Fin l → ℝ,
          if ∀ i, 0 < liftDef l 1 w i then
            ENNReal.ofReal (2 / ∏ i, liftDef l 1 w i) * ENNReal.ofReal (u * |TDef (l + 1) (liftDef l 1 w) ((1 - u) / u)|)
          else 0) u := by
    intro u hu
    by_cases hu1 : u < 1
    · rw [Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) 1) ⟨hu, hu1⟩]
      have hu0 : 0 < u := hu
      have hmeas_w : Measurable (fun w : Fin l → ℝ =>
          if ∀ i, 0 < liftDef l 1 w i then F u (liftDef l 1 w) else 0) := by
        refine Measurable.ite ?_ (hF_meas.comp (measurable_const.prodMk (measurable_liftDef_fixed l 1))) measurable_const
        have : {w : Fin l → ℝ | ∀ i, 0 < liftDef l 1 w i} = ⋂ i, {w | 0 < liftDef l 1 w i} := by ext w; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          measurableSet_lt measurable_const ((measurable_pi_apply i).comp (measurable_liftDef_fixed l 1))
      rw [← MeasureTheory.lintegral_const_mul _ hmeas_w]
      apply lintegral_congr
      intro w
      split_ifs with hw
      · simp only [F, if_pos hu1]
        rw [← ENNReal.ofReal_mul (pow_nonneg hu0.le l),
            ← ENNReal.ofReal_mul (div_nonneg (by norm_num) (Finset.prod_nonneg fun i _ => (hw i).le))]
        congr 1
        have hpow_ne : u ^ l ≠ 0 := ne_of_gt (pow_pos hu0 l)
        field_simp [hpow_ne]
      · simp
    · rw [Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) 1) (fun h => hu1 h.2)]
      have : ∀ w : Fin l → ℝ, (if ∀ i, 0 < liftDef l 1 w i then F u (liftDef l 1 w) else 0) = 0 := by
        intro w; simp [F, if_neg hu1]
      simp [this]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hstep_u]
  have hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun u hu => hu.1
  rw [MeasureTheory.setLIntegral_indicator measurableSet_Ioo, Set.inter_eq_left.mpr hIoo_sub]
  have hmeas_uw : Measurable (fun p : ℝ × (Fin l → ℝ) =>
      if ∀ i, 0 < liftDef l 1 p.2 i then
        ENNReal.ofReal (2 / ∏ i, liftDef l 1 p.2 i) *
          ENNReal.ofReal (p.1 * |TDef (l + 1) (liftDef l 1 p.2) ((1 - p.1) / p.1)|)
      else 0) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · have : {p : ℝ × (Fin l → ℝ) | ∀ i, 0 < liftDef l 1 p.2 i} =
          ⋂ i, {p | 0 < liftDef l 1 p.2 i} := by ext p; simp
      rw [this]
      exact MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const (((measurable_pi_apply i).comp (measurable_liftDef_fixed l 1)).comp measurable_snd)
    · refine (ENNReal.measurable_ofReal.comp (measurable_const.div
        (measurable_finset_prod' Finset.univ (fun i (p : ℝ × (Fin l → ℝ)) => liftDef l 1 p.2 i)
          fun i _ => ((measurable_pi_apply i).comp (measurable_liftDef_fixed l 1)).comp measurable_snd))).mul ?_
      refine ENNReal.measurable_ofReal.comp (measurable_fst.mul (measurable_abs_comp ?_))
      have hx_m : Measurable (fun p : ℝ × (Fin l → ℝ) => liftDef l 1 p.2) :=
        (measurable_liftDef_fixed l 1).comp measurable_snd
      have ht_m : Measurable (fun p : ℝ × (Fin l → ℝ) => (1 - p.1) / p.1) :=
        (measurable_const.sub measurable_fst).div measurable_fst
      exact measurable_TDef_comp (l + 1) hx_m ht_m
  rw [MeasureTheory.lintegral_lintegral_swap hmeas_uw.aemeasurable]
  have hmeas_outer : Measurable (fun w : Fin l → ℝ =>
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        if ∀ i, 0 < liftDef l 1 w i then
          ENNReal.ofReal (2 / ∏ i, liftDef l 1 w i) *
            ENNReal.ofReal (u * |TDef (l + 1) (liftDef l 1 w) ((1 - u) / u)|)
        else 0) :=
    hmeas_uw.lintegral_prod_left'
  rw [← MeasureTheory.lintegral_const_mul _ hmeas_outer]
  apply lintegral_congr
  intro w
  by_cases hw : ∀ i, 0 < liftDef l 1 w i
  · simp only [if_pos hw]
    have hmeas_u : Measurable (fun u : ℝ => ENNReal.ofReal (u * |TDef (l + 1) (liftDef l 1 w) ((1 - u) / u)|)) := by
      refine ENNReal.measurable_ofReal.comp (measurable_id.mul (measurable_abs_comp ?_))
      have ht_m : Measurable (fun u : ℝ => (1 - u) / u) :=
        (measurable_const.sub measurable_id).div measurable_id
      exact measurable_TDef_comp (l + 1) measurable_const ht_m
    rw [MeasureTheory.lintegral_const_mul _ hmeas_u, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
    have hsum1 : (∑ i : Fin (l + 1), liftDef l 1 w i) = 1 := by
      rw [Fin.sum_univ_castSucc]
      have h1' : (∑ i : Fin l, liftDef l 1 w i.castSucc) = ∑ i, w i := by
        apply Finset.sum_congr rfl; intro i _; simp [liftDef, i.isLt]
      have h2' : liftDef l 1 w (Fin.last l) = 1 - ∑ i, w i := by simp [liftDef]
      rw [h1', h2']; ring
    rw [lintegral_u_to_t hk3 hw hsum1]
    congr 2; ring
  · simp [if_neg hw]

theorem Conjectures.Goldbach.RoughAbsoluteSimplexMajorant : (by
  classical
  exact
    let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
    let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
    let v := fun (k : ℕ) (x : Fin (k+1) → ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1:ℝ)^J.card * (max (1-2*(∑ i ∈ J, x i)) 0)^2
    let T := fun (k : ℕ) (x : Fin k → ℝ) (t : ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin k)).powerset,
        (-1:ℝ)^J.card * (max (t + (∑ i, x i) - 2*(∑ i ∈ J, x i)) 0)^2
    let E := fun (l : ℕ) (δ : ℝ) => mass l 1 (fun x =>
      (∏ i, (x i)^(-δ)) * ∫ t in Set.Ioi (0:ℝ), (T (l+1) x t)^2)
    let Q := fun k : ℕ =>
      let δ : ℝ := 5/(k:ℝ)
      Real.sqrt (32*(31/160)/(3*Real.pi*(k.factorial:ℝ)^2) *
        (Real.pi/(δ * Real.sin (Real.pi*δ/2)))^k)
    let Energy : Prop :=
      ∀ l : ℕ, 6 ≤ l+1 → Even (l+1) →
        let k := l+1
        let δ : ℝ := 5/(k:ℝ)
        (∀ x : Fin k → ℝ, (∀ i, 0 < x i) → (∑ i, x i) = 1 →
          MeasureTheory.IntegrableOn (fun t => (T k x t)^2) (Set.Ioi (0:ℝ))) ∧
        MeasureTheory.Integrable (E l δ) ∧
        (∫ y, E l δ y) = 2/(Real.pi*k.factorial) *
          (Real.pi*(2:ℝ)^δ/(Real.Gamma (1+δ)*Real.sin (Real.pi*δ/2)))^k
    Energy → ∀ k : ℕ, 6 ≤ k → Even k →
      let B := mass k 1 (fun x => |v k x|)
      MeasureTheory.Integrable B ∧ (∫ y, B y) ≤ Q k) := by
  dsimp only
  intro hEnergy k hk heven
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  set δ : ℝ := 5 / ((l + 1 : ℕ) : ℝ)
  have hk3 : 3 ≤ l + 1 := by omega
  have hk_pos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos l)
  have hδ_pos : 0 < δ := by positivity
  have hsin_pos : 0 < Real.sin (Real.pi * δ / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hk6 : (6 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      have hδ_le : δ ≤ 5 / 6 := by
        simp only [δ]; rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
      nlinarith [Real.pi_pos]
  obtain ⟨hT_int, hE_int, hE_val⟩ := hEnergy l hk heven
  let B : (Fin (l + 1) → ℝ) → ℝ := fun y =>
    if ∀ i, 0 < liftDef (l + 1) 1 y i then
      |vDef (l + 1) (liftDef (l + 1) 1 y)| / (((l + 2).factorial : ℝ) * ∏ i, liftDef (l + 1) 1 y i)
    else 0
  have hB_nn : ∀ y, 0 ≤ B y := by
    intro y; simp only [B]
    split_ifs with h
    · exact div_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => (h i).le))
    · rfl
  have hB_meas : Measurable B := by
    refine Measurable.ite ?_ ?_ measurable_const
    · have : {y : Fin (l + 1) → ℝ | ∀ i, 0 < liftDef (l + 1) 1 y i} =
          ⋂ i, {y | 0 < liftDef (l + 1) 1 y i} := by ext y; simp
      rw [this]
      exact MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const ((measurable_pi_apply i).comp (measurable_liftDef_fixed (l + 1) 1))
    · refine Measurable.div ?_ (measurable_const.mul (measurable_finset_prod' Finset.univ
          (fun i y => liftDef (l + 1) 1 y i)
          fun i _ => (measurable_pi_apply i).comp (measurable_liftDef_fixed (l + 1) 1)))
      exact measurable_abs_comp ((measurable_vDef (l + 1)).comp (measurable_liftDef_fixed (l + 1) 1))
  have hB_polar : (∫⁻ y, ENNReal.ofReal (B y)) =
      ∫⁻ w : Fin l → ℝ,
        if ∀ i, 0 < liftDef l 1 w i then
          ENNReal.ofReal (2 / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)) *
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (|TDef (l + 1) (liftDef l 1 w) t| / (1 + t) ^ 3)
        else 0 :=
    lintegral_B_polar hk heven
  -- Step 3: AM-GM / Cauchy-Schwarz in ℝ≥0∞
  set U : ℝ := 2 / (Real.pi * ((l + 1).factorial : ℝ)) *
    (Real.pi * (2 : ℝ) ^ δ / (Real.Gamma (1 + δ) * Real.sin (Real.pi * δ / 2))) ^ (l + 1)
  set W : ℝ := Real.Gamma δ ^ (l + 1) / (24 * ((l + 1).factorial : ℝ)) * (31 / 160 : ℝ)
  have hGamma_pos : 0 < Real.Gamma δ := Real.Gamma_pos_of_pos hδ_pos
  have hGamma1_pos : 0 < Real.Gamma (1 + δ) := Real.Gamma_pos_of_pos (by linarith)
  have hU_pos : 0 < U := by
    have hfac : (0 : ℝ) < ((l + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h2d : (0 : ℝ) < (2 : ℝ) ^ δ := Real.rpow_pos_of_pos (by norm_num) δ
    positivity
  have hW_pos : 0 < W := by
    have hfac : (0 : ℝ) < ((l + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  set c : ℝ := Real.sqrt (W / U)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hW_pos hU_pos)
  have hE_lint : (∫⁻ w : Fin l → ℝ,
      if ∀ i, 0 < liftDef l 1 w i then
        ENNReal.ofReal ((∏ i, (liftDef l 1 w i) ^ (-δ)) / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((TDef (l + 1) (liftDef l 1 w) t) ^ 2)
      else 0) = ENNReal.ofReal U := by
    have hE_nn : ∀ w : Fin l → ℝ, 0 ≤
        (if ∀ i, 0 < liftDef l 1 w i then
          ((∏ i, (liftDef l 1 w i) ^ (-δ)) * ∫ t in Set.Ioi (0 : ℝ), (TDef (l + 1) (liftDef l 1 w) t) ^ 2) /
            (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)
        else 0) := by
      intro w
      split_ifs with hw
      · refine div_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hw i).le _) ?_)
          (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => (hw i).le))
        exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t _ => sq_nonneg _
      · rfl
    have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hE_int (Filter.Eventually.of_forall hE_nn)
    rw [hE_val] at hof
    rw [hof]
    apply lintegral_congr
    intro w
    change (if ∀ i, 0 < liftDef l 1 w i then
        ENNReal.ofReal ((∏ i, (liftDef l 1 w i) ^ (-δ)) / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((TDef (l + 1) (liftDef l 1 w) t) ^ 2)
      else 0) =
      ENNReal.ofReal (if ∀ i, 0 < liftDef l 1 w i then
        ((∏ i, (liftDef l 1 w i) ^ (-δ)) * ∫ t in Set.Ioi (0 : ℝ), (TDef (l + 1) (liftDef l 1 w) t) ^ 2) /
          (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)
      else 0)
    by_cases hw : ∀ i, 0 < liftDef l 1 w i
    · simp only [if_pos hw]
      have hsum1 : (∑ i : Fin (l + 1), liftDef l 1 w i) = 1 := by
        rw [Fin.sum_univ_castSucc]
        have h1' : (∑ i : Fin l, liftDef l 1 w i.castSucc) = ∑ i, w i := by
          apply Finset.sum_congr rfl; intro i _; simp [liftDef, i.isLt]
        have h2' : liftDef l 1 w (Fin.last l) = 1 - ∑ i, w i := by simp [liftDef]
        rw [h1', h2']; ring
      have hTint := hT_int (liftDef l 1 w) hw hsum1
      have hTof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hTint
        (Filter.Eventually.of_forall fun t => sq_nonneg _)
      erw [← hTof]
      rw [← ENNReal.ofReal_mul (div_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hw i).le _)
        (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => (hw i).le)))]
      congr 1
      change (∏ i, (liftDef l 1 w i) ^ (-δ)) / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i) *
          (∫ t in Set.Ioi (0 : ℝ), (TDef (l + 1) (liftDef l 1 w) t) ^ 2) =
        ((∏ i, (liftDef l 1 w i) ^ (-δ)) * ∫ t in Set.Ioi (0 : ℝ), (TDef (l + 1) (liftDef l 1 w) t) ^ 2) /
          (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)
      ring
    · simp [if_neg hw]
  have hW_lint : (∫⁻ w : Fin l → ℝ,
      if ∀ i, 0 < liftDef l 1 w i then
        ENNReal.ofReal ((∏ i, (liftDef l 1 w i) ^ δ) / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)) *
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (1 + t) ^ 6)
      else 0) = ENNReal.ofReal W := by
    simp_rw [lintegral_one_div_one_add_pow6]
    have hpt : ∀ w : Fin l → ℝ,
        (if ∀ i, 0 < liftDef l 1 w i then
          ENNReal.ofReal ((∏ i, (liftDef l 1 w i) ^ δ) / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)) *
          ENNReal.ofReal (31 / 160 : ℝ)
        else 0) =
        ENNReal.ofReal ((31 / 160 : ℝ) / ((l + 1).factorial : ℝ)) *
        (if ∀ i, 0 < liftDef l 1 w i then ENNReal.ofReal (∏ i, (liftDef l 1 w i) ^ (δ - 1)) else 0) := by
      intro w
      by_cases hw : ∀ i, 0 < liftDef l 1 w i
      · simp only [if_pos hw]
        rw [← ENNReal.ofReal_mul (div_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hw i).le _)
            (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => (hw i).le))),
            ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpr : (∏ i : Fin (l + 1), (liftDef l 1 w i) ^ δ) / (∏ i : Fin (l + 1), liftDef l 1 w i) =
            ∏ i : Fin (l + 1), (liftDef l 1 w i) ^ (δ - 1) := by
          rw [← Finset.prod_div_distrib]
          apply Finset.prod_congr rfl
          intro i _
          rw [Real.rpow_sub (hw i), Real.rpow_one]
        rw [← hpr]; ring
      · simp [if_neg hw]
    simp_rw [hpt]
    have hmeas_w : Measurable (fun w : Fin l → ℝ =>
        if ∀ i, 0 < liftDef l 1 w i then ENNReal.ofReal (∏ i, (liftDef l 1 w i) ^ (δ - 1)) else 0) := by
      refine Measurable.ite ?_ ?_ measurable_const
      · have : {w : Fin l → ℝ | ∀ i, 0 < liftDef l 1 w i} = ⋂ i, {w | 0 < liftDef l 1 w i} := by ext w; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          measurableSet_lt measurable_const ((measurable_pi_apply i).comp (measurable_liftDef_fixed l 1))
      · exact ENNReal.measurable_ofReal.comp
          (Finset.measurable_prod _ fun i _ => ((measurable_pi_apply i).comp (measurable_liftDef_fixed l 1)).pow_const _)
    rw [MeasureTheory.lintegral_const_mul _ hmeas_w, dirichlet_simplex_lintegral hδ_pos]
    have h5 : ((l + 1 : ℕ) : ℝ) * δ = 5 := by
      simp only [δ]; exact mul_div_cancel₀ _ (ne_of_gt hk_pos)
    have hG5 : Real.Gamma 5 = 24 := by
      rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [h5, hG5, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [W]; ring
  have hB_le : (∫⁻ y, ENNReal.ofReal (B y)) ≤ ENNReal.ofReal (c * U + c⁻¹ * W) := by
    rw [hB_polar]
    have hpt_w : ∀ w : Fin l → ℝ,
        (if ∀ i, 0 < liftDef l 1 w i then
          ENNReal.ofReal (2 / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)) *
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (|TDef (l + 1) (liftDef l 1 w) t| / (1 + t) ^ 3)
        else 0) ≤
        ENNReal.ofReal c *
          (if ∀ i, 0 < liftDef l 1 w i then
            ENNReal.ofReal ((∏ i, (liftDef l 1 w i) ^ (-δ)) / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)) *
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((TDef (l + 1) (liftDef l 1 w) t) ^ 2)
          else 0) +
        ENNReal.ofReal c⁻¹ *
          (if ∀ i, 0 < liftDef l 1 w i then
            ENNReal.ofReal ((∏ i, (liftDef l 1 w i) ^ δ) / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)) *
            ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (1 + t) ^ 6)
          else 0) := by
      intro w
      by_cases hw : ∀ i, 0 < liftDef l 1 w i
      · simp only [if_pos hw]
        set x := liftDef l 1 w
        set pneg := ∏ i : Fin (l + 1), (x i) ^ (-δ)
        set ppos := ∏ i : Fin (l + 1), (x i) ^ δ
        set den := ((l + 1).factorial : ℝ) * ∏ i : Fin (l + 1), x i
        have hpneg : 0 < pneg := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hw i) _
        have hppos : 0 < ppos := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hw i) _
        have hden : 0 < den := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Finset.prod_pos fun i _ => hw i)
        have hpp : pneg * ppos = 1 := by
          simp only [pneg, ppos, ← Finset.prod_mul_distrib]
          apply Finset.prod_eq_one
          intro i _
          rw [← Real.rpow_add (hw i), neg_add_cancel, Real.rpow_zero]
        have hIoo_le_Ioi : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((TDef (l + 1) x t) ^ 2)) ≤
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((TDef (l + 1) x t) ^ 2) :=
          MeasureTheory.lintegral_mono_set (fun t ht => ht.1)
        have hamgm : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (2 / den) * ENNReal.ofReal (|TDef (l + 1) x t| / (1 + t) ^ 3) ≤
            ENNReal.ofReal c * ENNReal.ofReal (pneg / den) * ENNReal.ofReal ((TDef (l + 1) x t) ^ 2) +
            ENNReal.ofReal c⁻¹ * ENNReal.ofReal (ppos / den) * ENNReal.ofReal (1 / (1 + t) ^ 6) := by
          intro t ht
          have h1t : 0 < 1 + t := by linarith [ht.1]
          rw [← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul hc_pos.le, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          set A := |TDef (l + 1) x t|
          set Bv := 1 / (1 + t) ^ 3
          have hsq : 0 ≤ (Real.sqrt (c * pneg) * A - Real.sqrt (c⁻¹ * ppos) * Bv) ^ 2 := sq_nonneg _
          have hsq1 : (Real.sqrt (c * pneg)) ^ 2 = c * pneg := Real.sq_sqrt (mul_pos hc_pos hpneg).le
          have hsq2 : (Real.sqrt (c⁻¹ * ppos)) ^ 2 = c⁻¹ * ppos := Real.sq_sqrt (mul_pos (inv_pos.mpr hc_pos) hppos).le
          have hprod_sqrt : Real.sqrt (c * pneg) * Real.sqrt (c⁻¹ * ppos) = 1 := by
            rw [← Real.sqrt_mul (mul_pos hc_pos hpneg).le]
            have : (c * pneg) * (c⁻¹ * ppos) = (c * c⁻¹) * (pneg * ppos) := by ring
            rw [this, mul_inv_cancel₀ (ne_of_gt hc_pos), hpp, mul_one, Real.sqrt_one]
          have h2AB : 2 * A * Bv ≤ c * pneg * A ^ 2 + c⁻¹ * ppos * Bv ^ 2 := by
            have h' : (Real.sqrt (c * pneg) * A - Real.sqrt (c⁻¹ * ppos) * Bv) ^ 2 =
                (Real.sqrt (c * pneg)) ^ 2 * A ^ 2 - 2 * (Real.sqrt (c * pneg) * Real.sqrt (c⁻¹ * ppos)) * A * Bv +
                (Real.sqrt (c⁻¹ * ppos)) ^ 2 * Bv ^ 2 := by ring
            rw [h', hsq1, hsq2, hprod_sqrt] at hsq
            linarith
          have hA2 : A ^ 2 = (TDef (l + 1) x t) ^ 2 := sq_abs _
          have hB2 : Bv ^ 2 = 1 / (1 + t) ^ 6 := by simp only [Bv, div_pow, one_pow, ← pow_mul]
          have hdiv := div_le_div_of_nonneg_right h2AB hden.le
          have hlhs' : 2 / den * (|TDef (l + 1) x t| / (1 + t) ^ 3) = (2 * A * Bv) / den := by
            simp only [A, Bv]; ring
          have hrhs' : c * (pneg / den) * (TDef (l + 1) x t) ^ 2 + c⁻¹ * (ppos / den) * (1 / (1 + t) ^ 6) =
              (c * pneg * A ^ 2 + c⁻¹ * ppos * Bv ^ 2) / den := by
            rw [hA2, hB2]; ring
          rw [hlhs', hrhs']
          exact hdiv
        have hmeas_t1 : Measurable (fun t : ℝ => ENNReal.ofReal (|TDef (l + 1) x t| / (1 + t) ^ 3)) :=
          ENNReal.measurable_ofReal.comp ((measurable_abs_comp (measurable_TDef_comp (l + 1) measurable_const measurable_id)).div
            ((measurable_const.add measurable_id).pow_const 3))
        have hmeas_t2 : Measurable (fun t : ℝ => ENNReal.ofReal ((TDef (l + 1) x t) ^ 2)) :=
          ENNReal.measurable_ofReal.comp ((measurable_TDef_comp (l + 1) measurable_const measurable_id).pow_const 2)
        have hmeas_t3 : Measurable (fun t : ℝ => ENNReal.ofReal (1 / (1 + t) ^ 6)) :=
          ENNReal.measurable_ofReal.comp (measurable_const.div ((measurable_const.add measurable_id).pow_const 6))
        calc ENNReal.ofReal (2 / den) * ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (|TDef (l + 1) x t| / (1 + t) ^ 3)
            = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (2 / den) * ENNReal.ofReal (|TDef (l + 1) x t| / (1 + t) ^ 3) :=
              (MeasureTheory.lintegral_const_mul _ hmeas_t1).symm
          _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1,
                (ENNReal.ofReal c * ENNReal.ofReal (pneg / den) * ENNReal.ofReal ((TDef (l + 1) x t) ^ 2) +
                 ENNReal.ofReal c⁻¹ * ENNReal.ofReal (ppos / den) * ENNReal.ofReal (1 / (1 + t) ^ 6)) :=
              MeasureTheory.setLIntegral_mono' measurableSet_Ioo hamgm
          _ = (∫⁻ t in Set.Ioo (0 : ℝ) 1,
                ENNReal.ofReal c * ENNReal.ofReal (pneg / den) * ENNReal.ofReal ((TDef (l + 1) x t) ^ 2)) +
              (∫⁻ t in Set.Ioo (0 : ℝ) 1,
                ENNReal.ofReal c⁻¹ * ENNReal.ofReal (ppos / den) * ENNReal.ofReal (1 / (1 + t) ^ 6)) :=
              MeasureTheory.lintegral_add_left (hmeas_t2.const_mul _) _
          _ = ENNReal.ofReal c * (ENNReal.ofReal (pneg / den) *
                ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((TDef (l + 1) x t) ^ 2)) +
              ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (ppos / den) *
                ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (1 + t) ^ 6)) := by
              rw [MeasureTheory.lintegral_const_mul _ hmeas_t2, MeasureTheory.lintegral_const_mul _ hmeas_t3,
                  mul_assoc, mul_assoc]
          _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (pneg / den) *
                ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((TDef (l + 1) x t) ^ 2)) +
              ENNReal.ofReal c⁻¹ * (ENNReal.ofReal (ppos / den) *
                ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (1 + t) ^ 6)) := by
              gcongr
      · simp [if_neg hw]
    have hmeas_E : Measurable (fun w : Fin l → ℝ =>
        if ∀ i, 0 < liftDef l 1 w i then
          ENNReal.ofReal ((∏ i, (liftDef l 1 w i) ^ (-δ)) / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)) *
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((TDef (l + 1) (liftDef l 1 w) t) ^ 2)
        else 0) := by
      refine Measurable.ite ?_ ?_ measurable_const
      · have : {w : Fin l → ℝ | ∀ i, 0 < liftDef l 1 w i} = ⋂ i, {w | 0 < liftDef l 1 w i} := by ext w; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          measurableSet_lt measurable_const ((measurable_pi_apply i).comp (measurable_liftDef_fixed l 1))
      · refine (ENNReal.measurable_ofReal.comp ((Finset.measurable_prod _ fun i _ =>
            ((measurable_pi_apply i).comp (measurable_liftDef_fixed l 1)).pow_const _).div
          (measurable_const.mul (Finset.measurable_prod _ fun i _ =>
            (measurable_pi_apply i).comp (measurable_liftDef_fixed l 1))))).mul ?_
        have hT2 : Measurable (fun p : (Fin l → ℝ) × ℝ => ENNReal.ofReal ((TDef (l + 1) (liftDef l 1 p.1) p.2) ^ 2)) := by
          have hx_m : Measurable (fun p : (Fin l → ℝ) × ℝ => liftDef l 1 p.1) :=
            (measurable_liftDef_fixed l 1).comp measurable_fst
          exact ENNReal.measurable_ofReal.comp ((measurable_TDef_comp (l + 1) hx_m measurable_snd).pow_const 2)
        exact hT2.lintegral_prod_right'
    have hmeas_W : Measurable (fun w : Fin l → ℝ =>
        if ∀ i, 0 < liftDef l 1 w i then
          ENNReal.ofReal ((∏ i, (liftDef l 1 w i) ^ δ) / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)) *
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (1 + t) ^ 6)
        else 0) := by
      refine Measurable.ite ?_ ?_ measurable_const
      · have : {w : Fin l → ℝ | ∀ i, 0 < liftDef l 1 w i} = ⋂ i, {w | 0 < liftDef l 1 w i} := by ext w; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          measurableSet_lt measurable_const ((measurable_pi_apply i).comp (measurable_liftDef_fixed l 1))
      · refine (ENNReal.measurable_ofReal.comp ((Finset.measurable_prod _ fun i _ =>
            ((measurable_pi_apply i).comp (measurable_liftDef_fixed l 1)).pow_const _).div
          (measurable_const.mul (Finset.measurable_prod _ fun i _ =>
            (measurable_pi_apply i).comp (measurable_liftDef_fixed l 1))))).mul measurable_const
    calc (∫⁻ w : Fin l → ℝ,
          if ∀ i, 0 < liftDef l 1 w i then
            ENNReal.ofReal (2 / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)) *
            ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (|TDef (l + 1) (liftDef l 1 w) t| / (1 + t) ^ 3)
          else 0)
        ≤ ∫⁻ w : Fin l → ℝ,
            (ENNReal.ofReal c *
              (if ∀ i, 0 < liftDef l 1 w i then
                ENNReal.ofReal ((∏ i, (liftDef l 1 w i) ^ (-δ)) / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)) *
                ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((TDef (l + 1) (liftDef l 1 w) t) ^ 2)
              else 0) +
            ENNReal.ofReal c⁻¹ *
              (if ∀ i, 0 < liftDef l 1 w i then
                ENNReal.ofReal ((∏ i, (liftDef l 1 w i) ^ δ) / (((l + 1).factorial : ℝ) * ∏ i, liftDef l 1 w i)) *
                ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / (1 + t) ^ 6)
              else 0)) := MeasureTheory.lintegral_mono hpt_w
      _ = ENNReal.ofReal c * ENNReal.ofReal U + ENNReal.ofReal c⁻¹ * ENNReal.ofReal W := by
          rw [MeasureTheory.lintegral_add_left (hmeas_E.const_mul _),
              MeasureTheory.lintegral_const_mul _ hmeas_E,
              MeasureTheory.lintegral_const_mul _ hmeas_W, hE_lint, hW_lint]
      _ = ENNReal.ofReal (c * U + c⁻¹ * W) := by
          rw [← ENNReal.ofReal_mul hc_pos.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
              ← ENNReal.ofReal_add (mul_pos hc_pos hU_pos).le (mul_pos (inv_pos.mpr hc_pos) hW_pos).le]
  -- Step 4: Identify c * U + c⁻¹ * W = Q (l + 1)
  have hQ_eq : c * U + c⁻¹ * W =
      Real.sqrt (32 * (31 / 160) / (3 * Real.pi * ((l + 1).factorial : ℝ) ^ 2) *
        (Real.pi / (δ * Real.sin (Real.pi * δ / 2))) ^ (l + 1)) := by
    have h4UW : 4 * U * W =
        32 * (31 / 160) / (3 * Real.pi * ((l + 1).factorial : ℝ) ^ 2) *
          (Real.pi / (δ * Real.sin (Real.pi * δ / 2))) ^ (l + 1) := by
      simp only [U, W]
      have hG1 : Real.Gamma (1 + δ) = δ * Real.Gamma δ := by
        rw [add_comm, Real.Gamma_add_one (ne_of_gt hδ_pos)]
      have h2pow : ((2 : ℝ) ^ δ) ^ (l + 1) = 32 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h5 : δ * ((l + 1 : ℕ) : ℝ) = 5 := by
          simp only [δ]; exact div_mul_cancel₀ _ (ne_of_gt hk_pos)
        rw [h5, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      have hpow_comb : (Real.pi * (2 : ℝ) ^ δ / (Real.Gamma (1 + δ) * Real.sin (Real.pi * δ / 2))) ^ (l + 1) *
          Real.Gamma δ ^ (l + 1) =
          32 * (Real.pi / (δ * Real.sin (Real.pi * δ / 2))) ^ (l + 1) := by
        rw [← mul_pow, hG1]
        have hstep : Real.pi * (2 : ℝ) ^ δ / (δ * Real.Gamma δ * Real.sin (Real.pi * δ / 2)) * Real.Gamma δ =
            (2 : ℝ) ^ δ * (Real.pi / (δ * Real.sin (Real.pi * δ / 2))) := by
          have hGne : Real.Gamma δ ≠ 0 := ne_of_gt hGamma_pos
          have hδne : δ ≠ 0 := ne_of_gt hδ_pos
          have hsne : Real.sin (Real.pi * δ / 2) ≠ 0 := ne_of_gt hsin_pos
          field_simp [hGne, hδne, hsne]
        rw [hstep, mul_pow, h2pow]
      have hrearr :
          4 * (2 / (Real.pi * ((l + 1).factorial : ℝ)) *
            (Real.pi * (2 : ℝ) ^ δ / (Real.Gamma (1 + δ) * Real.sin (Real.pi * δ / 2))) ^ (l + 1)) *
          (Real.Gamma δ ^ (l + 1) / (24 * ((l + 1).factorial : ℝ)) * (31 / 160)) =
          4 * 2 * (31 / 160) / (24 * Real.pi * ((l + 1).factorial : ℝ) ^ 2) *
            ((Real.pi * (2 : ℝ) ^ δ / (Real.Gamma (1 + δ) * Real.sin (Real.pi * δ / 2))) ^ (l + 1) *
              Real.Gamma δ ^ (l + 1)) := by ring
      rw [hrearr, hpow_comb]
      ring
    rw [← h4UW]
    have hlhs_pos : 0 ≤ c * U + c⁻¹ * W := by positivity
    rw [← Real.sqrt_sq hlhs_pos]
    congr 1
    have hc2 : c ^ 2 = W / U := Real.sq_sqrt (div_pos hW_pos hU_pos).le
    have hU0 : U ≠ 0 := ne_of_gt hU_pos
    have hc0 : c ≠ 0 := ne_of_gt hc_pos
    have hexp : (c * U + c⁻¹ * W) ^ 2 = c ^ 2 * U ^ 2 + 2 * U * W + (c ^ 2)⁻¹ * W ^ 2 := by
      field_simp [hc0]; ring
    rw [hexp, hc2]
    have hW0 : W ≠ 0 := ne_of_gt hW_pos
    field_simp [hU0, hW0]
    ring
  rw [hQ_eq] at hB_le
  have hB_int : MeasureTheory.Integrable B := by
    refine ⟨hB_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hB_nn)]
    exact lt_of_le_of_lt hB_le ENNReal.ofReal_lt_top
  refine ⟨hB_int, ?_⟩
  change (∫ y, B y) ≤ _
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hB_nn) hB_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hB_le
