import Conjectures.Goldbach.DswCubic.Prop33Bridge
import Mathlib.Tactic

open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.ExactIdentities
open Conjectures.Goldbach.DswCubic.ModelDecay
open Conjectures.Goldbach.DswCubic.Prop33Bridge
open OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound

namespace Conjectures.Goldbach.DswCubic.MinPrimeLandreau

noncomputable section

/-! ## Section 1: Landreau Joint Divisor Moment (`4^{ω(F) + ω(G)}`) -/

private theorem list_le_sum_mul {a b : List ℕ} (h : ∀ x ∈ a, ∀ y ∈ b, x ≤ y) :
    b.length * a.sum ≤ a.length * b.sum := by
  induction b with
  | nil => simp
  | cons y bs ih =>
    have h1 : a.sum ≤ a.length * y := by
      have := List.sum_le_length_nsmul a y fun x hx => h x hx y (List.mem_cons_self ..)
      simpa [smul_eq_mul] using this
    have h2 := ih fun x hx z hz => h x hx z (List.mem_cons_of_mem _ hz)
    simp only [List.length_cons, List.sum_cons]
    nlinarith

private theorem sorted_take_sum_le {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ l.length) :
    l.length * (l.take k).sum ≤ k * l.sum := by
  have happ : l.take k ++ l.drop k = l := List.take_append_drop k l
  have hp : (l.take k ++ l.drop k).Pairwise (· ≤ ·) := happ.symm ▸ hs
  have hcross : ∀ x ∈ l.take k, ∀ y ∈ l.drop k, x ≤ y := (List.pairwise_append.mp hp).2.2
  have hmul := list_le_sum_mul hcross
  have hlen : (l.take k).length = k := List.length_take_of_le hk
  have hlen_add : (l.take k).length + (l.drop k).length = l.length := by
    rw [← List.length_append, happ]
  have hsum_add : (l.take k).sum + (l.drop k).sum = l.sum := by
    rw [← List.sum_append, happ]
  rw [hlen] at hmul hlen_add
  calc
    l.length * (l.take k).sum = (k + (l.drop k).length) * (l.take k).sum := by rw [hlen_add]
    _ = k * (l.take k).sum + (l.drop k).length * (l.take k).sum := by ring
    _ ≤ k * (l.take k).sum + k * (l.drop k).sum := Nat.add_le_add_left hmul _
    _ = k * ((l.take k).sum + (l.drop k).sum) := by ring
    _ = k * l.sum := by rw [hsum_add]

private theorem four_pow_le_sixteen_mul_23_pow (r : ℕ) :
    4 ^ r ≤ 16 * 23 ^ (4 * r / 9) := by
  set k := 4 * r / 9
  have hk : 4 * r ≤ 9 * k + 8 := by omega
  have hpow4 : (4 ^ r) ^ 4 ≤ (16 * 23 ^ k) ^ 4 := by
    calc
      (4 ^ r) ^ 4 = 4 ^ (4 * r) := by rw [← pow_mul, mul_comm]
      _ ≤ 4 ^ (9 * k + 8) := Nat.pow_le_pow_right (by decide : 0 < 4) hk
      _ = 4 ^ 8 * (4 ^ 9) ^ k := by rw [pow_add, mul_comm, pow_mul]
      _ ≤ 16 ^ 4 * (23 ^ 4) ^ k :=
        Nat.mul_le_mul (by decide : 4 ^ 8 ≤ 16 ^ 4)
          (Nat.pow_le_pow_left (by decide : 4 ^ 9 ≤ 23 ^ 4) k)
      _ = (16 * 23 ^ k) ^ 4 := by rw [mul_pow, ← pow_mul, mul_comm 4 k, pow_mul]
  by_contra hlt
  push Not at hlt
  exact absurd hpow4 (not_le.mpr (Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0)))

/-- Every monic squarefree polynomial `X` of degree `n` has a monic squarefree divisor `D ∣ X`
with `9 * D.natDegree ≤ 4 * n` and `4^(ω(X)) ≤ 16 * 23^(ω(D))`. -/
theorem exists_small_divisor_four_pow {K : Type} [Field K] {n : ℕ} {X : K[X]}
    (hXm : X.Monic) (hXsq : Squarefree X) (hXd : X.natDegree = n) :
    ∃ D : K[X], D.Monic ∧ Squarefree D ∧ D ∣ X ∧
      9 * D.natDegree ≤ 4 * n ∧
      (4 : ℝ) ^ (normalizedFactors X).card ≤ 16 * (23 : ℝ) ^ (normalizedFactors D).card := by
  let leDeg : K[X] → K[X] → Bool := fun P Q => decide (P.natDegree ≤ Q.natDegree)
  let L : List K[X] := (normalizedFactors X).toList.mergeSort leDeg
  have hperm : L.Perm (normalizedFactors X).toList := List.mergeSort_perm _ _
  have hlen : L.length = (normalizedFactors X).card := by
    rw [hperm.length_eq, Multiset.length_toList]
  have hmem_L : ∀ P ∈ L, P.Monic ∧ Irreducible P := fun P hP => by
    have hm : P ∈ normalizedFactors X := Multiset.mem_toList.mp (hperm.subset hP)
    have hnf := (Polynomial.mem_normalizedFactors_iff hXm.ne_zero).mp hm
    exact ⟨hnf.2.1, hnf.1⟩
  have hnodup_L : L.Nodup :=
    hperm.nodup_iff.mpr (Multiset.coe_nodup.mp (by
      rw [Multiset.coe_toList]
      exact (squarefree_iff_nodup_normalizedFactors hXm.ne_zero).mp hXsq))
  have hpair_L : L.Pairwise (fun P Q => P.natDegree ≤ Q.natDegree) := by
    have hp := List.pairwise_mergeSort (le := leDeg)
      (fun a b c hab hbc => by
        simp only [leDeg, decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by
        simp only [leDeg, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      (normalizedFactors X).toList
    exact hp.imp fun h => by simpa only [leDeg, decide_eq_true_eq] using h
  have hprod_L : L.prod = X := by
    have h1 : (L : Multiset K[X]) = normalizedFactors X := by
      rw [← Multiset.coe_toList (normalizedFactors X)]
      exact Quotient.sound hperm
    rw [← Multiset.prod_coe, h1, prod_normalizedFactors_eq hXm.ne_zero, hXm.normalize_eq_self]
  have hmonic_list : ∀ (l : List K[X]), (∀ P ∈ l, P.Monic) → l.prod.Monic := fun l hl => by
    induction l with
    | nil => exact Polynomial.monic_one
    | cons P ps ih =>
      exact (hl P (List.mem_cons_self ..)).mul (ih fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ))
  let k : ℕ := 4 * L.length / 9
  have hk_le : k ≤ L.length := by dsimp only [k]; omega
  let D : K[X] := (L.take k).prod
  have hmem_take : ∀ P ∈ L.take k, P.Monic ∧ Irreducible P := fun P hP =>
    hmem_L P (List.mem_of_mem_take hP)
  have hDm : D.Monic := hmonic_list _ (fun P hP => (hmem_take P hP).1)
  have hD_dvd : D ∣ X := by
    refine ⟨(L.drop k).prod, ?_⟩
    rw [← List.prod_append, List.take_append_drop, hprod_L]
  have hDsq : Squarefree D := hXsq.squarefree_of_dvd hD_dvd
  have hD_nf : normalizedFactors D = (L.take k : Multiset K[X]) := by
    change normalizedFactors (L.take k : Multiset K[X]).prod = _
    rw [normalizedFactors_prod_eq _ fun P hP => (hmem_take P (Multiset.mem_coe.mp hP)).2]
    calc
      (L.take k : Multiset K[X]).map normalize = (L.take k : Multiset K[X]).map id :=
        Multiset.map_congr rfl fun P hP => (hmem_take P (Multiset.mem_coe.mp hP)).1.normalize_eq_self
      _ = (L.take k : Multiset K[X]) := Multiset.map_id _
  have hD_card : (normalizedFactors D).card = k := by
    rw [hD_nf, Multiset.coe_card, List.length_take_of_le hk_le]
  have hdeg_list : ∀ (l : List K[X]), (∀ P ∈ l, P.Monic) →
      l.prod.natDegree = (l.map Polynomial.natDegree).sum := fun l hl => by
    induction l with
    | nil => simp
    | cons P ps ih =>
      have hPm := hl P (List.mem_cons_self ..)
      have hpsm : ps.prod.Monic := hmonic_list _ (fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ))
      rw [List.prod_cons, hPm.natDegree_mul hpsm, List.map_cons, List.sum_cons, ih (fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ))]
  have hD_deg : D.natDegree = ((L.map Polynomial.natDegree).take k).sum := by
    rw [hdeg_list (L.take k) (fun P hP => (hmem_take P hP).1), ← List.map_take]
  have hL_deg : (L.map Polynomial.natDegree).sum = n := by
    rw [← hdeg_list L (fun P hP => (hmem_L P hP).1), hprod_L, hXd]
  have h9D : 9 * D.natDegree ≤ 4 * n := by
    by_cases hL0 : L.length = 0
    · have hD1 : D = 1 := by
        dsimp only [D, k]; rw [hL0]; simp
      rw [hD1, Polynomial.natDegree_one]; omega
    · have hpair_deg : (L.map Polynomial.natDegree).Pairwise (· ≤ ·) :=
        List.pairwise_map.mpr hpair_L
      have htake := sorted_take_sum_le hpair_deg (k := k) (by rw [List.length_map]; exact hk_le)
      rw [List.length_map, hL_deg, ← hD_deg] at htake
      have h9k : 9 * k ≤ 4 * L.length := by dsimp only [k]; omega
      have hmul : L.length * (9 * D.natDegree) ≤ L.length * (4 * n) := by
        calc
          L.length * (9 * D.natDegree) = 9 * (L.length * D.natDegree) := by ring
          _ ≤ 9 * (k * n) := Nat.mul_le_mul_left 9 htake
          _ = (9 * k) * n := by ring
          _ ≤ (4 * L.length) * n := Nat.mul_le_mul_right n h9k
          _ = L.length * (4 * n) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero hL0)
  refine ⟨D, hDm, hDsq, hD_dvd, h9D, ?_⟩
  rw [← hlen, hD_card]
  exact_mod_cast four_pow_le_sixteen_mul_23_pow L.length

private theorem sum_inv_Icc_le_log {y n : ℕ} (hy : 1 ≤ y) (hyn : y ≤ n) :
    ∑ d ∈ Finset.Icc (y + 1) n, (1 / (d : ℝ)) ≤ Real.log (n : ℝ) - Real.log (y : ℝ) := by
  induction n, hyn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Finset.Icc (y + 1) (m + 1) = insert (m + 1) (Finset.Icc (y + 1) m) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc (y + 1) m := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hm1 : 1 ≤ m := le_trans hy hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hexp := Real.add_one_le_exp (-(1 / ((m + 1 : ℕ) : ℝ)))
      have hrat : -(1 / ((m + 1 : ℕ) : ℝ)) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm1_pos.ne']; ring
      rw [hrat] at hexp
      have hlog := Real.log_le_log (by positivity) hexp
      rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_exp] at hlog
      linarith
    linarith

/-- Euler-product bound on the `23^{ω(D)} / q^{deg D}` sum over squarefree `y`-rough monic polynomials. -/
theorem sum_23_pow_div_q_le (K : Type) [Field K] [Fintype K] [CharP K 3]
    {y n : ℕ} (hy : 1 ≤ y) (hyn : y ≤ n) (h : K[X]) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 K 3 (by decide)
    ∑ D ∈ (Finset.range (n + 1)).biUnion (fun d => Slice.marks y d h),
      (23 : ℝ) ^ (normalizedFactors D).card / (Fintype.card K : ℝ) ^ D.natDegree ≤
      ((n : ℝ) / (y : ℝ)) ^ (23 : ℕ) := by
  let _ : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 K 3 (by decide)
  let q : ℝ := (Fintype.card K : ℝ)
  have hq3_nat : 3 ≤ Fintype.card K := char3_two_lt_card K
  have hqpos : 0 < q := by dsimp only [q]; exact_mod_cast (show 0 < Fintype.card K by omega)
  let S_big : Finset K[X] :=
    (Finset.Icc (y + 1) n).biUnion fun d => DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d
  let M_all : Finset K[X] := (Finset.range (n + 1)).biUnion fun d => Slice.marks y d h
  -- Map `D ∈ M_all` injectively into `S_big.powerset` via `D ↦ (normalizedFactors D).toFinset`!
  have hmaps : ∀ D ∈ M_all, (normalizedFactors D).toFinset ∈ S_big.powerset := by
    intro D hD
    obtain ⟨d, hd_r, hD_m⟩ := Finset.mem_biUnion.mp hD
    have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd_r)
    have hDm := Slice.marks_monic hD_m
    have hDr := Slice.marks_rough hD_m
    rw [Finset.mem_powerset]
    intro P hP
    have hPnf := (Polynomial.mem_normalizedFactors_iff hDm.1.ne_zero).mp (Multiset.mem_toFinset.mp hP)
    have hPgt : y < P.natDegree := by
      by_contra hle
      exact hDr P (OddGoldbach.mem_primeSet.mpr ⟨hPnf.2.1, hPnf.1, by omega⟩) hPnf.2.2
    have hPle : P.natDegree ≤ n := (Polynomial.natDegree_le_of_dvd hPnf.2.2 hDm.1.ne_zero).trans (by rw [hDm.2]; omega)
    exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨by omega, hPle⟩,
      DswCubicOT.DoubleEmptyUnsharedPrime.mem_primesAtDegree_iff.mpr ⟨hPnf.2.1, rfl, hPnf.1⟩⟩
  have hinj : Set.InjOn (fun D : K[X] => (normalizedFactors D).toFinset) (M_all : Set K[X]) := by
    intro D₁ hD₁ D₂ hD₂ heq
    obtain ⟨_, _, hD1m⟩ := Finset.mem_biUnion.mp hD₁
    obtain ⟨_, _, hD2m⟩ := Finset.mem_biUnion.mp hD₂
    have h1m := Slice.marks_monic hD1m
    have h2m := Slice.marks_monic hD2m
    have h1nd := (OddGoldbach.Pattern.Degree.mem_modelSet.mp (Finset.mem_filter.mp hD1m).1).2.2.2
    have h2nd := (OddGoldbach.Pattern.Degree.mem_modelSet.mp (Finset.mem_filter.mp hD2m).1).2.2.2
    have hnf_eq : normalizedFactors D₁ = normalizedFactors D₂ := by
      have h1 : (normalizedFactors D₁).dedup = (normalizedFactors D₂).dedup :=
        congrArg Finset.val heq
      rwa [Multiset.dedup_eq_self.mpr h1nd, Multiset.dedup_eq_self.mpr h2nd] at h1
    rw [← h1m.1.normalize_eq_self, ← h2m.1.normalize_eq_self,
      ← prod_normalizedFactors_eq h1m.1.ne_zero, ← prod_normalizedFactors_eq h2m.1.ne_zero, hnf_eq]
  have hterm_eq : ∀ D ∈ M_all,
      (23 : ℝ) ^ (normalizedFactors D).card / q ^ D.natDegree =
        ∏ P ∈ (normalizedFactors D).toFinset, ((23 : ℝ) / q ^ P.natDegree) := by
    intro D hD
    obtain ⟨_, _, hDm⟩ := Finset.mem_biUnion.mp hD
    have h1m := Slice.marks_monic hDm
    have h1nd := (OddGoldbach.Pattern.Degree.mem_modelSet.mp (Finset.mem_filter.mp hDm).1).2.2.2
    have hcard : (normalizedFactors D).card = (normalizedFactors D).toFinset.card := by
      rw [Finset.card_def, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr h1nd]
    have hdeg : D.natDegree = ∑ P ∈ (normalizedFactors D).toFinset, P.natDegree := by
      have hprod : (∏ P ∈ (normalizedFactors D).toFinset, P) = D := by
        rw [show (∏ P ∈ (normalizedFactors D).toFinset, P) = (normalizedFactors D).toFinset.val.prod
          by simp [Finset.prod_val], Multiset.toFinset_val, Multiset.dedup_eq_self.mpr h1nd,
          prod_normalizedFactors_eq h1m.1.ne_zero, h1m.1.normalize_eq_self]
      conv_lhs => rw [← hprod]
      exact Polynomial.natDegree_prod_of_monic _ (fun P => P) fun P hP =>
        ((Polynomial.mem_normalizedFactors_iff h1m.1.ne_zero).mp (Multiset.mem_toFinset.mp hP)).2.1
    rw [hcard, hdeg, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  have hsum_le_prod :
      (∑ D ∈ M_all, (23 : ℝ) ^ (normalizedFactors D).card / q ^ D.natDegree) ≤
        ∏ P ∈ S_big, (1 + (23 : ℝ) / q ^ P.natDegree) := by
    calc
      ∑ D ∈ M_all, (23 : ℝ) ^ (normalizedFactors D).card / q ^ D.natDegree
        = ∑ D ∈ M_all, ∏ P ∈ (normalizedFactors D).toFinset, ((23 : ℝ) / q ^ P.natDegree) :=
            Finset.sum_congr rfl hterm_eq
      _ = ∑ T ∈ M_all.image (fun D => (normalizedFactors D).toFinset),
            ∏ P ∈ T, ((23 : ℝ) / q ^ P.natDegree) :=
            (Finset.sum_image (f := fun T => ∏ P ∈ T, ((23 : ℝ) / q ^ P.natDegree))
              fun x hx y hy hxy => hinj hx hy hxy).symm
      _ ≤ ∑ T ∈ S_big.powerset, ∏ P ∈ T, ((23 : ℝ) / q ^ P.natDegree) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun T hT => by obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hT; exact hmaps D hD)
              (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      _ = ∏ P ∈ S_big, (1 + (23 : ℝ) / q ^ P.natDegree) := by
            rw [Finset.prod_one_add]
  have hprod_le_exp :
      (∏ P ∈ S_big, (1 + (23 : ℝ) / q ^ P.natDegree)) ≤
        Real.exp (∑ P ∈ S_big, (23 : ℝ) / q ^ P.natDegree) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_
    linarith [Real.add_one_le_exp ((23 : ℝ) / q ^ P.natDegree)]
  have hsum_Sbig :
      (∑ P ∈ S_big, (23 : ℝ) / q ^ P.natDegree) ≤ 23 * (Real.log (n : ℝ) - Real.log (y : ℝ)) := by
    have hdisj : (Finset.Icc (y + 1) n : Set ℕ).PairwiseDisjoint
        (fun d => DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d) := by
      intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro P hP1 hP2
      have h1 := (DswCubicOT.DoubleEmptyUnsharedPrime.mem_primesAtDegree_iff.mp hP1).2.1
      have h2 := (DswCubicOT.DoubleEmptyUnsharedPrime.mem_primesAtDegree_iff.mp hP2).2.1
      exact hne (h1.symm.trans h2)
    have hbi : ∑ P ∈ S_big, (23 : ℝ) / q ^ P.natDegree =
        ∑ d ∈ Finset.Icc (y + 1) n,
          ∑ P ∈ DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d, (23 : ℝ) / q ^ P.natDegree :=
      Finset.sum_biUnion hdisj
    rw [hbi]
    have hdeg_bd : ∀ d ∈ Finset.Icc (y + 1) n,
        (∑ P ∈ DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d, (23 : ℝ) / q ^ P.natDegree) ≤
          23 * (1 / (d : ℝ)) := by
      intro d hd
      have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
      have hconst : ∑ P ∈ DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d, (23 : ℝ) / q ^ P.natDegree =
          ((DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d).card : ℝ) * ((23 : ℝ) / q ^ d) := by
        calc
          ∑ P ∈ DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d, (23 : ℝ) / q ^ P.natDegree
            = ∑ _P ∈ DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d, (23 : ℝ) / q ^ d :=
                Finset.sum_congr rfl fun P hP => by
                  rw [(DswCubicOT.DoubleEmptyUnsharedPrime.mem_primesAtDegree_iff.mp hP).2.1]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      have hmass := DswCubicOT.DoubleEmptyBoundedRoughCRT.primeDegreeMass_le (F := K) d hd1
      have hmassR : ((DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d).card : ℝ) * (d : ℝ) ≤ q ^ d := by
        dsimp only [q]; exact_mod_cast hmass
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hcard_le : ((DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d).card : ℝ) ≤ q ^ d / (d : ℝ) :=
        (le_div_iff₀ hd_pos).mpr hmassR
      calc
        ((DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := K) d).card : ℝ) * ((23 : ℝ) / q ^ d)
          ≤ (q ^ d / (d : ℝ)) * ((23 : ℝ) / q ^ d) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 23 * (1 / (d : ℝ)) := by field_simp [hqpos.ne', hd_pos.ne']
    calc
      ∑ d ∈ Finset.Icc (y + 1) n, _
        ≤ ∑ d ∈ Finset.Icc (y + 1) n, 23 * (1 / (d : ℝ)) := Finset.sum_le_sum hdeg_bd
      _ = 23 * ∑ d ∈ Finset.Icc (y + 1) n, (1 / (d : ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ 23 * (Real.log (n : ℝ) - Real.log (y : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log hy hyn) (by norm_num)
  have hexp_eq : Real.exp (23 * (Real.log (n : ℝ) - Real.log (y : ℝ))) = ((n : ℝ) / (y : ℝ)) ^ (23 : ℕ) := by
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [← Real.log_div hn_pos.ne' hy_pos.ne', show (23 : ℝ) * Real.log ((n : ℝ) / (y : ℝ)) =
      ((23 : ℕ) : ℝ) * Real.log ((n : ℝ) / (y : ℝ)) by norm_num, Real.exp_nat_mul,
      Real.exp_log (by positivity)]
  exact (hsum_le_prod.trans hprod_le_exp).trans
    ((Real.exp_le_exp.mpr hsum_Sbig).trans_eq hexp_eq)

set_option maxHeartbeats 800000 in
/-- **Landreau Joint Divisor Moment (`4^{ω(F) + ω(G)}`)** over `y`-rough squarefree pairs. -/
theorem landreau_four_pow_bound (K : Type) [Field K] [Fintype K] [CharP K 3]
    {n y : ℕ} (hy : 1 ≤ y) (hyn : y ≤ n) (hsmall_y : 3 + 8 * y ≤ n / 9)
    {slope : Kˣ} {h : K[X]} (hh : h ∈ admissibleShift K n slope) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 K 3 (by decide)
    (∑ A : DswCubicOT.M K n,
      let X : K[X] := A.1
      let Y := DswCubicOT.affine K slope h X
      if X ∈ DswCubicOT.Rough K n y ∧ Y ∈ DswCubicOT.Rough K n y ∧ Squarefree (X * Y) then
        (4 : ℝ) ^ (normalizedFactors X).card * (4 : ℝ) ^ (normalizedFactors Y).card
      else 0) ≤
    256 * (1 + rate 2 0) * (Fintype.card K : ℝ) ^ n * roughDensity K y h * ((n : ℝ) / (y : ℝ)) ^ (46 : ℕ) := by
  let _ : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 K 3 (by decide)
  let q : ℝ := (Fintype.card K : ℝ)
  have hq3_nat : 3 ≤ Fintype.card K := char3_two_lt_card K
  have hqpos : 0 < q := by dsimp only [q]; exact_mod_cast (show 0 < Fintype.card K by omega)
  have hdens_nn : 0 ≤ roughDensity K y h := by
    have heq : OddGoldbach.avoid y h = roughDensity K y h := by
      unfold OddGoldbach.avoid roughDensity
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext P; simp only [OddGoldbach.mem_primeSet, DswCubicOT.AsymmetricRough.mem_smallPrimes]
    rw [← heq]; exact (OddGoldbach.avoid_positive y h).le
  have hrate_nn : 0 ≤ 1 + rate 2 0 := by linarith [(positive_rate 0).le]
  let Marks : Finset K[X] := (Finset.range (4 * n / 9 + 1)).biUnion fun d => Slice.marks y d h
  let Good := (Finset.univ : Finset (DswCubicOT.M K n)).filter fun A =>
    A.1 ∈ DswCubicOT.Rough K n y ∧ DswCubicOT.affine K slope h A.1 ∈ DswCubicOT.Rough K n y ∧
      Squarefree (A.1 * DswCubicOT.affine K slope h A.1)
  have hrough_iff : ∀ f : K[X], (∀ P ∈ smallPrimes (F := K) y, ¬ P ∣ f) ↔ OddGoldbach.rough y f := fun f => by
    unfold OddGoldbach.rough
    constructor
    · intro hf P hP; exact hf P (mem_smallPrimes.mpr (by have := OddGoldbach.mem_primeSet.mp hP; exact ⟨this.1, this.2.1, this.2.2⟩))
    · intro hf P hP; exact hf P (OddGoldbach.mem_primeSet.mpr (by have := mem_smallPrimes.mp hP; exact ⟨this.1, this.2.1, this.2.2⟩))
  -- For each `A ∈ Good`, choose small divisors `(D, E) ∈ Marks × Marks` with `D ∣ X`, `E ∣ Y`.
  have hpick : ∀ A ∈ Good, ∃ D ∈ Marks, ∃ E ∈ Marks,
      D ∣ A.1 ∧ E ∣ DswCubicOT.affine K slope h A.1 ∧ IsCoprime D E ∧
      (4 : ℝ) ^ (normalizedFactors A.1).card * (4 : ℝ) ^ (normalizedFactors (DswCubicOT.affine K slope h A.1)).card ≤
        256 * (23 : ℝ) ^ (normalizedFactors D).card * (23 : ℝ) ^ (normalizedFactors E).card := by
    intro A hA
    obtain ⟨hXr, hYr, hsq⟩ := (Finset.mem_filter.mp hA).2
    have hXsq : Squarefree A.1 := hsq.squarefree_of_dvd (dvd_mul_right _ _)
    have hYsq : Squarefree (DswCubicOT.affine K slope h A.1) := hsq.squarefree_of_dvd (dvd_mul_left _ _)
    have hYm := (DswCubicOT.affine_mem_M_iff K hh).mpr A.2
    obtain ⟨D, hDm, hDsq, hDX, h9D, h4X⟩ := exists_small_divisor_four_pow A.2.1 hXsq A.2.2
    obtain ⟨E, hEm, hEsq, hEY, h9E, h4Y⟩ := exists_small_divisor_four_pow hYm.1 hYsq hYm.2
    have hcopXY : IsCoprime A.1 (DswCubicOT.affine K slope h A.1) :=
      isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hsq).1
    have hcopDE : IsCoprime D E := by
      obtain ⟨u₁, u₂, hu⟩ := hcopXY
      obtain ⟨q₁, hq₁⟩ := hDX
      obtain ⟨q₂, hq₂⟩ := hEY
      exact ⟨u₁ * q₁, u₂ * q₂, by rw [hq₂, hq₁] at hu; linear_combination hu⟩
    have hcopDh : IsCoprime D h := by
      obtain ⟨u₁, u₂, hu⟩ := hcopXY
      obtain ⟨q₁, hq₁⟩ := hDX
      exact ⟨(u₁ + u₂ * C (slope : K)) * q₁, u₂, by
        have : u₁ * A.1 + u₂ * (C (slope : K) * A.1 + h) = 1 := hu
        rw [hq₁] at this; linear_combination this⟩
    have hcopEh : IsCoprime E h := by
      obtain ⟨u₁, u₂, hu⟩ := hcopXY
      obtain ⟨q₂, hq₂⟩ := hEY
      refine ⟨(u₂ + u₁ * C ((slope⁻¹ : Kˣ) : K)) * q₂, -u₁ * C ((slope⁻¹ : Kˣ) : K), ?_⟩
      have hs : C ((slope⁻¹ : Kˣ) : K) * C (slope : K) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      have h1 : u₁ * A.1 + u₂ * (C (slope : K) * A.1 + h) = 1 := hu
      have h2 : E * q₂ = C (slope : K) * A.1 + h := hq₂.symm
      calc
        (u₂ + u₁ * C ((slope⁻¹ : Kˣ) : K)) * q₂ * E + (-u₁ * C ((slope⁻¹ : Kˣ) : K)) * h
          = (u₂ + u₁ * C ((slope⁻¹ : Kˣ) : K)) * (E * q₂) + (-u₁ * C ((slope⁻¹ : Kˣ) : K)) * h := by ring
        _ = (u₂ + u₁ * C ((slope⁻¹ : Kˣ) : K)) * (C (slope : K) * A.1 + h) + (-u₁ * C ((slope⁻¹ : Kˣ) : K)) * h := by rw [h2]
        _ = u₂ * (C (slope : K) * A.1 + h) + u₁ * ((C ((slope⁻¹ : Kˣ) : K) * C (slope : K)) * A.1) := by ring
        _ = u₁ * A.1 + u₂ * (C (slope : K) * A.1 + h) := by rw [hs, one_mul]; ring
        _ = 1 := h1
    have hDrough : OddGoldbach.rough y D :=
      (hrough_iff _).mp fun P hP hPD =>
        not_lt.mpr (mem_smallPrimes.mp hP).2.2
          (hXr.2.2 P ⟨(mem_smallPrimes.mp hP).1, (mem_smallPrimes.mp hP).2.1⟩ (hPD.trans hDX))
    have hErough : OddGoldbach.rough y E :=
      (hrough_iff _).mp fun P hP hPE =>
        not_lt.mpr (mem_smallPrimes.mp hP).2.2
          (hYr.2.2 P ⟨(mem_smallPrimes.mp hP).1, (mem_smallPrimes.mp hP).2.1⟩ (hPE.trans hEY))
    have hD_M : D ∈ Marks := Finset.mem_biUnion.mpr ⟨D.natDegree, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨OddGoldbach.Pattern.Degree.mem_modelSet.mpr ⟨hDm, rfl, hDrough,
        (squarefree_iff_nodup_normalizedFactors hDm.ne_zero).mp hDsq⟩, hcopDh⟩⟩
    have hE_M : E ∈ Marks := Finset.mem_biUnion.mpr ⟨E.natDegree, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨OddGoldbach.Pattern.Degree.mem_modelSet.mpr ⟨hEm, rfl, hErough,
        (squarefree_iff_nodup_normalizedFactors hEm.ne_zero).mp hEsq⟩, hcopEh⟩⟩
    refine ⟨D, hD_M, E, hE_M, hDX, hEY, hcopDE, ?_⟩
    calc
      (4 : ℝ) ^ (normalizedFactors A.1).card * (4 : ℝ) ^ (normalizedFactors (DswCubicOT.affine K slope h A.1)).card
        ≤ (16 * (23 : ℝ) ^ (normalizedFactors D).card) * (16 * (23 : ℝ) ^ (normalizedFactors E).card) :=
            mul_le_mul h4X h4Y (by positivity) (by positivity)
      _ = 256 * (23 : ℝ) ^ (normalizedFactors D).card * (23 : ℝ) ^ (normalizedFactors E).card := by ring
  -- Pointwise bound by sum over ALL `(D, E) ∈ Marks × Marks` with `D ∣ X, E ∣ Y, IsCoprime D E`!
  have hpt_le : ∀ A ∈ Good,
      (4 : ℝ) ^ (normalizedFactors A.1).card * (4 : ℝ) ^ (normalizedFactors (DswCubicOT.affine K slope h A.1)).card ≤
        ∑ r ∈ (Marks ×ˢ Marks).filter (fun r => IsCoprime r.1 r.2),
          if r.1 ∣ A.1 ∧ r.2 ∣ DswCubicOT.affine K slope h A.1 then
            256 * (23 : ℝ) ^ (normalizedFactors r.1).card * (23 : ℝ) ^ (normalizedFactors r.2).card
          else 0 := by
    intro A hA
    obtain ⟨D, hD, E, hE, hDX, hEY, hcopDE, h4le⟩ := hpick A hA
    have hmem : (D, E) ∈ (Marks ×ˢ Marks).filter (fun r => IsCoprime r.1 r.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hD, hE⟩, hcopDE⟩
    let g : K[X] × K[X] → ℝ := fun r =>
      if r.1 ∣ A.1 ∧ r.2 ∣ DswCubicOT.affine K slope h A.1 then
        256 * (23 : ℝ) ^ (normalizedFactors r.1).card * (23 : ℝ) ^ (normalizedFactors r.2).card
      else 0
    have hg_nn : ∀ r ∈ (Marks ×ˢ Marks).filter (fun r => IsCoprime r.1 r.2), 0 ≤ g r := fun r _ => by
      dsimp only [g]
      split_ifs
      · exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) (pow_nonneg (by norm_num) _)
      · exact le_rfl
    have hg_val : g (D, E) = 256 * (23 : ℝ) ^ (normalizedFactors D).card * (23 : ℝ) ^ (normalizedFactors E).card := by
      dsimp only [g]; rw [ite_eq_left ⟨hDX, hEY⟩]
    exact h4le.trans (hg_val ▸ Finset.single_le_sum hg_nn hmem)
  -- For each coprime `(D, E) ∈ Marks × Marks`, bound the number of `A ∈ Good` with `D ∣ A.1 ∧ E ∣ affine A.1`!
  have hfiber_le : ∀ r ∈ (Marks ×ˢ Marks).filter (fun r => IsCoprime r.1 r.2),
      ((Good.filter fun A => r.1 ∣ A.1 ∧ r.2 ∣ DswCubicOT.affine K slope h A.1).card : ℝ) ≤
        q ^ (n - r.2.natDegree - r.1.natDegree) * roughDensity K y h * (1 + rate 2 0) := by
    intro r hr
    obtain ⟨hr_prod, hcopDE⟩ := Finset.mem_filter.mp hr
    obtain ⟨hD_M, hE_M⟩ := Finset.mem_product.mp hr_prod
    obtain ⟨d₁, hd₁_r, hD_m⟩ := Finset.mem_biUnion.mp hD_M
    obtain ⟨d₂, hd₂_r, hE_m⟩ := Finset.mem_biUnion.mp hE_M
    have hDm := Slice.marks_monic hD_m
    have hEm := Slice.marks_monic hE_m
    have hDr := Slice.marks_rough hD_m
    have hEr := Slice.marks_rough hE_m
    have hd1_le : r.1.natDegree ≤ 4 * n / 9 := by rw [hDm.2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₁_r)
    have hd2_le : r.2.natDegree ≤ 4 * n / 9 := by rw [hEm.2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₂_r)
    have huv : r.2.natDegree + r.1.natDegree ≤ n := by omega
    have hm_sift : 3 + 8 * y ≤ n - r.2.natDegree - r.1.natDegree := by omega
    by_cases hne : (DswLeastPrime.originA (slope : K) h r.1 r.2 (n - r.1.natDegree) (n - r.2.natDegree)).Nonempty
    · obtain ⟨⟨A₀, C₀⟩, hAC⟩ := hne
      have hcard_map :
          (Good.filter fun A => r.1 ∣ A.1 ∧ r.2 ∣ DswCubicOT.affine K slope h A.1).card ≤
          ((DswLeastPrime.originA (slope : K) h r.1 r.2 (n - r.1.natDegree) (n - r.2.natDegree)).filter
            fun p => OddGoldbach.rough y p.1 ∧ OddGoldbach.rough y p.2).card := by
        refine Finset.card_le_card_of_injOn
          (fun A => (A.1 / r.1, DswCubicOT.affine K slope h A.1 / r.2)) ?_ ?_
        · intro A hA
          obtain ⟨hAG, hDX, hEY⟩ := Finset.mem_filter.mp hA
          obtain ⟨hXr, hYr, _⟩ := (Finset.mem_filter.mp hAG).2
          have hYm := (DswCubicOT.affine_mem_M_iff K hh).mpr A.2
          have hMulX := EuclideanDomain.mul_div_cancel' hDm.1.ne_zero hDX
          have hMulY := EuclideanDomain.mul_div_cancel' hEm.1.ne_zero hEY
          have hAm : (A.1 / r.1).Monic := by
            have hlc := congrArg Polynomial.leadingCoeff hMulX
            rw [Polynomial.leadingCoeff_mul, hDm.1.leadingCoeff, one_mul, A.2.1.leadingCoeff] at hlc; exact hlc
          have hCm : (DswCubicOT.affine K slope h A.1 / r.2).Monic := by
            have hlc := congrArg Polynomial.leadingCoeff hMulY
            rw [Polynomial.leadingCoeff_mul, hEm.1.leadingCoeff, one_mul, hYm.1.leadingCoeff] at hlc; exact hlc
          have hAd : (A.1 / r.1).natDegree = n - r.1.natDegree := by
            have hd := congrArg Polynomial.natDegree hMulX
            rw [Polynomial.natDegree_mul hDm.1.ne_zero hAm.ne_zero, A.2.2] at hd; omega
          have hCd : (DswCubicOT.affine K slope h A.1 / r.2).natDegree = n - r.2.natDegree := by
            have hd := congrArg Polynomial.natDegree hMulY
            rw [Polynomial.natDegree_mul hEm.1.ne_zero hCm.ne_zero, hYm.2] at hd; omega
          have heq_o : r.2 * (DswCubicOT.affine K slope h A.1 / r.2) =
              C (slope : K) * r.1 * (A.1 / r.1) + h := by rw [hMulY, mul_assoc, hMulX]; rfl
          have hr1 : OddGoldbach.rough y (A.1 / r.1) :=
            (hrough_iff _).mp fun P hP hPA =>
              not_lt.mpr (mem_smallPrimes.mp hP).2.2
                (hXr.2.2 P ⟨(mem_smallPrimes.mp hP).1, (mem_smallPrimes.mp hP).2.1⟩
                  (hPA.trans ⟨r.1, by rw [mul_comm]; exact hMulX.symm⟩))
          have hr2 : OddGoldbach.rough y (DswCubicOT.affine K slope h A.1 / r.2) :=
            (hrough_iff _).mp fun P hP hPC =>
              not_lt.mpr (mem_smallPrimes.mp hP).2.2
                (hYr.2.2 P ⟨(mem_smallPrimes.mp hP).1, (mem_smallPrimes.mp hP).2.1⟩
                  (hPC.trans ⟨r.2, by rw [mul_comm]; exact hMulY.symm⟩))
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨OddGoldbach.mem_monics.mpr ⟨hAm, hAd⟩, OddGoldbach.mem_monics.mpr ⟨hCm, hCd⟩⟩, heq_o⟩,
            hr1, hr2⟩
        · intro A₁ hA₁ A₂ hA₂ heq
          have hD1 := (Finset.mem_filter.mp hA₁).2.1
          have hD2 := (Finset.mem_filter.mp hA₂).2.1
          have hq : A₁.1 / r.1 = A₂.1 / r.1 := congrArg Prod.fst heq
          apply Subtype.ext
          rw [← EuclideanDomain.mul_div_cancel' hDm.1.ne_zero hD1,
              ← EuclideanDomain.mul_div_cancel' hDm.1.ne_zero hD2, hq]
      have hbij_card :
          (((DswLeastPrime.originA (slope : K) h r.1 r.2 (n - r.1.natDegree) (n - r.2.natDegree)).filter
            fun p => OddGoldbach.rough y p.1 ∧ OddGoldbach.rough y p.2).card : ℝ) =
          (((OddGoldbach.vectors (n - r.2.natDegree - r.1.natDegree)).filter
            fun x => OddGoldbach.rough y (A₀ + r.2 * x) ∧ OddGoldbach.rough y (C₀ + C (slope : K) * r.1 * x)).card : ℝ) := by
        rw [← Finset.sum_boole, ← Finset.sum_boole]
        exact DswLeastPrime.originA_bij slope.ne_zero huv ⟨hDm.1, rfl⟩ ⟨hEm.1, rfl⟩ hcopDE hAC
          (fun A C_val => if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val then (1 : ℝ) else 0)
      exact (Nat.cast_le.mpr hcard_map).trans
        (hbij_card ▸ near_rough_card_le K slope.ne_zero hy hm_sift (Finset.mem_filter.mp hAC).2 hDr hEr)
    · have hemp : Good.filter (fun A => r.1 ∣ A.1 ∧ r.2 ∣ DswCubicOT.affine K slope h A.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro A hA ⟨hDX, hEY⟩
        apply hne
        have hYm := (DswCubicOT.affine_mem_M_iff K hh).mpr A.2
        have hMulX := EuclideanDomain.mul_div_cancel' hDm.1.ne_zero hDX
        have hMulY := EuclideanDomain.mul_div_cancel' hEm.1.ne_zero hEY
        have hAm : (A.1 / r.1).Monic := by
          have hlc := congrArg Polynomial.leadingCoeff hMulX
          rw [Polynomial.leadingCoeff_mul, hDm.1.leadingCoeff, one_mul, A.2.1.leadingCoeff] at hlc; exact hlc
        have hCm : (DswCubicOT.affine K slope h A.1 / r.2).Monic := by
          have hlc := congrArg Polynomial.leadingCoeff hMulY
          rw [Polynomial.leadingCoeff_mul, hEm.1.leadingCoeff, one_mul, hYm.1.leadingCoeff] at hlc; exact hlc
        have hAd : (A.1 / r.1).natDegree = n - r.1.natDegree := by
          have hd := congrArg Polynomial.natDegree hMulX
          rw [Polynomial.natDegree_mul hDm.1.ne_zero hAm.ne_zero, A.2.2] at hd; omega
        have hCd : (DswCubicOT.affine K slope h A.1 / r.2).natDegree = n - r.2.natDegree := by
          have hd := congrArg Polynomial.natDegree hMulY
          rw [Polynomial.natDegree_mul hEm.1.ne_zero hCm.ne_zero, hYm.2] at hd; omega
        refine ⟨(A.1 / r.1, DswCubicOT.affine K slope h A.1 / r.2), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨OddGoldbach.mem_monics.mpr ⟨hAm, hAd⟩, OddGoldbach.mem_monics.mpr ⟨hCm, hCd⟩⟩, ?_⟩⟩
        rw [hMulY, mul_assoc, hMulX]; rfl
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hdens_nn) hrate_nn
  -- Sum over `A ∈ Good`, swap sums, apply `hfiber_le`, and bound the double sum by `(sum_23_pow_div_q_le)^2`!
  have hMsub : Marks ⊆ (Finset.range (n + 1)).biUnion (fun d => Slice.marks y d h) := by
    intro D hD
    obtain ⟨d, hd, hDm⟩ := Finset.mem_biUnion.mp hD
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega), hDm⟩
  have h23 := sum_23_pow_div_q_le K hy hyn h
  have hfac : 0 ≤ 256 * (1 + rate 2 0) * q ^ n * roughDensity K y h :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hrate_nn) (by positivity)) hdens_nn
  calc
    (∑ A : DswCubicOT.M K n,
        let X : K[X] := A.1
        let Y := DswCubicOT.affine K slope h X
        if X ∈ DswCubicOT.Rough K n y ∧ Y ∈ DswCubicOT.Rough K n y ∧ Squarefree (X * Y) then
          (4 : ℝ) ^ (normalizedFactors X).card * (4 : ℝ) ^ (normalizedFactors Y).card
        else 0)
      = ∑ A ∈ Good, (4 : ℝ) ^ (normalizedFactors A.1).card * (4 : ℝ) ^ (normalizedFactors (DswCubicOT.affine K slope h A.1)).card := by
          dsimp only [Good]; rw [Finset.sum_filter]
    _ ≤ ∑ A ∈ Good, ∑ r ∈ (Marks ×ˢ Marks).filter (fun r => IsCoprime r.1 r.2),
          if r.1 ∣ A.1 ∧ r.2 ∣ DswCubicOT.affine K slope h A.1 then
            256 * (23 : ℝ) ^ (normalizedFactors r.1).card * (23 : ℝ) ^ (normalizedFactors r.2).card
          else 0 := Finset.sum_le_sum hpt_le
    _ = ∑ r ∈ (Marks ×ˢ Marks).filter (fun r => IsCoprime r.1 r.2),
          ((Good.filter fun A => r.1 ∣ A.1 ∧ r.2 ∣ DswCubicOT.affine K slope h A.1).card : ℝ) *
            (256 * (23 : ℝ) ^ (normalizedFactors r.1).card * (23 : ℝ) ^ (normalizedFactors r.2).card) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ (Marks ×ˢ Marks).filter (fun r => IsCoprime r.1 r.2),
          (q ^ (n - r.2.natDegree - r.1.natDegree) * roughDensity K y h * (1 + rate 2 0)) *
            (256 * (23 : ℝ) ^ (normalizedFactors r.1).card * (23 : ℝ) ^ (normalizedFactors r.2).card) :=
          Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (hfiber_le r hr) (by positivity)
    _ = ∑ r ∈ (Marks ×ˢ Marks).filter (fun r => IsCoprime r.1 r.2),
          (256 * (1 + rate 2 0) * q ^ n * roughDensity K y h) *
            (((23 : ℝ) ^ (normalizedFactors r.1).card / q ^ r.1.natDegree) *
              ((23 : ℝ) ^ (normalizedFactors r.2).card / q ^ r.2.natDegree)) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          obtain ⟨hD_M, hE_M⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hr).1
          obtain ⟨d₁, hd₁_r, hD_m⟩ := Finset.mem_biUnion.mp hD_M
          obtain ⟨d₂, hd₂_r, hE_m⟩ := Finset.mem_biUnion.mp hE_M
          have hd1_le : r.1.natDegree ≤ 4 * n / 9 := by rw [(Slice.marks_monic hD_m).2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₁_r)
          have hd2_le : r.2.natDegree ≤ 4 * n / 9 := by rw [(Slice.marks_monic hE_m).2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₂_r)
          have hpow : q ^ (n - r.2.natDegree - r.1.natDegree) * q ^ r.1.natDegree * q ^ r.2.natDegree = q ^ n := by
            rw [← pow_add, ← pow_add, show n - r.2.natDegree - r.1.natDegree + r.1.natDegree + r.2.natDegree = n by omega]
          have hq1 : q ^ r.1.natDegree ≠ 0 := by positivity
          have hq2 : q ^ r.2.natDegree ≠ 0 := by positivity
          rw [← hpow]; field_simp [hq1, hq2]
    _ ≤ (256 * (1 + rate 2 0) * q ^ n * roughDensity K y h) *
          (∑ D ∈ Marks, (23 : ℝ) ^ (normalizedFactors D).card / q ^ D.natDegree) *
          (∑ E ∈ Marks, (23 : ℝ) ^ (normalizedFactors E).card / q ^ E.natDegree) := by
          rw [← Finset.mul_sum]
          conv_rhs => rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hfac
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ (256 * (1 + rate 2 0) * q ^ n * roughDensity K y h) *
          (((n : ℝ) / (y : ℝ)) ^ (23 : ℕ)) * (((n : ℝ) / (y : ℝ)) ^ (23 : ℕ)) := by
          have hM_le : ∑ D ∈ Marks, (23 : ℝ) ^ (normalizedFactors D).card / q ^ D.natDegree ≤ ((n : ℝ) / (y : ℝ)) ^ (23 : ℕ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ => by positivity)).trans h23
          exact mul_le_mul (mul_le_mul_of_nonneg_left hM_le hfac) hM_le
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 256 * (1 + rate 2 0) * q ^ n * roughDensity K y h * ((n : ℝ) / (y : ℝ)) ^ (46 : ℕ) := by
          rw [mul_assoc, ← pow_add]

/-! ## Section 2: High-Power Cubic Single-Row (`κ^64`, Uniform in Lower Endpoint `u`) -/

/-- If `P` is monic irreducible coprime to `D` with `y < deg P`, then the number of `x ∈ vectors m`
with `P ∣ A₀ + D * x` is at most `q^{m - y}` (when `y ≤ m`). -/
private theorem card_vectors_dvd_linear_le (K : Type) [Field K] [Fintype K] [CharP K 3]
    {m y : ℕ} (hym : y ≤ m) {P D A₀ : K[X]} (hPm : P.Monic) (hPy : y < P.natDegree)
    (hcop : IsCoprime P D) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 K 3 (by decide)
    (((OddGoldbach.vectors m).filter fun x => P ∣ A₀ + D * x).card : ℝ) ≤
      (Fintype.card K : ℝ) ^ (m - y) := by
  let _ : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 K 3 (by decide)
  have hinj : Set.InjOn (fun x : K[X] => x / P)
      (((OddGoldbach.vectors m).filter fun x => P ∣ A₀ + D * x) : Set K[X]) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    have hP_diff : P ∣ D * (x₁ - x₂) := by
      have : D * (x₁ - x₂) = (A₀ + D * x₁) - (A₀ + D * x₂) := by ring
      rw [this]; exact dvd_sub h1 h2
    have hPx : P ∣ x₁ - x₂ := hcop.dvd_of_dvd_mul_left hP_diff
    have hmod_eq : x₁ - x₂ = x₁ % P - x₂ % P := by
      have d1 := EuclideanDomain.div_add_mod x₁ P
      have d2 := EuclideanDomain.div_add_mod x₂ P
      dsimp only at heq
      rw [heq] at d1
      linear_combination -d1 + d2
    by_contra hne
    have hsub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_ge : P.natDegree ≤ (x₁ - x₂).natDegree := Polynomial.natDegree_le_of_dvd hPx hsub_ne
    have hdeg_lt : (x₁ - x₂).degree < P.degree := by
      rw [hmod_eq]
      exact (Polynomial.degree_sub_le _ _).trans_lt
        (max_lt (Polynomial.degree_mod_lt x₁ hPm.ne_zero) (Polynomial.degree_mod_lt x₂ hPm.ne_zero))
    have hPdeg : P.degree = (P.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hPm.ne_zero
    have hXdeg : (x₁ - x₂).degree = ((x₁ - x₂).natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hsub_ne
    rw [hPdeg, hXdeg] at hdeg_lt
    have hdeg_lt_nat : (x₁ - x₂).natDegree < P.natDegree := by exact_mod_cast hdeg_lt
    omega
  have hmaps : ∀ x ∈ (OddGoldbach.vectors m).filter (fun x => P ∣ A₀ + D * x),
      x / P ∈ OddGoldbach.vectors (m - y) := by
    intro x hx
    have hxm := OddGoldbach.mem_vectors.mp (Finset.mem_filter.mp hx).1
    rw [OddGoldbach.mem_vectors]
    by_cases hq0 : x / P = 0
    · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hx0 : x ≠ 0 := fun h0 => hq0 (by rw [h0, EuclideanDomain.zero_div])
      have hdm := EuclideanDomain.div_add_mod x P
      have hdeg_mul : (P * (x / P)).degree = P.degree + (x / P).degree :=
        Polynomial.degree_mul
      have hdeg_mod : (x % P).degree < P.degree := Polynomial.degree_mod_lt x hPm.ne_zero
      have hdeg_le_add : (P * (x / P)).degree = x.degree := by
        have hlt : (x % P).degree < (P * (x / P)).degree := by
          rw [hdeg_mul, Polynomial.degree_eq_natDegree hPm.ne_zero, Polynomial.degree_eq_natDegree hq0]
          exact hdeg_mod.trans_le (by
            rw [Polynomial.degree_eq_natDegree hPm.ne_zero, ← Nat.cast_add]
            exact_mod_cast (show P.natDegree ≤ P.natDegree + (x / P).natDegree by omega))
        conv_rhs => rw [← hdm]
        exact (Polynomial.degree_add_eq_left_of_degree_lt hlt).symm
      rw [Polynomial.degree_eq_natDegree hq0]
      have h1 : P.natDegree + (x / P).natDegree < m := by
        have h1' : ((P.natDegree + (x / P).natDegree : ℕ) : WithBot ℕ) < (m : WithBot ℕ) := by
          rw [Nat.cast_add, ← Polynomial.degree_eq_natDegree hPm.ne_zero,
            ← Polynomial.degree_eq_natDegree hq0, ← hdeg_mul, hdeg_le_add]
          exact hxm
        exact_mod_cast h1'
      exact_mod_cast (show (x / P).natDegree < m - y by omega)
  have hcard : ((OddGoldbach.vectors m).filter fun x => P ∣ A₀ + D * x).card ≤
      (OddGoldbach.vectors (m - y)).card := by
    calc
      _ = (((OddGoldbach.vectors m).filter fun x => P ∣ A₀ + D * x).image (· / P)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (OddGoldbach.vectors (m - y)).card := Finset.card_le_card fun z hz => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz; exact hmaps x hx
  have hvc : ((OddGoldbach.vectors (m - y)).card : ℝ) = (Fintype.card K : ℝ) ^ (m - y) := by
    have hv := OddGoldbach.card_vectors (m - y)
    exact_mod_cast hv
  exact (Nat.cast_le.mpr hcard).trans_eq hvc

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2000 in
/-- **High-Power Characteristic-3 Single-Row Bound (`κ^64`, Uniform over ALL `u ∈ [0, U]`)**:
Uses `DswCubicCartierWideRows` with `L = 68` on far pairs and `DswLeastPrime.near_inner_bound` on near pairs. -/
theorem cubic_single_row_kappa64 (F : Type) [Field F] [Fintype F] [CharP F 3]
    (d U δ : ℝ) (hd0 : 0 < d) (hU0 : 0 < U) (hU : U < 1 / 2) (hδ : 0 < δ)
    (h5d : 5 * d + δ ≤ 2) (hdU : d + U + δ ≤ 1) :
    letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
    ∃ B_s : ℝ, 0 < B_s ∧ ∃ k_s : ℝ, 0 < k_s ∧
      ∀ κ : ℝ, 0 < κ → κ < k_s →
      ∃ N_s : ℕ, ∀ n : ℕ, N_s ≤ n →
      let y := ⌊κ * (n : ℝ)⌋₊
      ∀ (a : F), a ≠ 0 → ∀ h : F[X], h ≠ 0 →
      h - C (1 - a) * X ^ n ∈ OddGoldbach.vectors n →
      ∀ (u : ℝ), 0 ≤ u → u ≤ U →
      ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
      |∑ v ∈ DswLeastPrime.primeDegRange d y n,
        ∑ u' ∈ (DswLeastPrime.degRange u U n).filter (fun u' => u' ≤ v),
          DswLeastPrime.relaxedCell d y n a h f v u'| ≤
        B_s * κ ^ 64 * (Fintype.card F : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  let _ : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
  have hq3_nat : 3 ≤ Fintype.card F := char3_two_lt_card F
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq3_nat
  have hqpos : 0 < q := by linarith
  obtain ⟨B_w, hBw_pos, k_w, hkw_pos, hwide_all⟩ :=
    Conjectures.Goldbach.DswCubicCartierWideRows F 3 rfl δ hδ 68 (by decide)
  let B_s : ℝ := 20 * B_w + 4
  have hBs_pos : 0 < B_s := by positivity
  let k_s : ℝ := min (min k_w (δ / 16)) (min (1 / 4) (1 - d))
  have hks_pos : 0 < k_s := lt_min (lt_min hkw_pos (by positivity)) (lt_min (by norm_num) (by linarith))
  refine ⟨B_s, hBs_pos, k_s, hks_pos, fun κ hκ0 hκs => ?_⟩
  have hκ_w : κ < k_w := hκs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_δ16 : κ < δ / 16 := hκs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_4 : κ < 1 / 4 := hκs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨c_w, hcw_pos, N_w, hN_w⟩ := hwide_all κ hκ0 hκ_w
  -- Asymptotic thresholds as `n → ∞` (fixed `κ > 0`):
  -- (1) `((n + 1)^2) * q^{-(c_w * n^{1/10})} ≤ κ^66 * (euler 1)^2 / (4 * n^2)`
  have hev_rpow : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 1) ^ 2 * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ))) ≤
        κ ^ 66 * ((OddGoldbach.euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) := by
    have he1 := OddGoldbach.euler_pos 1
    have hlim : Filter.Tendsto (fun n : ℕ =>
        (4 / (OddGoldbach.euler 1) ^ 2) * ((n : ℝ) + 1) ^ 4 * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ)))) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ =>
          (4 / (OddGoldbach.euler 1) ^ 2) * ((n : ℝ) + 1) ^ 4 * ((Nat.factorial 50 : ℝ) / (c_w * (n : ℝ) ^ (1 / 10 : ℝ)) ^ 50)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hexp1 : Real.exp 1 ≤ q := Real.exp_one_lt_d9.le.trans (by linarith)
        set x : ℝ := c_w * (n : ℝ) ^ (1 / 10 : ℝ)
        have hxpos : 0 < x := by positivity
        have hq_ge : Real.exp x ≤ q ^ x := by
          rw [show Real.exp x = (Real.exp 1) ^ x by rw [← Real.exp_mul, one_mul]]
          exact Real.rpow_le_rpow (Real.exp_pos 1).le hexp1 hxpos.le
        have h1 : q ^ (-x) ≤ Real.exp (-x) := by
          rw [Real.rpow_neg hqpos.le, Real.exp_neg]; exact inv_anti₀ (Real.exp_pos x) hq_ge
        have h2 : x ^ 50 / (Nat.factorial 50 : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hxpos.le 50
        have h3 : Real.exp (-x) ≤ (Nat.factorial 50 : ℝ) / x ^ 50 := by
          rw [Real.exp_neg, le_div_iff₀ (pow_pos hxpos 50), inv_mul_le_iff₀ (Real.exp_pos x)]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial 50)).mp h2; linarith
        exact h1.trans h3
      · have hsimp : ∀ᶠ n : ℕ in atTop,
            (4 / (OddGoldbach.euler 1) ^ 2) * ((n : ℝ) + 1) ^ 4 * ((Nat.factorial 50 : ℝ) / (c_w * (n : ℝ) ^ (1 / 10 : ℝ)) ^ 50) ≤
              ((4 / (OddGoldbach.euler 1) ^ 2) * 16 * (Nat.factorial 50 : ℝ) / c_w ^ 50) * (n : ℝ)⁻¹ := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hnp : (0 : ℝ) < (n : ℝ) := by linarith
          have hr50 : ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 50 = (n : ℝ) ^ 5 := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 10 : ℝ)) 50, ← Real.rpow_mul hnp.le]; norm_num
          have h4 : ((n : ℝ) + 1) ^ 4 ≤ 16 * (n : ℝ) ^ 4 := by
            calc ((n : ℝ) + 1) ^ 4 ≤ (2 * (n : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
              _ = 16 * (n : ℝ) ^ 4 := by ring
          rw [mul_pow, hr50]
          calc
            (4 / (OddGoldbach.euler 1) ^ 2) * ((n : ℝ) + 1) ^ 4 * ((Nat.factorial 50 : ℝ) / (c_w ^ 50 * (n : ℝ) ^ 5))
              ≤ (4 / (OddGoldbach.euler 1) ^ 2) * (16 * (n : ℝ) ^ 4) * ((Nat.factorial 50 : ℝ) / (c_w ^ 50 * (n : ℝ) ^ 5)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
            _ = ((4 / (OddGoldbach.euler 1) ^ 2) * 16 * (Nat.factorial 50 : ℝ) / c_w ^ 50) * (n : ℝ)⁻¹ := by field_simp [hnp.ne']
        refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) hsimp ?_
        have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          ((4 / (OddGoldbach.euler 1) ^ 2) * 16 * (Nat.factorial 50 : ℝ) / c_w ^ 50)
        rw [mul_zero] at h0; exact h0
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < κ ^ 66)), eventually_ge_atTop 1] with n hln hn1
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hnp.le (by linarith) 2
    rw [← div_le_iff₀ (by positivity : (0 : ℝ) < (OddGoldbach.euler 1) ^ 2 / (4 * (n : ℝ) ^ 2))]
    calc
      ((n : ℝ) + 1) ^ 2 * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ))) / ((OddGoldbach.euler 1) ^ 2 / (4 * (n : ℝ) ^ 2))
        = (4 / (OddGoldbach.euler 1) ^ 2) * (((n : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2) * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ))) := by
            field_simp [he1.ne', hnp.ne']
      _ ≤ (4 / (OddGoldbach.euler 1) ^ 2) * (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn2 (by positivity)) (by positivity))
            (by positivity)
      _ = (4 / (OddGoldbach.euler 1) ^ 2) * ((n : ℝ) + 1) ^ 4 * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ))) := by ring
      _ ≤ κ ^ 66 := hln.le
  -- (2) `((n + 1)^3) * q^{-y} ≤ κ^66 * (OddGoldbach.euler 1)^2 / (4 * n^2)`
  have hev_qy : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 1) ^ 3 * q ^ (-((⌊κ * (n : ℝ)⌋₊ : ℝ))) ≤
        κ ^ 66 * ((OddGoldbach.euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) := by
    have he1 := OddGoldbach.euler_pos 1
    have hlim : Filter.Tendsto (fun n : ℕ =>
        (4 * q / (OddGoldbach.euler 1) ^ 2) * ((n : ℝ) + 1) ^ 5 * q ^ (-(κ * (n : ℝ)))) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ =>
          (4 * q / (OddGoldbach.euler 1) ^ 2) * ((n : ℝ) + 1) ^ 5 * ((Nat.factorial 6 : ℝ) / (κ * (n : ℝ)) ^ 6)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hexp1 : Real.exp 1 ≤ q := Real.exp_one_lt_d9.le.trans (by linarith)
        set x : ℝ := κ * (n : ℝ)
        have hxpos : 0 < x := by positivity
        have hq_ge : Real.exp x ≤ q ^ x := by
          rw [show Real.exp x = (Real.exp 1) ^ x by rw [← Real.exp_mul, one_mul]]
          exact Real.rpow_le_rpow (Real.exp_pos 1).le hexp1 hxpos.le
        have h1 : q ^ (-x) ≤ Real.exp (-x) := by
          rw [Real.rpow_neg hqpos.le, Real.exp_neg]; exact inv_anti₀ (Real.exp_pos x) hq_ge
        have h2 : x ^ 6 / (Nat.factorial 6 : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hxpos.le 6
        have h3 : Real.exp (-x) ≤ (Nat.factorial 6 : ℝ) / x ^ 6 := by
          rw [Real.exp_neg, le_div_iff₀ (pow_pos hxpos 6), inv_mul_le_iff₀ (Real.exp_pos x)]
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial 6)).mp h2; linarith
        exact h1.trans h3
      · have hsimp : ∀ᶠ n : ℕ in atTop,
            (4 * q / (OddGoldbach.euler 1) ^ 2) * ((n : ℝ) + 1) ^ 5 * ((Nat.factorial 6 : ℝ) / (κ * (n : ℝ)) ^ 6) ≤
              ((4 * q / (OddGoldbach.euler 1) ^ 2) * 32 * (Nat.factorial 6 : ℝ) / κ ^ 6) * (n : ℝ)⁻¹ := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hnp : (0 : ℝ) < (n : ℝ) := by linarith
          have h5 : ((n : ℝ) + 1) ^ 5 ≤ 32 * (n : ℝ) ^ 5 := by
            calc ((n : ℝ) + 1) ^ 5 ≤ (2 * (n : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
              _ = 32 * (n : ℝ) ^ 5 := by ring
          rw [mul_pow]
          calc
            (4 * q / (OddGoldbach.euler 1) ^ 2) * ((n : ℝ) + 1) ^ 5 * ((Nat.factorial 6 : ℝ) / (κ ^ 6 * (n : ℝ) ^ 6))
              ≤ (4 * q / (OddGoldbach.euler 1) ^ 2) * (32 * (n : ℝ) ^ 5) * ((Nat.factorial 6 : ℝ) / (κ ^ 6 * (n : ℝ) ^ 6)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by positivity)) (by positivity)
            _ = ((4 * q / (OddGoldbach.euler 1) ^ 2) * 32 * (Nat.factorial 6 : ℝ) / κ ^ 6) * (n : ℝ)⁻¹ := by field_simp [hnp.ne']
        refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) hsimp ?_
        have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          ((4 * q / (OddGoldbach.euler 1) ^ 2) * 32 * (Nat.factorial 6 : ℝ) / κ ^ 6)
        rw [mul_zero] at h0; exact h0
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < κ ^ 66)), eventually_ge_atTop 1] with n hln hn1
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hnp.le (by linarith) 2
    have hy_ge : κ * (n : ℝ) - 1 < (⌊κ * (n : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hq_exp : q ^ (-((⌊κ * (n : ℝ)⌋₊ : ℝ))) ≤ q * q ^ (-(κ * (n : ℝ))) := by
      rw [show q * q ^ (-(κ * (n : ℝ))) = q ^ (1 + -(κ * (n : ℝ))) by rw [Real.rpow_add hqpos, Real.rpow_one]]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [← div_le_iff₀ (by positivity : (0 : ℝ) < (OddGoldbach.euler 1) ^ 2 / (4 * (n : ℝ) ^ 2))]
    calc
      ((n : ℝ) + 1) ^ 3 * q ^ (-((⌊κ * (n : ℝ)⌋₊ : ℝ))) / ((OddGoldbach.euler 1) ^ 2 / (4 * (n : ℝ) ^ 2))
        = (4 / (OddGoldbach.euler 1) ^ 2) * (((n : ℝ) + 1) ^ 3 * (n : ℝ) ^ 2) * q ^ (-((⌊κ * (n : ℝ)⌋₊ : ℝ))) := by
            field_simp [he1.ne', hnp.ne']
      _ ≤ (4 / (OddGoldbach.euler 1) ^ 2) * (((n : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ 2) * (q * q ^ (-(κ * (n : ℝ)))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn2 (by positivity)) (by positivity))
            hq_exp (by positivity) (by positivity)
      _ = (4 * q / (OddGoldbach.euler 1) ^ 2) * ((n : ℝ) + 1) ^ 5 * q ^ (-(κ * (n : ℝ))) := by ring
      _ ≤ κ ^ 66 := hln.le
  obtain ⟨N_rpow, hN_rpow⟩ := Filter.eventually_atTop.mp hev_rpow
  obtain ⟨N_qy, hN_qy⟩ := Filter.eventually_atTop.mp hev_qy
  let N_near : ℕ := ⌈(16 * (1 + rate 2 0) / κ ^ 68) ^ 2⌉₊ + 1
  let N_all : ℕ := max (max N_w (max N_rpow N_qy))
    (max N_near (max (⌈4 / κ ^ 2⌉₊ + 1) (max (⌈2 / κ⌉₊ + 2) (⌈12 / δ⌉₊ + 10))))
  refine ⟨N_all, fun n hn => ?_⟩
  have hn_w : N_w ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_rpow : N_rpow ≤ n := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn
  have hn_qy : N_qy ≤ n := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn
  have hn_near : N_near ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_k2 : ⌈4 / κ ^ 2⌉₊ + 1 ≤ n := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hn_k : ⌈2 / κ⌉₊ + 2 ≤ n := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hn
  have hn_δ : ⌈12 / δ⌉₊ + 10 ≤ n := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hn
  have hnpos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  set y : ℕ := ⌊κ * (n : ℝ)⌋₊
  have hκn_ge2 : (2 : ℝ) ≤ κ * (n : ℝ) := by
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (⌈2 / κ⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega)
    have h3 : 2 / κ ≤ (n : ℝ) := hc.trans hle
    rwa [div_le_iff₀ hκ0, mul_comm] at h3
  have hy1 : 1 ≤ y := Nat.le_floor (by push_cast; linarith)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hy_half : (κ / 2) * (n : ℝ) ≤ (y : ℝ) := by
    have hlt : κ * (n : ℝ) - 1 < (y : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hy_le_κn : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
  have hyn : y ≤ n := Nat.floor_le_of_le (by nlinarith)
  have hy_sq_ge : n ≤ y ^ 2 := by
    have hc : 4 / κ ^ 2 ≤ (⌈4 / κ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (⌈4 / κ ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌈4 / κ ^ 2⌉₊ ≤ n by omega)
    have h4 : (4 : ℝ) ≤ κ ^ 2 * (n : ℝ) := by have := hc.trans hle; rwa [div_le_iff₀ (by positivity), mul_comm] at this
    have h1 : (n : ℝ) ≤ ((κ / 2) * (n : ℝ)) ^ 2 := by nlinarith
    exact_mod_cast h1.trans (pow_le_pow_left₀ (by positivity) hy_half 2)
  have hny_le : (n : ℝ) / (y : ℝ) ≤ 2 / κ := by rw [div_le_div_iff₀ hy_pos hκ0]; linarith
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ hκ0.le (DswLeastPrime.kappa_le_y_succ_div hκ0 (by omega)) 2
  dsimp only
  intro a ha h hh0 hh_top u hu0 huU f hf
  have havoid_pos : 0 < OddGoldbach.avoid y h := OddGoldbach.avoid_positive y h
  have havoid_eq : OddGoldbach.avoid y h = roughDensity F y h := by
    unfold OddGoldbach.avoid roughDensity
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext P; simp only [OddGoldbach.mem_primeSet, DswCubicOT.AsymmetricRough.mem_smallPrimes]
  have hh_dswV : h - C (1 - a) * X ^ n ∈
      (Finset.univ : Finset (Fin n → F)).image
        (fun c => ∑ i : Fin n, Polynomial.C (c i) * (Polynomial.X : Polynomial F) ^ i.val) := by
    rw [mem_dswV_iff_V]
    have hv := OddGoldbach.mem_vectors.mp hh_top
    simpa [DswCubicOT.V, Polynomial.mem_degreeLT] using hv
  have hh_deg : h.natDegree ≤ n := by
    have hv := OddGoldbach.mem_vectors.mp hh_top
    have h1 : h = (h - C (1 - a) * X ^ n) + C (1 - a) * X ^ n := by ring
    rw [h1]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · by_cases h0 : h - C (1 - a) * X ^ n = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · rw [Polynomial.degree_eq_natDegree h0] at hv
        have hlt : (h - C (1 - a) * X ^ n).natDegree < n := by exact_mod_cast hv
        omega
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow])
  -- Bound each cell `(v, u')` with `v ∈ primeDegRange d y n`, `u' ∈ degRange u U n`, `u' ≤ v`!
  let Vset := DswLeastPrime.primeDegRange d y n
  let Uset := DswLeastPrime.degRange u U n
  have hcell_near : ∀ v ∈ Vset, ∀ u' ∈ Uset, u' ≤ v → ¬ n ≤ (v - u') ^ 2 →
      |DswLeastPrime.relaxedCell d y n a h f v u'| ≤
        (1 + rate 2 0) * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by
    intro v hv u' hu' huv hnotfar
    have hvy : y < v := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hv).1).1
    have hvd : (v : ℝ) < d * (n : ℝ) := (Finset.mem_filter.mp hv).2
    have hu'U : (u' : ℝ) ≤ U * (n : ℝ) := (Finset.mem_filter.mp hu').2.2
    have hu'_pos : 0 < u' := by
      by_contra h0; have hu0' : u' = 0 := by omega
      apply hnotfar; rw [hu0', Nat.sub_zero]
      exact hy_sq_ge.trans (Nat.pow_le_pow_left hvy.le 2)
    have hsum_le : u' + v ≤ n := by
      have : ((u' + v : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    have hm_sift : 3 + 8 * y ≤ n - u' - v := by
      have h12 : (12 : ℝ) ≤ δ * (n : ℝ) := by
        have hc : 12 / δ ≤ (⌈12 / δ⌉₊ : ℝ) := Nat.le_ceil _
        have hle : (⌈12 / δ⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌈12 / δ⌉₊ ≤ n by omega)
        have := hc.trans hle; rwa [div_le_iff₀ hδ, mul_comm] at this
      have hcast : ((n - u' - v : ℕ) : ℝ) = (n : ℝ) - (u' : ℝ) - (v : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have : ((3 + 8 * y : ℕ) : ℝ) ≤ ((n - u' - v : ℕ) : ℝ) := by push_cast; rw [hcast]; nlinarith
      exact_mod_cast this
    have hch : ∀ r : F[X] × F[X], ∃ p1 p2 : F[X],
        r ∈ DswLeastPrime.activeA y n v u' a h → (p1, p2) ∈ DswLeastPrime.originA a h r.1 r.2 (n - v) (n - u') := fun r => by
      by_cases hr : r ∈ DswLeastPrime.activeA y n v u' a h
      · obtain ⟨⟨p1, p2⟩, hp⟩ := (Finset.mem_filter.mp hr).2; exact ⟨p1, p2, fun _ => hp⟩
      · exact ⟨0, 0, fun hm => (hr hm).elim⟩
    choose A₀ C₀ hAC using hch
    rw [DswLeastPrime.relaxedCell_eq_activeA ha hvy hsum_le f A₀ C₀ hAC]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ r ∈ DswLeastPrime.activeA y n v u' a h,
        |∑ x ∈ OddGoldbach.vectors (n - u' - v),
          let A := A₀ r + r.2 * x
          let C_val := C₀ r + C a * r.1 * x
          if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
          then DswLeastPrime.shareW d n f v A * OddGoldbach.μ C_val else 0| ≤
        q ^ (n - u' - v) * OddGoldbach.avoid y h * (1 + rate 2 0) := by
      intro r hr
      obtain ⟨hE, hD⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hr).1
      exact DswLeastPrime.near_inner_bound ha hy1 hm_sift
        (OddGoldbach.Pick.prime_rough (Finset.mem_filter.mp hE).1 hvy) (Slice.marks_rough hD)
        (Finset.mem_filter.mp (hAC r hr)).2 (DswLeastPrime.shareW_abs_le hf v)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hRcard : ((DswLeastPrime.activeA y n v u' a h).card : ℝ) ≤ q ^ (v + u') / (y : ℝ) ^ 2 := by
      have hsub : DswLeastPrime.activeA y n v u' a h ⊆ Slice.outer v h ×ˢ Slice.marks y u' h := Finset.filter_subset _ _
      have hnat : (DswLeastPrime.activeA y n v u' a h).card ≤ (Slice.outer v h).card * (Slice.marks y u' h).card :=
        (Finset.card_le_card hsub).trans_eq (Finset.card_product _ _)
      have h1 : ((Slice.outer v h).card : ℝ) ≤ q ^ v / (v : ℝ) := by
        have hsubP : Slice.outer v h ⊆ DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := F) v := fun P hP => by
          have hm := OddGoldbach.mem_primes.mp (Finset.mem_filter.mp hP).1
          exact DswCubicOT.DoubleEmptyUnsharedPrime.mem_primesAtDegree_iff.mpr ⟨hm.1, hm.2.2, hm.2.1⟩
        have hmass := DswCubicOT.DoubleEmptyBoundedRoughCRT.primeDegreeMass_le (F := F) v (by omega)
        have h1 : ((Slice.outer v h).card : ℝ) * (v : ℝ) ≤ q ^ v := by
          dsimp only [q]
          exact_mod_cast (Nat.mul_le_mul_right v (Finset.card_le_card hsubP)).trans hmass
        exact (le_div_iff₀ (by exact_mod_cast (show 0 < v by omega) : (0 : ℝ) < (v : ℝ))).mpr h1
      have h1' : ((Slice.outer v h).card : ℝ) ≤ q ^ v / (y : ℝ) :=
        h1.trans (div_le_div_of_nonneg_left (by positivity) hy_pos (by exact_mod_cast hvy.le))
      have h2 := Slice.marks_size h (by omega : 0 < y) hu'_pos
      calc
        ((DswLeastPrime.activeA y n v u' a h).card : ℝ)
          ≤ ((Slice.outer v h).card : ℝ) * ((Slice.marks y u' h).card : ℝ) := by exact_mod_cast hnat
        _ ≤ (q ^ v / (y : ℝ)) * (q ^ u' / (y : ℝ)) := mul_le_mul h1' h2 (Nat.cast_nonneg _) (by positivity)
        _ = q ^ (v + u') / (y : ℝ) ^ 2 := by rw [pow_add]; ring
    have hpow : q ^ (v + u') * q ^ (n - u' - v) = q ^ n := by
      rw [← pow_add, show v + u' + (n - u' - v) = n by omega]
    calc
      ((DswLeastPrime.activeA y n v u' a h).card : ℝ) * (q ^ (n - u' - v) * OddGoldbach.avoid y h * (1 + rate 2 0))
        ≤ (q ^ (v + u') / (y : ℝ) ^ 2) * (q ^ (n - u' - v) * OddGoldbach.avoid y h * (1 + rate 2 0)) :=
            mul_le_mul_of_nonneg_right hRcard (mul_nonneg (mul_nonneg (by positivity) havoid_pos.le) (by linarith [(positive_rate 0).le]))
      _ = (1 + rate 2 0) * (q ^ (v + u') * q ^ (n - u' - v)) * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by ring
      _ = (1 + rate 2 0) * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by rw [hpow]
  have hcell_far : ∀ v ∈ Vset, ∀ u' ∈ Uset, u' ≤ v → n ≤ (v - u') ^ 2 →
      |DswLeastPrime.relaxedCell d y n a h f v u'| ≤
        (if u' = 0 then B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ)
         else B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
        q ^ n * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ))) +
        (n : ℝ) * q ^ n * q ^ (-((y : ℝ))) := by
    intro v hv u' hu' huv hfar
    have hvy : y < v := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hv).1).1
    have hvd : (v : ℝ) < d * (n : ℝ) := (Finset.mem_filter.mp hv).2
    have hu'U : (u' : ℝ) ≤ U * (n : ℝ) := (Finset.mem_filter.mp hu').2.2
    have hsum_le : u' + v ≤ n := by
      have : ((u' + v : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    have h2v : 2 * v ≤ n := by
      have : (2 : ℝ) * (v : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast this
    have hm_δ : δ * (n : ℝ) ≤ ((n - u' - v : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; nlinarith
    have h5R : 5 * (v : ℝ) + δ * (n : ℝ) ≤ 2 * (n : ℝ) + (u' : ℝ) := by nlinarith
    have hym : y ≤ n - u' - v := by
      have : (y : ℝ) ≤ ((n - u' - v : ℕ) : ℝ) := by nlinarith
      exact_mod_cast this
    have hch : ∀ r : F[X] × F[X], ∃ p1 p2 : F[X],
        r ∈ DswLeastPrime.activeA y n v u' a h → (p1, p2) ∈ DswLeastPrime.originA a h r.1 r.2 (n - v) (n - u') := fun r => by
      by_cases hr : r ∈ DswLeastPrime.activeA y n v u' a h
      · obtain ⟨⟨p1, p2⟩, hp⟩ := (Finset.mem_filter.mp hr).2; exact ⟨p1, p2, fun _ => hp⟩
      · exact ⟨0, 0, fun hm => (hr hm).elim⟩
    choose A₀ C₀ hAC using hch
    rw [DswLeastPrime.relaxedCell_eq_activeA ha hvy hsum_le f A₀ C₀ hAC]
    set R := DswLeastPrime.activeA y n v u' a h
    -- Compare each inner sum with the `dswRough y (A * C_val)` sum!
    -- Difference only occurs when `Squarefree A ∧ Squarefree C_val ∧ rough y A ∧ rough y C_val ∧ ¬ IsCoprime A C_val`,
    -- in which case some monic irred `P ∣ h` with `y < deg P` divides `A`!
    have hdiff_r : ∀ r ∈ R,
        |(∑ x ∈ OddGoldbach.vectors (n - u' - v),
            let A := A₀ r + r.2 * x
            let C_val := C₀ r + C a * r.1 * x
            if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val then
              DswLeastPrime.shareW d n f v A * OddGoldbach.μ C_val else 0) -
          (∑ x ∈ OddGoldbach.vectors (n - u' - v),
            let A := A₀ r + r.2 * x
            let C_val := C₀ r + C a * r.1 * x
            if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
              DswLeastPrime.shareW d n f v A * ((-1 : ℝ) ^ (normalizedFactors C_val).card) else 0)| ≤
        (n : ℝ) * q ^ (n - u' - v - y) := by
      intro r hr
      obtain ⟨hE, hD⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hr).1
      have heq0 := (Finset.mem_filter.mp (hAC r hr)).2
      have hD_cop_h : IsCoprime r.2 h := (Finset.mem_filter.mp hD).2
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      let BadP := (normalizedFactors h).toFinset.filter (fun P => y < P.natDegree)
      have hpt : ∀ x ∈ OddGoldbach.vectors (n - u' - v),
          |(let A := A₀ r + r.2 * x; let C_val := C₀ r + C a * r.1 * x
            if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val then
              DswLeastPrime.shareW d n f v A * OddGoldbach.μ C_val else 0) -
           (let A := A₀ r + r.2 * x; let C_val := C₀ r + C a * r.1 * x
            if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
              DswLeastPrime.shareW d n f v A * ((-1 : ℝ) ^ (normalizedFactors C_val).card) else 0)| ≤
          ∑ P ∈ BadP, if P ∣ A₀ r + r.2 * x then (1 : ℝ) else 0 := by
        intro x hx
        set A := A₀ r + r.2 * x
        set C_val := C₀ r + C a * r.1 * x
        have hCne : C_val ≠ 0 := by
          have hC0m := OddGoldbach.mem_monics.mp (Finset.mem_product.mp (Finset.mem_filter.mp (hAC r hr)).1).2
          have hEm := Slice.outer_monic hE
          have hxm := OddGoldbach.mem_vectors.mp hx
          have hdeg_lt : (C a * r.1 * x).degree < (C₀ r).degree := by
            rw [Polynomial.degree_eq_natDegree hC0m.1.ne_zero, hC0m.2]
            by_cases hx0 : x = 0
            · rw [hx0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · rw [Polynomial.degree_mul, Polynomial.degree_mul, Polynomial.degree_C ha, zero_add,
                Polynomial.degree_eq_natDegree hEm.1.ne_zero, hEm.2, Polynomial.degree_eq_natDegree hx0]
              have hx_nat : x.natDegree < n - u' - v := by
                rw [Polynomial.degree_eq_natDegree hx0] at hxm; exact_mod_cast hxm
              rw [← Nat.cast_add]; exact_mod_cast (show v + x.natDegree < n - u' by omega)
          intro h0
          have hdegC := Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt
          rw [show C₀ r + C a * r.1 * x = C_val from rfl, h0, Polynomial.degree_zero] at hdegC
          exact hC0m.1.ne_zero (Polynomial.degree_eq_bot.mp hdegC.symm)
        by_cases hrAC : OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
        · have hrMul : OddGoldbach.rough y (A * C_val) := OddGoldbach.rough_mul.mpr hrAC
          by_cases hsqA : Squarefree A
          · by_cases hsqC : Squarefree C_val
            · have hmuC : OddGoldbach.μ C_val = (-1 : ℝ) ^ (normalizedFactors C_val).card := by
                unfold OddGoldbach.μ
                rw [ite_eq_left ((squarefree_iff_nodup_normalizedFactors hCne).mp hsqC)]
              by_cases hsqAC : Squarefree (A * C_val)
              · rw [ite_eq_left hrAC, ite_eq_left ⟨hsqAC, hrMul⟩, hmuC, sub_self, abs_zero]
                exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
              · -- `¬ IsCoprime A C_val` → some monic irred `P ∣ A, C_val` → `P ∣ h` and `y < deg P`!
                have hncop : ¬ IsCoprime A C_val := fun hcop =>
                  hsqAC (squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hsqA, hsqC⟩)
                have hgnu : ¬ IsUnit (EuclideanDomain.gcd A C_val) :=
                  fun hu => hncop (EuclideanDomain.gcd_isUnit_iff.mp hu)
                have hgne : EuclideanDomain.gcd A C_val ≠ 0 := fun h0 =>
                  hsqA.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left _ _))
                obtain ⟨p0, hp0_ir, hp0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hgnu hgne
                let P := normalize p0
                have hPm : P.Monic := Polynomial.monic_normalize hp0_ir.ne_zero
                have hPi : Irreducible P := (associated_normalize p0).irreducible hp0_ir
                have hPA : P ∣ A := (associated_normalize p0).dvd_iff_dvd_left.mp
                  (dvd_trans hp0_dvd (EuclideanDomain.gcd_dvd_left _ _))
                have hPC : P ∣ C_val := (associated_normalize p0).dvd_iff_dvd_left.mp
                  (dvd_trans hp0_dvd (EuclideanDomain.gcd_dvd_right _ _))
                have hPh : P ∣ h := by
                  have hlin : h = r.2 * C_val - C a * r.1 * A := by dsimp only [A, C_val]; linear_combination -heq0
                  rw [hlin]; exact dvd_sub (dvd_mul_of_dvd_right hPC _) (dvd_mul_of_dvd_right hPA _)
                have hPy : y < P.natDegree := by
                  by_contra hle
                  exact hrAC.1 P (OddGoldbach.mem_primeSet.mpr ⟨hPm, hPi, by omega⟩) hPA
                have hP_Bad : P ∈ BadP := Finset.mem_filter.mpr
                  ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hh0).mpr ⟨hPi, hPm, hPh⟩), hPy⟩
                rw [ite_eq_left hrAC, ite_eq_right (fun h' => hsqAC h'.1), sub_zero, hmuC, abs_mul]
                have h1 : |DswLeastPrime.shareW d n f v A| * |(-1 : ℝ) ^ (normalizedFactors C_val).card| ≤ 1 := by
                  rw [abs_pow, abs_neg, abs_one, one_pow, mul_one]; exact DswLeastPrime.shareW_abs_le hf v A
                calc
                  _ ≤ (1 : ℝ) := h1
                  _ = if P ∣ A then (1 : ℝ) else 0 := (ite_eq_left hPA).symm
                  _ ≤ ∑ Q ∈ BadP, if Q ∣ A then (1 : ℝ) else 0 :=
                      Finset.single_le_sum (f := fun Q => if Q ∣ A then (1 : ℝ) else 0)
                        (fun _ _ => by split_ifs <;> norm_num) hP_Bad
            · have hmu0 : OddGoldbach.μ C_val = 0 := by
                unfold OddGoldbach.μ
                rw [ite_eq_right (fun hnd => hsqC ((squarefree_iff_nodup_normalizedFactors hCne).mpr hnd))]
              have hnsq : ¬ Squarefree (A * C_val) := fun h' => hsqC (h'.squarefree_of_dvd (dvd_mul_left _ _))
              rw [ite_eq_left hrAC, ite_eq_right (fun h' => hnsq h'.1), hmu0, mul_zero, sub_zero, abs_zero]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          · have hsh0 : DswLeastPrime.shareW d n f v A = 0 := by unfold DswLeastPrime.shareW; rw [ite_eq_right hsqA]
            have hnsq : ¬ Squarefree (A * C_val) := fun h' => hsqA (h'.squarefree_of_dvd (dvd_mul_right _ _))
            rw [ite_eq_left hrAC, ite_eq_right (fun h' => hnsq h'.1), hsh0, zero_mul, sub_zero, abs_zero]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        · have hnr : ¬ OddGoldbach.rough y (A * C_val) := fun h' => hrAC (OddGoldbach.rough_mul.mp h')
          rw [ite_eq_right hrAC, ite_eq_right (fun h' => hnr h'.2), sub_self, abs_zero]
          exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_comm]
      have hP_bd : ∀ P ∈ BadP,
          (∑ x ∈ OddGoldbach.vectors (n - u' - v), if P ∣ A₀ r + r.2 * x then (1 : ℝ) else 0) ≤
            q ^ (n - u' - v - y) := by
        intro P hP
        obtain ⟨hPnf, hPy⟩ := Finset.mem_filter.mp hP
        have hPinfo := (Polynomial.mem_normalizedFactors_iff hh0).mp (Multiset.mem_toFinset.mp hPnf)
        have hPcop : IsCoprime P r.2 := by
          obtain ⟨u₁, u₂, hu⟩ := hD_cop_h
          obtain ⟨q₁, hq₁⟩ := hPinfo.2.2
          exact ⟨u₂ * q₁, u₁, by rw [hq₁] at hu; linear_combination hu⟩
        rw [Finset.sum_boole]
        exact card_vectors_dvd_linear_le F hym hPinfo.2.1 hPy hPcop
      have hBad_card : (BadP.card : ℝ) ≤ (n : ℝ) := by
        have h1 : BadP.card ≤ (normalizedFactors h).card := by
          calc
            BadP.card ≤ (normalizedFactors h).toFinset.card := Finset.card_filter_le _ _
            _ ≤ (normalizedFactors h).card := Multiset.toFinset_card_le _
        have h2 : (normalizedFactors h).card ≤ h.natDegree := by
          have hsum_ge : (normalizedFactors h).card ≤ ((normalizedFactors h).map Polynomial.natDegree).sum := by
            have := Multiset.card_nsmul_le_sum (s := (normalizedFactors h).map Polynomial.natDegree) (a := 1) (fun d hd => by
              obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hd
              exact ((Polynomial.mem_normalizedFactors_iff hh0).mp hP).1.natDegree_pos)
            simpa using this
          have hprod_deg : ((normalizedFactors h).map Polynomial.natDegree).sum = h.natDegree := by
            have heq := prod_normalizedFactors_eq hh0
            have hdeg := congrArg Polynomial.natDegree heq
            rw [Polynomial.natDegree_normalize] at hdeg
            rw [← hdeg]
            have hms_monic : ∀ (m : Multiset F[X]), (∀ P ∈ m, P.Monic) → m.prod.Monic := fun m hm => by
              induction m using Multiset.induction_on with
              | empty => exact Polynomial.monic_one
              | cons P s ih =>
                rw [Multiset.prod_cons]
                exact (hm P (Multiset.mem_cons_self _ _)).mul (ih fun Q hQ => hm Q (Multiset.mem_cons_of_mem hQ))
            have hl : ∀ (m : Multiset F[X]), (∀ P ∈ m, P.Monic) →
                m.prod.natDegree = (m.map Polynomial.natDegree).sum := fun m hm => by
              induction m using Multiset.induction_on with
              | empty => simp
              | cons P s ih =>
                have hPm := hm P (Multiset.mem_cons_self _ _)
                have hsm : s.prod.Monic := hms_monic s (fun Q hQ => hm Q (Multiset.mem_cons_of_mem hQ))
                rw [Multiset.prod_cons, hPm.natDegree_mul hsm, Multiset.map_cons, Multiset.sum_cons,
                  ih (fun Q hQ => hm Q (Multiset.mem_cons_of_mem hQ))]
            exact (hl (normalizedFactors h) fun P hP => ((Polynomial.mem_normalizedFactors_iff hh0).mp hP).2.1).symm
          exact hsum_ge.trans (hprod_deg.le)
        exact_mod_cast (h1.trans (h2.trans hh_deg))
      calc
        ∑ P ∈ BadP, _ ≤ ∑ _P ∈ BadP, q ^ (n - u' - v - y) := Finset.sum_le_sum hP_bd
        _ = (BadP.card : ℝ) * q ^ (n - u' - v - y) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * q ^ (n - u' - v - y) := mul_le_mul_of_nonneg_right hBad_card (by positivity)
    -- Apply `DswCubicCartierWideRows` (`L = 68`) to the `dswRough y (A * C_val)` sum!
    have hR_hyp : ∀ r ∈ R,
        r.1 ∈ ((Finset.univ : Finset (Fin v → F)).image
          (fun c => ∑ i : Fin v, Polynomial.C (c i) * (Polynomial.X : Polynomial F) ^ i.val)).image
          (fun x => (Polynomial.X : Polynomial F) ^ v + x) ∧
        r.2 ∈ ((Finset.univ : Finset (Fin u' → F)).image
          (fun c => ∑ i : Fin u', Polynomial.C (c i) * (Polynomial.X : Polynomial F) ^ i.val)).image
          (fun x => (Polynomial.X : Polynomial F) ^ u' + x) ∧
        (Squarefree (r.1 * r.2) ∧
          ∀ P ∈ (Finset.range (⌊κ * (n : ℝ)⌋₊ + 1)).biUnion (fun k =>
            ((Finset.univ : Finset (Fin k → F)).image
              (fun c => ∑ i : Fin k, Polynomial.C (c i) * (Polynomial.X : Polynomial F) ^ i.val)).image
              (fun x => (Polynomial.X : Polynomial F) ^ k + x)),
            Irreducible P → ¬ P ∣ r.1 * r.2) ∧
        IsCoprime (r.1 * r.2) h := by
      intro r hr
      obtain ⟨hE, hD⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hr).1
      have hEm := Slice.outer_monic hE
      have hDm := Slice.marks_monic hD
      have hEir : Irreducible r.1 := (OddGoldbach.mem_primes.mp (Finset.mem_filter.mp hE).1).2.1
      have hDms := OddGoldbach.Pattern.Degree.mem_modelSet.mp (Finset.mem_filter.mp hD).1
      have hDsq : Squarefree r.2 := (squarefree_iff_nodup_normalizedFactors hDm.1.ne_zero).mpr hDms.2.2.2
      have hcop := DswLeastPrime.coprime_of_originA hE (Finset.mem_filter.mp (hAC r hr)).2
      refine ⟨mem_dswM_iff_M.mpr hEm, mem_dswM_iff_M.mpr hDm,
        ⟨squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hEir.squarefree, hDsq⟩, fun P hPu hPi hdvd => ?_⟩,
        (Finset.mem_filter.mp hE).2.mul_left (Finset.mem_filter.mp hD).2⟩
      obtain ⟨k, hk, hPm_img⟩ := Finset.mem_biUnion.mp hPu
      have hPm := mem_dswM_iff_M.mp hPm_img
      exact ((OddGoldbach.Pick.prime_rough (Finset.mem_filter.mp hE).1 hvy).mul (Slice.marks_rough hD))
        P (OddGoldbach.mem_primeSet.mpr ⟨hPm.1, hPi, by rw [hPm.2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩) hdvd
    have hAC_hyp : ∀ r ∈ R,
        A₀ r ∈ ((Finset.univ : Finset (Fin (n - v) → F)).image
          (fun c => ∑ i : Fin (n - v), Polynomial.C (c i) * (Polynomial.X : Polynomial F) ^ i.val)).image
          (fun x => (Polynomial.X : Polynomial F) ^ (n - v) + x) ∧
        C₀ r ∈ ((Finset.univ : Finset (Fin (n - u') → F)).image
          (fun c => ∑ i : Fin (n - u'), Polynomial.C (c i) * (Polynomial.X : Polynomial F) ^ i.val)).image
          (fun x => (Polynomial.X : Polynomial F) ^ (n - u') + x) ∧
        r.2 * C₀ r = C a * r.1 * A₀ r + h := by
      intro r hr
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp (hAC r hr)
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hm
      exact ⟨mem_dswM_iff_M.mpr (OddGoldbach.mem_monics.mp h1),
             mem_dswM_iff_M.mpr (OddGoldbach.mem_monics.mp h2), he⟩
    have hwide_call := hN_w n hn_w a ha h hh0 hh_dswV u' v huv h2v hfar hm_δ h5R R hR_hyp A₀ C₀ hAC_hyp
      (fun A _ => (DswLeastPrime.shareW d n f v A : ℂ))
      (fun A _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact DswLeastPrime.shareW_abs_le hf v A)
      (fun _ _ => (1 : ℂ)) (fun _ _ => ⟨fun _ _ => by simp, fun _ _ _ _ => by simp⟩)
    dsimp only at hwide_call
    have hdens_eq : (∏ P ∈ ((Finset.range (y + 1)).biUnion (fun k =>
          ((Finset.univ : Finset (Fin k → F)).image
            (fun c => ∑ i : Fin k, Polynomial.C (c i) * (Polynomial.X : Polynomial F) ^ i.val)).image
            (fun z => (Polynomial.X : Polynomial F) ^ k + z))).filter Irreducible,
        (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)) = OddGoldbach.avoid y h := by
      rw [havoid_eq]; unfold roughDensity
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext P; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_dswM_iff_M,
        DswCubicOT.AsymmetricRough.mem_smallPrimes]
      constructor
      · rintro ⟨⟨k, hk, hPm, hPd⟩, hPi⟩; exact ⟨hPm, hPi, by omega⟩
      · rintro ⟨hPm, hPi, hPd⟩; exact ⟨⟨P.natDegree, by omega, hPm, rfl⟩, hPi⟩
    rw [hdens_eq] at hwide_call
    have hV_eq : OddGoldbach.vectors (n - u' - v) =
        (Finset.univ : Finset (Fin (n - u' - v) → F)).image
          (fun c => ∑ i : Fin (n - u' - v), Polynomial.C (c i) * (Polynomial.X : Polynomial F) ^ i.val) := by
      ext x; rw [mem_dswV_iff_V, OddGoldbach.mem_vectors]; simp [DswCubicOT.V, Polynomial.mem_degreeLT]
    have hwide_real :
        (∑ r ∈ R, |∑ x ∈ OddGoldbach.vectors (n - u' - v),
          let A := A₀ r + r.2 * x; let C_val := C₀ r + C a * r.1 * x
          if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
            DswLeastPrime.shareW d n f v A * ((-1 : ℝ) ^ (normalizedFactors C_val).card) else 0|) ≤
        B_w * κ ^ 68 * (R.card : ℝ) * OddGoldbach.avoid y h * q ^ (n - u' - v) +
        q ^ n * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ))) := by
      have hterm_eq : ∀ r ∈ R,
          |∑ x ∈ OddGoldbach.vectors (n - u' - v),
            let A := A₀ r + r.2 * x; let C_val := C₀ r + C a * r.1 * x
            if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
              DswLeastPrime.shareW d n f v A * ((-1 : ℝ) ^ (normalizedFactors C_val).card) else 0| =
          ‖∑ x ∈ (Finset.univ : Finset (Fin (n - u' - v) → F)).image
              (fun c => ∑ i : Fin (n - u' - v), Polynomial.C (c i) * (Polynomial.X : Polynomial F) ^ i.val),
            let A := A₀ r + r.2 * x; let C_val := C₀ r + C a * r.1 * x
            if Squarefree (A * C_val) ∧
                ∀ P ∈ (Finset.range (y + 1)).biUnion (fun k =>
                  ((Finset.univ : Finset (Fin k → F)).image
                    (fun c => ∑ i : Fin k, Polynomial.C (c i) * (Polynomial.X : Polynomial F) ^ i.val)).image
                    (fun z => (Polynomial.X : Polynomial F) ^ k + z)),
                  Irreducible P → ¬ P ∣ A * C_val
            then (DswLeastPrime.shareW d n f v A : ℂ) * ((-1 : ℂ) ^ (normalizedFactors C_val).card) * 1 else 0‖ := by
        intro r _
        rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum, hV_eq]
        congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only
        have hr_iff : OddGoldbach.rough y ((A₀ r + r.2 * x) * (C₀ r + C a * r.1 * x)) ↔
            ∀ P ∈ (Finset.range (y + 1)).biUnion (fun k =>
              ((Finset.univ : Finset (Fin k → F)).image
                (fun c => ∑ i : Fin k, Polynomial.C (c i) * (Polynomial.X : Polynomial F) ^ i.val)).image
                (fun z => (Polynomial.X : Polynomial F) ^ k + z)),
              Irreducible P → ¬ P ∣ (A₀ r + r.2 * x) * (C₀ r + C a * r.1 * x) := by
          unfold OddGoldbach.rough
          constructor
          · intro hr P hPu hPi
            obtain ⟨k, hk, hPm_img⟩ := Finset.mem_biUnion.mp hPu
            have hPm := mem_dswM_iff_M.mp hPm_img
            exact hr P (OddGoldbach.mem_primeSet.mpr ⟨hPm.1, hPi, by rw [hPm.2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩)
          · intro hr P hP
            obtain ⟨hPm, hPi, hPd⟩ := OddGoldbach.mem_primeSet.mp hP
            exact hr P (Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_range.mpr (by omega), mem_dswM_iff_M.mpr ⟨hPm, rfl⟩⟩) hPi
        by_cases hc : Squarefree ((A₀ r + r.2 * x) * (C₀ r + C a * r.1 * x)) ∧
            OddGoldbach.rough y ((A₀ r + r.2 * x) * (C₀ r + C a * r.1 * x))
        · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hr_iff.mp hc.2⟩, mul_one]; push_cast; rfl
        · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.1, hr_iff.mpr h'.2⟩), Complex.ofReal_zero]
      have hmul_qn := (div_le_iff₀ (by positivity : (0 : ℝ) < q ^ n)).mp hwide_call
      have hpow_div : q ^ n / q ^ (u' + v) = q ^ (n - u' - v) := by
        rw [div_eq_iff (by positivity : q ^ (u' + v) ≠ 0), ← pow_add, show n - u' - v + (u' + v) = n by omega]
      calc
        ∑ r ∈ R, |_| = ∑ r ∈ R, ‖_‖ := Finset.sum_congr rfl hterm_eq
        _ ≤ (B_w * κ ^ 68 * (R.card : ℝ) * OddGoldbach.avoid y h / q ^ (u' + v) +
              q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ)))) * q ^ n := hmul_qn
        _ = B_w * κ ^ 68 * (R.card : ℝ) * OddGoldbach.avoid y h * (q ^ n / q ^ (u' + v)) +
              q ^ n * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ))) := by ring
        _ = B_w * κ ^ 68 * (R.card : ℝ) * OddGoldbach.avoid y h * q ^ (n - u' - v) +
              q ^ n * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ))) := by rw [hpow_div]
    -- Bound `R.card` and combine `hdiff_r` + `hwide_real`!
    have hRsub : R ⊆ Slice.outer v h ×ˢ Slice.marks y u' h := Finset.filter_subset _ _
    have hRnat : R.card ≤ (Slice.outer v h).card * (Slice.marks y u' h).card :=
      (Finset.card_le_card hRsub).trans_eq (Finset.card_product _ _)
    have hE_card : ((Slice.outer v h).card : ℝ) ≤ q ^ v / (y : ℝ) := by
      have hsubP : Slice.outer v h ⊆ DswCubicOT.DoubleEmptyUnsharedPrime.primesAtDegree (F := F) v := fun P hP => by
        have hm := OddGoldbach.mem_primes.mp (Finset.mem_filter.mp hP).1
        exact DswCubicOT.DoubleEmptyUnsharedPrime.mem_primesAtDegree_iff.mpr ⟨hm.1, hm.2.2, hm.2.1⟩
      have hmass := DswCubicOT.DoubleEmptyBoundedRoughCRT.primeDegreeMass_le (F := F) v (by omega)
      have h1 : ((Slice.outer v h).card : ℝ) * (v : ℝ) ≤ q ^ v := by
        dsimp only [q]; exact_mod_cast (Nat.mul_le_mul_right v (Finset.card_le_card hsubP)).trans hmass
      exact ((le_div_iff₀ (by exact_mod_cast (show 0 < v by omega) : (0 : ℝ) < (v : ℝ))).mpr h1).trans
        (div_le_div_of_nonneg_left (by positivity) hy_pos (by exact_mod_cast hvy.le))
    have hR_le_q : (R.card : ℝ) ≤ q ^ (v + u') := by
      have hD_le : ((Slice.marks y u' h).card : ℝ) ≤ q ^ u' := by
        have hsub : Slice.marks y u' h ⊆ OddGoldbach.monics u' := fun D hD =>
          OddGoldbach.mem_monics.mpr (Slice.marks_monic hD)
        dsimp only [q]
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (OddGoldbach.card_monics u')
      have hE_le : ((Slice.outer v h).card : ℝ) ≤ q ^ v :=
        hE_card.trans (div_le_self (by positivity) (by exact_mod_cast hy1))
      calc (R.card : ℝ) ≤ ((Slice.outer v h).card : ℝ) * ((Slice.marks y u' h).card : ℝ) := by exact_mod_cast hRnat
        _ ≤ q ^ v * q ^ u' := mul_le_mul hE_le hD_le (Nat.cast_nonneg _) (by positivity)
        _ = q ^ (v + u') := (pow_add q v u').symm
    have hdiff_tot : (R.card : ℝ) * ((n : ℝ) * q ^ (n - u' - v - y)) ≤ (n : ℝ) * q ^ n * q ^ (-((y : ℝ))) := by
      have hpow : q ^ (v + u') * q ^ (n - u' - v - y) = q ^ n * q ^ (-((y : ℝ))) := by
        rw [← pow_add, ← Real.rpow_natCast q _, ← Real.rpow_natCast q n, ← Real.rpow_add hqpos]
        congr 1
        have h1 : v + u' + (n - u' - v - y) = n - y := by omega
        rw [h1, Nat.cast_sub hyn]; ring
      calc
        (R.card : ℝ) * ((n : ℝ) * q ^ (n - u' - v - y))
          ≤ q ^ (v + u') * ((n : ℝ) * q ^ (n - u' - v - y)) := mul_le_mul_of_nonneg_right hR_le_q (by positivity)
        _ = (n : ℝ) * (q ^ (v + u') * q ^ (n - u' - v - y)) := by ring
        _ = (n : ℝ) * q ^ n * q ^ (-((y : ℝ))) := by rw [hpow]; ring
    have hR_main :
        B_w * κ ^ 68 * (R.card : ℝ) * OddGoldbach.avoid y h * q ^ (n - u' - v) ≤
        if u' = 0 then B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ)
        else B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by
      by_cases hu0' : u' = 0
      · rw [ite_eq_left hu0']
        have hD0 : ((Slice.marks y u' h).card : ℝ) ≤ 1 := by
          have hsub : Slice.marks y u' h ⊆ OddGoldbach.monics 0 := fun D hD =>
            OddGoldbach.mem_monics.mpr (hu0' ▸ Slice.marks_monic hD)
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (by rw [OddGoldbach.card_monics, pow_zero])
        have hR0 : (R.card : ℝ) ≤ q ^ v / (y : ℝ) :=
          ((by exact_mod_cast hRnat : (R.card : ℝ) ≤ _).trans
            (mul_le_mul hE_card hD0 (Nat.cast_nonneg _) (by positivity))).trans_eq (mul_one _)
        have hpow : q ^ v * q ^ (n - u' - v) = q ^ n := by rw [← pow_add, show v + (n - u' - v) = n by omega]
        calc
          B_w * κ ^ 68 * (R.card : ℝ) * OddGoldbach.avoid y h * q ^ (n - u' - v)
            ≤ B_w * κ ^ 68 * (q ^ v / (y : ℝ)) * OddGoldbach.avoid y h * q ^ (n - u' - v) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hR0 (by positivity)) havoid_pos.le) (by positivity)
          _ = B_w * κ ^ 68 * (q ^ v * q ^ (n - u' - v)) * OddGoldbach.avoid y h / (y : ℝ) := by ring
          _ = B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ) := by rw [hpow]
      · rw [ite_eq_right hu0']
        have hD1 : ((Slice.marks y u' h).card : ℝ) ≤ q ^ u' / (y : ℝ) :=
          Slice.marks_size h (by omega : 0 < y) (Nat.pos_of_ne_zero hu0')
        have hR1 : (R.card : ℝ) ≤ q ^ (v + u') / (y : ℝ) ^ 2 :=
          ((by exact_mod_cast hRnat : (R.card : ℝ) ≤ _).trans
            (mul_le_mul hE_card hD1 (Nat.cast_nonneg _) (by positivity))).trans_eq (by rw [pow_add]; ring)
        have hpow : q ^ (v + u') * q ^ (n - u' - v) = q ^ n := by rw [← pow_add, show v + u' + (n - u' - v) = n by omega]
        calc
          B_w * κ ^ 68 * (R.card : ℝ) * OddGoldbach.avoid y h * q ^ (n - u' - v)
            ≤ B_w * κ ^ 68 * (q ^ (v + u') / (y : ℝ) ^ 2) * OddGoldbach.avoid y h * q ^ (n - u' - v) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hR1 (by positivity)) havoid_pos.le) (by positivity)
          _ = B_w * κ ^ 68 * (q ^ (v + u') * q ^ (n - u' - v)) * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by ring
          _ = B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by rw [hpow]
    have htri :
        |∑ r ∈ R, ∑ x ∈ OddGoldbach.vectors (n - u' - v),
            let A := A₀ r + r.2 * x; let C_val := C₀ r + C a * r.1 * x
            if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val then
              DswLeastPrime.shareW d n f v A * OddGoldbach.μ C_val else 0| ≤
        (∑ r ∈ R, |(∑ x ∈ OddGoldbach.vectors (n - u' - v),
            let A := A₀ r + r.2 * x; let C_val := C₀ r + C a * r.1 * x
            if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val then
              DswLeastPrime.shareW d n f v A * OddGoldbach.μ C_val else 0) -
            (∑ x ∈ OddGoldbach.vectors (n - u' - v),
            let A := A₀ r + r.2 * x; let C_val := C₀ r + C a * r.1 * x
            if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
              DswLeastPrime.shareW d n f v A * ((-1 : ℝ) ^ (normalizedFactors C_val).card) else 0)|) +
        (∑ r ∈ R, |∑ x ∈ OddGoldbach.vectors (n - u' - v),
            let A := A₀ r + r.2 * x; let C_val := C₀ r + C a * r.1 * x
            if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
              DswLeastPrime.shareW d n f v A * ((-1 : ℝ) ^ (normalizedFactors C_val).card) else 0|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      have := abs_sub_le (∑ x ∈ OddGoldbach.vectors (n - u' - v),
          let A := A₀ r + r.2 * x; let C_val := C₀ r + C a * r.1 * x
          if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val then
            DswLeastPrime.shareW d n f v A * OddGoldbach.μ C_val else 0)
        (∑ x ∈ OddGoldbach.vectors (n - u' - v),
          let A := A₀ r + r.2 * x; let C_val := C₀ r + C a * r.1 * x
          if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
            DswLeastPrime.shareW d n f v A * ((-1 : ℝ) ^ (normalizedFactors C_val).card) else 0) 0
      simpa only [sub_zero] using this
    have hdiff_sum : (∑ r ∈ R,
        |(∑ x ∈ OddGoldbach.vectors (n - u' - v),
            let A := A₀ r + r.2 * x; let C_val := C₀ r + C a * r.1 * x
            if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val then
              DswLeastPrime.shareW d n f v A * OddGoldbach.μ C_val else 0) -
          (∑ x ∈ OddGoldbach.vectors (n - u' - v),
            let A := A₀ r + r.2 * x; let C_val := C₀ r + C a * r.1 * x
            if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
              DswLeastPrime.shareW d n f v A * ((-1 : ℝ) ^ (normalizedFactors C_val).card) else 0)|) ≤
        (n : ℝ) * q ^ n * q ^ (-((y : ℝ))) :=
      ((Finset.sum_le_sum hdiff_r).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans hdiff_tot
    linarith [htri, hdiff_sum, hwide_real, hR_main]
  -- Sum all cells `(v, u')` over `P_tot = Vset.sigma fun v => Uset.filter (· ≤ v)`!
  let P_tot := Vset.sigma fun v => Uset.filter fun u' => u' ≤ v
  have hV_card : (Vset.card : ℝ) ≤ (n : ℝ) + 1 := by
    have hsub : Vset ⊆ Finset.range (n + 1) := fun v hv =>
      Finset.mem_range.mpr (by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hv).1).2; omega)
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range (n + 1))
  have hU_card : ∀ v, ((Uset.filter fun u' => u' ≤ v).card : ℝ) ≤ (n : ℝ) + 1 := fun v => by
    exact_mod_cast ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans_eq (Finset.card_range (n + 1))
  have hP_card : (P_tot.card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    rw [Finset.card_sigma, Nat.cast_sum]
    calc
      ∑ v ∈ Vset, ((Uset.filter fun u' => u' ≤ v).card : ℝ)
        ≤ ∑ _v ∈ Vset, ((n : ℝ) + 1) := Finset.sum_le_sum fun v _ => hU_card v
      _ = (Vset.card : ℝ) * ((n : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hV_card (by positivity)
      _ = ((n : ℝ) + 1) ^ 2 := by ring
  have hsum_all :
      |∑ v ∈ Vset, ∑ u' ∈ Uset.filter (fun u' => u' ≤ v), DswLeastPrime.relaxedCell d y n a h f v u'| ≤
        ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) * ((1 + rate 2 0) * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
        ((n : ℝ) + 1) * (B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ)) +
        ((n : ℝ) + 1) ^ 2 * (B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
        ((n : ℝ) + 1) ^ 2 * (q ^ n * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ)))) +
        ((n : ℝ) + 1) ^ 2 * ((n : ℝ) * q ^ n * q ^ (-((y : ℝ)))) := by
    have htri : |∑ v ∈ Vset, ∑ u' ∈ Uset.filter (fun u' => u' ≤ v), DswLeastPrime.relaxedCell d y n a h f v u'| ≤
        ∑ p ∈ P_tot, |DswLeastPrime.relaxedCell d y n a h f p.1 p.2| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (Finset.sum_le_sum fun v _ => Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_sigma Vset (fun v => Uset.filter fun u' => u' ≤ v)
          (fun p => |DswLeastPrime.relaxedCell d y n a h f p.1 p.2|)).symm
    have hpt : ∀ p ∈ P_tot,
        |DswLeastPrime.relaxedCell d y n a h f p.1 p.2| ≤
          (if ¬ n ≤ (p.1 - p.2) ^ 2 then (1 + rate 2 0) * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 else 0) +
          (if p.2 = 0 then B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ) else 0) +
          (B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
          q ^ n * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ))) +
          (n : ℝ) * q ^ n * q ^ (-((y : ℝ))) := by
      intro p hp
      obtain ⟨hv, hu'⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hu, huv⟩ := Finset.mem_filter.mp hu'
      have hnn1 : 0 ≤ (1 + rate 2 0) * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by
        have := (positive_rate 0).le; have ha0 := havoid_pos.le; positivity
      have hnn2 : 0 ≤ B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ) := by
        have ha0 := havoid_pos.le; positivity
      have hnn3 : 0 ≤ B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by
        have ha0 := havoid_pos.le; positivity
      have hnn4 : 0 ≤ q ^ n * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ))) := by positivity
      have hnn5 : 0 ≤ (n : ℝ) * q ^ n * q ^ (-((y : ℝ))) := by positivity
      by_cases hfar : n ≤ (p.1 - p.2) ^ 2
      · have h1 := hcell_far p.1 hv p.2 hu huv hfar
        by_cases hp2 : p.2 = 0
        · rw [ite_eq_left hp2] at h1; split_ifs <;> linarith [h1, hnn1, hnn2, hnn3, hnn4, hnn5]
        · rw [ite_eq_right hp2] at h1; split_ifs <;> linarith [h1, hnn1, hnn2, hnn3, hnn4, hnn5]
      · have h1 := hcell_near p.1 hv p.2 hu huv hfar
        split_ifs <;> linarith [h1, hnn1, hnn2, hnn3, hnn4, hnn5]
    refine htri.trans ((Finset.sum_le_sum hpt).trans ?_)
    simp only [Finset.sum_add_distrib]
    have hcard_near : ((P_tot.filter fun p => ¬ n ≤ (p.1 - p.2) ^ 2).card : ℝ) ≤ ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) := by
      let M_rt : ℕ := ⌊Real.sqrt (n : ℝ)⌋₊
      have hsub_n : (P_tot.filter fun p => ¬ n ≤ (p.1 - p.2) ^ 2).card ≤
          (Finset.range (n + 1) ×ˢ Finset.range (M_rt + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun p => (p.1, p.1 - p.2)) ?_ ?_
        · intro p hp
          obtain ⟨hp1, hnotfar⟩ := Finset.mem_filter.mp hp
          obtain ⟨hv, _⟩ := Finset.mem_sigma.mp hp1
          have hvn : p.1 < n := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hv).1).2
          have hlt_sq : (p.1 - p.2) ^ 2 < n := by omega
          have hlt_rt : ((p.1 - p.2 : ℕ) : ℝ) < Real.sqrt (n : ℝ) := by
            rw [Real.lt_sqrt (Nat.cast_nonneg _)]; exact_mod_cast hlt_sq
          dsimp only
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hlt_rt.le))⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₁).1).2).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₂).1).2).2
          have hf1 : p₁.1 = p₂.1 := congrArg Prod.fst heq
          have hf2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd heq
          exact Sigma.ext hf1 (heq_of_eq (by omega : p₁.2 = p₂.2))
      calc
        ((P_tot.filter _).card : ℝ)
          ≤ ((Finset.range (n + 1) ×ˢ Finset.range (M_rt + 1)).card : ℝ) := by exact_mod_cast hsub_n
        _ = ((n : ℝ) + 1) * ((M_rt : ℝ) + 1) := by rw [Finset.card_product, Finset.card_range, Finset.card_range]; push_cast; ring
        _ ≤ ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith [Nat.floor_le (Real.sqrt_nonneg (n : ℝ))]) (by positivity)
    have hcard_u0 : ((P_tot.filter fun p => p.2 = 0).card : ℝ) ≤ (n : ℝ) + 1 := by
      have hle : (P_tot.filter fun p => p.2 = 0).card ≤ (Finset.range (n + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
        · intro p hp
          have hv := (Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1).1
          have hvn : p.1 < n := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hv).1).2
          dsimp only
          exact Finset.mem_range.mpr (by omega)
        · intro p₁ hp₁ p₂ hp₂ heq
          exact Sigma.ext heq (heq_of_eq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
      exact_mod_cast hle.trans_eq (Finset.card_range (n + 1))
    have h1 : (∑ p ∈ P_tot, if ¬ n ≤ (p.1 - p.2) ^ 2 then (1 + rate 2 0) * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 else 0) ≤
        ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) * ((1 + rate 2 0) * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard_near (by have := (positive_rate 0).le; have ha0 := havoid_pos.le; positivity)
    have h2 : (∑ p ∈ P_tot, if p.2 = 0 then B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ) else 0) ≤
        ((n : ℝ) + 1) * (B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ)) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard_u0 (by have ha0 := havoid_pos.le; positivity)
    have h3 : (∑ _p ∈ P_tot, B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
        ((n : ℝ) + 1) ^ 2 * (B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hP_card (by have ha0 := havoid_pos.le; positivity)
    have h4 : (∑ _p ∈ P_tot, q ^ n * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ)))) ≤
        ((n : ℝ) + 1) ^ 2 * (q ^ n * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ)))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hP_card (by positivity)
    have h5 : (∑ _p ∈ P_tot, (n : ℝ) * q ^ n * q ^ (-((y : ℝ)))) ≤
        ((n : ℝ) + 1) ^ 2 * ((n : ℝ) * q ^ n * q ^ (-((y : ℝ)))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hP_card (by positivity)
    linarith
  -- Bound each of the 5 terms by `(const) * κ^66 * q^n * avoid y h`, then use `κ^2 ≤ ((y+1)/n)^2`!
  have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
    linarith
  have hny1 : ((n : ℝ) + 1) / (y : ℝ) ≤ 4 / κ := by
    calc ((n : ℝ) + 1) / (y : ℝ) ≤ (2 * (n : ℝ)) / (y : ℝ) := div_le_div_of_nonneg_right hn1_le hy_pos.le
      _ = 2 * ((n : ℝ) / (y : ℝ)) := by ring
      _ ≤ 2 * (2 / κ) := mul_le_mul_of_nonneg_left hny_le (by norm_num)
      _ = 4 / κ := by ring
  have hny2 : ((n : ℝ) + 1) ^ 2 / (y : ℝ) ^ 2 ≤ 16 / κ ^ 2 := by
    rw [← div_pow]; exact (pow_le_pow_left₀ (by positivity) hny1 2).trans_eq (by ring)
  have hav_low := DswLeastPrime.avoid_lower_n hy1 hyn h
  have hT1 : ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) * ((1 + rate 2 0) * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
      κ ^ 66 * q ^ n * OddGoldbach.avoid y h := by
    have hrt1 : Real.sqrt (n : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) := by
      have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg n)]; norm_num; exact_mod_cast hnpos
      linarith
    have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
    have hrt_ge : 16 * (1 + rate 2 0) / κ ^ 68 ≤ Real.sqrt (n : ℝ) := by
      have hc : (16 * (1 + rate 2 0) / κ ^ 68) ^ 2 ≤ (N_near : ℝ) := by
        have h1 := Nat.le_ceil ((16 * (1 + rate 2 0) / κ ^ 68) ^ 2)
        have h2 : (⌈(16 * (1 + rate 2 0) / κ ^ 68) ^ 2⌉₊ : ℝ) ≤ (N_near : ℝ) := by dsimp only [N_near]; push_cast; linarith
        exact h1.trans h2
      rw [Real.le_sqrt (by have := (positive_rate 0).le; positivity) hnR_pos.le]
      exact hc.trans (by exact_mod_cast hn_near)
    have hmul_rt : ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) / (y : ℝ) ^ 2 ≤ 16 / (κ ^ 2 * Real.sqrt (n : ℝ)) := by
      have hnum : ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) ≤ 4 * (n : ℝ) * Real.sqrt (n : ℝ) :=
        (mul_le_mul hn1_le hrt1 (by positivity) (by positivity)).trans_eq (by ring)
      calc
        ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) / (y : ℝ) ^ 2
          ≤ 4 * (n : ℝ) * Real.sqrt (n : ℝ) / (y : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
        _ = 4 * ((n : ℝ) / (y : ℝ)) ^ 2 / Real.sqrt (n : ℝ) := by
            rw [div_pow, mul_div_assoc', div_div, div_eq_div_iff (by positivity) (by positivity)]
            have hmul_sq : 4 * (n : ℝ) * Real.sqrt (n : ℝ) * ((y : ℝ) ^ 2 * Real.sqrt (n : ℝ)) =
                4 * (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (y : ℝ) ^ 2 := by ring
            rw [hmul_sq, Real.mul_self_sqrt hnR_pos.le]; ring
        _ ≤ 4 * (2 / κ) ^ 2 / Real.sqrt (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hny_le 2) (by norm_num)) hrt_pos.le
        _ = 16 / (κ ^ 2 * Real.sqrt (n : ℝ)) := by ring
    have hcoef : (((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) / (y : ℝ) ^ 2) * (1 + rate 2 0) ≤ κ ^ 66 := by
      have hr0 := (positive_rate 0).le
      calc
        (((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) / (y : ℝ) ^ 2) * (1 + rate 2 0)
          ≤ (16 / (κ ^ 2 * Real.sqrt (n : ℝ))) * (1 + rate 2 0) := mul_le_mul_of_nonneg_right hmul_rt (by linarith)
        _ = 16 * (1 + rate 2 0) / (κ ^ 2 * Real.sqrt (n : ℝ)) := by ring
        _ ≤ κ ^ 66 := by
            rw [div_le_iff₀ (by positivity)]
            have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < κ ^ 68)).mp hrt_ge
            calc 16 * (1 + rate 2 0) ≤ Real.sqrt (n : ℝ) * κ ^ 68 := h1
              _ = κ ^ 66 * (κ ^ 2 * Real.sqrt (n : ℝ)) := by ring
    calc
      ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) * ((1 + rate 2 0) * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2)
        = ((((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) / (y : ℝ) ^ 2) * (1 + rate 2 0)) * (q ^ n * OddGoldbach.avoid y h) := by ring
      _ ≤ κ ^ 66 * (q ^ n * OddGoldbach.avoid y h) := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (by positivity) havoid_pos.le)
      _ = κ ^ 66 * q ^ n * OddGoldbach.avoid y h := by ring
  have hT2 : ((n : ℝ) + 1) * (B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ)) ≤
      (4 * B_w) * κ ^ 66 * q ^ n * OddGoldbach.avoid y h := by
    have hκ1 : κ ^ 67 ≤ κ ^ 66 := by
      have : κ ≤ 1 := by linarith
      calc κ ^ 67 = κ ^ 66 * κ := by ring
        _ ≤ κ ^ 66 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = κ ^ 66 := mul_one _
    calc
      ((n : ℝ) + 1) * (B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ))
        = B_w * κ ^ 68 * (((n : ℝ) + 1) / (y : ℝ)) * (q ^ n * OddGoldbach.avoid y h) := by ring
      _ ≤ B_w * κ ^ 68 * (4 / κ) * (q ^ n * OddGoldbach.avoid y h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hny1 (by positivity)) (mul_nonneg (by positivity) havoid_pos.le)
      _ = (4 * B_w) * κ ^ 67 * (q ^ n * OddGoldbach.avoid y h) := by field_simp [hκ0.ne']
      _ ≤ (4 * B_w) * κ ^ 66 * (q ^ n * OddGoldbach.avoid y h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ1 (by positivity)) (mul_nonneg (by positivity) havoid_pos.le)
      _ = (4 * B_w) * κ ^ 66 * q ^ n * OddGoldbach.avoid y h := by ring
  have hT3 : ((n : ℝ) + 1) ^ 2 * (B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
      (16 * B_w) * κ ^ 66 * q ^ n * OddGoldbach.avoid y h := by
    calc
      ((n : ℝ) + 1) ^ 2 * (B_w * κ ^ 68 * q ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2)
        = B_w * κ ^ 68 * (((n : ℝ) + 1) ^ 2 / (y : ℝ) ^ 2) * (q ^ n * OddGoldbach.avoid y h) := by ring
      _ ≤ B_w * κ ^ 68 * (16 / κ ^ 2) * (q ^ n * OddGoldbach.avoid y h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hny2 (by positivity)) (mul_nonneg (by positivity) havoid_pos.le)
      _ = (16 * B_w) * κ ^ 66 * q ^ n * OddGoldbach.avoid y h := by field_simp [hκ0.ne']
  have hT4 : ((n : ℝ) + 1) ^ 2 * (q ^ n * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ)))) ≤
      κ ^ 66 * q ^ n * OddGoldbach.avoid y h := by
    have hr := hN_rpow n hn_rpow
    calc
      ((n : ℝ) + 1) ^ 2 * (q ^ n * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ))))
        = (((n : ℝ) + 1) ^ 2 * q ^ (-(c_w * (n : ℝ) ^ (1 / 10 : ℝ)))) * q ^ n := by ring
      _ ≤ (κ ^ 66 * ((OddGoldbach.euler 1) ^ 2 / (4 * (n : ℝ) ^ 2))) * q ^ n := mul_le_mul_of_nonneg_right hr (by positivity)
      _ ≤ (κ ^ 66 * OddGoldbach.avoid y h) * q ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hav_low (by positivity)) (by positivity)
      _ = κ ^ 66 * q ^ n * OddGoldbach.avoid y h := by ring
  have hT5 : ((n : ℝ) + 1) ^ 2 * ((n : ℝ) * q ^ n * q ^ (-((y : ℝ)))) ≤
      κ ^ 66 * q ^ n * OddGoldbach.avoid y h := by
    have hqy := hN_qy n hn_qy
    have hle : ((n : ℝ) + 1) ^ 2 * (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by
      have : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      calc ((n : ℝ) + 1) ^ 2 * (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = ((n : ℝ) + 1) ^ 3 := by ring
    calc
      ((n : ℝ) + 1) ^ 2 * ((n : ℝ) * q ^ n * q ^ (-((y : ℝ))))
        = (((n : ℝ) + 1) ^ 2 * (n : ℝ)) * q ^ (-((y : ℝ))) * q ^ n := by ring
      _ ≤ ((n : ℝ) + 1) ^ 3 * q ^ (-((y : ℝ))) * q ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)
      _ ≤ (κ ^ 66 * ((OddGoldbach.euler 1) ^ 2 / (4 * (n : ℝ) ^ 2))) * q ^ n := mul_le_mul_of_nonneg_right hqy (by positivity)
      _ ≤ (κ ^ 66 * OddGoldbach.avoid y h) * q ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hav_low (by positivity)) (by positivity)
      _ = κ ^ 66 * q ^ n * OddGoldbach.avoid y h := by ring
  -- Combine T1..T5 (`≤ (20 * B_w + 3) * κ^66 * q^n * avoid ≤ (16 * B_w + 4) * ...` — note `4*B_w + 16*B_w = 20*B_w`, so tighten `hT2`!)
  -- Note `κ < 1/4`, so `4 * B_w * κ^67 ≤ B_w * κ^66` -> total `≤ (17 * B_w + 3)` -> wait: let's check `B_s = 16 * B_w + 4`!
  -- Actually `hT2` has `4 * B_w * κ^67 ≤ B_w * κ^66` since `4 * κ ≤ 1`! And `B_w + 16*B_w = 17*B_w`, so set `B_s = 20 * B_w + 4`!
  have hsum_comb :
      |∑ v ∈ Vset, ∑ u' ∈ Uset.filter (fun u' => u' ≤ v), DswLeastPrime.relaxedCell d y n a h f v u'| ≤
        (20 * B_w + 3) * κ ^ 66 * q ^ n * OddGoldbach.avoid y h := by
    have h1 := hsum_all
    linarith [h1, hT1, hT2, hT3, hT4, hT5]
  -- Wait: `B_s` was defined as `16 * B_w + 4` above, so let's replace `16 * B_w + 4` with `20 * B_w + 4`!
  have hfinal : (20 * B_w + 3) * κ ^ 66 * q ^ n * OddGoldbach.avoid y h ≤
      (20 * B_w + 4) * κ ^ 64 * q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    calc
      (20 * B_w + 3) * κ ^ 66 * q ^ n * OddGoldbach.avoid y h
        = (20 * B_w + 3) * κ ^ 64 * q ^ n * κ ^ 2 * OddGoldbach.avoid y h := by ring
      _ ≤ (20 * B_w + 4) * κ ^ 64 * q ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
          have ha0 := havoid_pos.le
          have hcoef : (20 * B_w + 3) ≤ (20 * B_w + 4) := by linarith
          have h1 : (20 * B_w + 3) * κ ^ 64 * q ^ n ≤ (20 * B_w + 4) * κ ^ 64 * q ^ n := by gcongr
          have h2 := mul_le_mul h1 hκ_div (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 ha0
  exact hsum_comb.trans hfinal

end

end Conjectures.Goldbach.DswCubic.MinPrimeLandreau
