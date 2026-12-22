import Conjectures.Goldbach.DswStepPerturbedSawinSum.Combinatorics
import Mathlib
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Theta

/- RankLine -/
section
open Finset
noncomputable section
namespace Fruit.Rank.Line

/- Positive columns consist of one distinguished column and the pivot
columns indexed by B. The distinguished column is none in Option B.
At height h the atom indexed by u,k stands for Y^u X^k Z^(h+b-t-k). -/
abbrev Index (B : Type*) := (B →₀ ℕ) × ℕ
abbrev Space (B R : Type*) [Zero R] := Index B →₀ R

variable {B R : Type*} [CommRing R]

def atom (R : Type*) [CommRing R] (u : B →₀ ℕ) (k : ℕ) : Space B R :=
  Finsupp.single (u,k) 1

def inc (i : B) : B →₀ ℕ := Finsupp.single i 1

lemma degree_inc (i : B) : (inc i).degree = 1 := by simp [inc]

lemma test {A C : Module.End R (Space B R)}
    (h : ∀ u k, A (atom R u k) = C (atom R u k)) : A = C := by
  apply Finsupp.lhom_ext
  rintro ⟨u,k⟩ c
  have he : Finsupp.single (u,k) c = c • atom R u k := by
    rw [atom, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, map_smul, h]

def operator (f : (B →₀ ℕ) → ℕ → Space B R) : Module.End R (Space B R) :=
  Finsupp.linearCombination R (fun z => f z.1 z.2)

lemma operator_atom (f : (B →₀ ℕ) → ℕ → Space B R) (u : B →₀ ℕ) (k : ℕ) :
    operator f (atom R u k) = f u k := by
  rw [operator, atom, Finsupp.linearCombination_single, one_smul]

variable [Fintype B]

/- The scalar delta multiplies all Euler terms. Setting it to zero takes
the principal symbol and setting it to one gives the filtered operator. -/
def column (a : B → R) (δ : R) : Option B → Module.End R (Space B R)
  | some i => operator fun u k => atom R (u + inc i) (k+1) -
      a i • atom R (u + inc i) k - (δ * (u i + 1 : R)) • atom R u k
  | none => operator fun u k =>
      (δ * k) • atom R u k - ∑ j : B, atom R (u + inc j) (k+1)

lemma pivot (a : B → R) (δ : R) (i : B) (u : B →₀ ℕ) (k : ℕ) :
    column a δ (some i) (atom R u k) =
      atom R (u + inc i) (k+1) - a i • atom R (u + inc i) k -
        (δ * (u i + 1 : R)) • atom R u k := by
  rw [column, operator_atom]

lemma star (a : B → R) (δ : R) (u : B →₀ ℕ) (k : ℕ) :
    column a δ none (atom R u k) =
      (δ * k) • atom R u k - ∑ j : B, atom R (u + inc j) (k+1) := by
  rw [column, operator_atom]

lemma pivot_comm (a : B → R) (δ : R) (i j : B) :
    Commute (column a δ (some i)) (column a δ (some j)) := by
  by_cases hij : i = j
  · subst j
    exact Commute.refl _
  apply test
  intro u k
  simp only [mul_apply_eq_comp, pivot, map_sub, map_smul,
    Finsupp.add_apply, inc, Finsupp.single_eq_of_ne hij,
    Finsupp.single_eq_of_ne (Ne.symm hij), Nat.add_zero, add_right_comm u (Finsupp.single j 1) (Finsupp.single i 1)]
  module

private lemma pivot_sum (a : B → R) (δ : R) (i : B) (u : B →₀ ℕ) (k : ℕ) :
    column a δ (some i) (∑ j : B, atom R (u + inc j) (k+1)) =
      (∑ j : B, atom R (u + inc i + inc j) (k+1+1)) -
      a i • (∑ j : B, atom R (u + inc i + inc j) (k+1)) -
      (δ * (u i + 1 : R)) • (∑ j : B, atom R (u + inc j) (k+1)) -
      δ • atom R (u + inc i) (k+1) := by
  classical
  have he : (∑ j : B, if i = j then δ • atom R (u + inc j) (k+1) else 0) =
      δ • atom R (u + inc i) (k+1) := by simp
  rw [map_sum, ← he, Finset.smul_sum, Finset.smul_sum, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [pivot, add_right_comm u (inc j) (inc i), Finsupp.add_apply]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    simp only [inc, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
    module
  · simp only [ite_eq_right h, show inc j i = 0 from Finsupp.single_eq_of_ne h, Nat.add_zero, sub_zero]

lemma mixed_comm (a : B → R) (δ : R) (i : B) :
    Commute (column a δ (some i)) (column a δ none) := by
  apply test
  intro u k
  rw [mul_apply_eq_comp, mul_apply_eq_comp, star, map_sub, map_smul, pivot_sum,
    pivot, map_sub, map_sub, map_smul, map_smul, star, star, star, Nat.cast_add, Nat.cast_one]
  module

theorem column_comm (a : B → R) (δ : R) (i j : Option B) :
    Commute (column a δ i) (column a δ j) := by
  cases i with
  | none =>
    cases j with
    | none => exact Commute.refl _
    | some j => exact (mixed_comm a δ j).symm
  | some i =>
    cases j with
    | none => exact mixed_comm a δ i
    | some j => exact pivot_comm a δ i j

open scoped IsMulCommutative in
private def evaluation (a : B → R) (δ : R) :
    {f : MvPolynomial (Option B) R →ₐ[R] Module.End R (Space B R) //
      ∀ j, f (MvPolynomial.X j) = column a δ j} := by
  let S := Algebra.adjoin R (Set.range (column a δ))
  letI : IsMulCommutative S := Algebra.isMulCommutative_adjoin R (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact column_comm a δ i j)
  let g : Option B → S := fun j => ⟨column a δ j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  exact ⟨S.val.comp (MvPolynomial.aeval g),
    fun j => congrArg S.val (MvPolynomial.aeval_X (R := R) g j)⟩

def parameters (a : B → R) (δ : R) :
    MvPolynomial (Option B) R →ₐ[R] Module.End R (Space B R) := (evaluation a δ).val

lemma parameters_X (a : B → R) (δ : R) (j : Option B) :
    parameters a δ (MvPolynomial.X j) = column a δ j :=
  (evaluation a δ).property j

def power (a : B → R) (δ : R) (v : Option B →₀ ℕ) :=
  parameters a δ (MvPolynomial.monomial v 1)

lemma power_zero (a : B → R) (δ : R) : power a δ 0 = 1 := by
  rw [power, MvPolynomial.monomial_zero', map_one, map_one]

lemma power_inc (a : B → R) (δ : R) (v : Option B →₀ ℕ) (j : Option B) :
    power a δ (v + inc j) = column a δ j * power a δ v := by
  rw [power, power, ← parameters_X, ← map_mul, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    one_mul, add_comm v, inc]

/- The bound on k also enforces the empty slice when t=b+1 and h=0. -/
def fits (b t H : ℕ) (z : Index B) : Prop :=
  z.1.degree ≤ H ∧ z.2 + t ≤ z.1.degree + b

def block (B R : Type*) [CommRing R] [Fintype B] (t H : ℕ) : Submodule R (Space B R) :=
  Submodule.span R {x | ∃ (u : B →₀ ℕ) (k : ℕ), fits (Fintype.card B) t H (u,k) ∧ x = atom R u k}

lemma atom_mem {u : B →₀ ℕ} {t H k : ℕ}
    (hu : u.degree ≤ H) (hk : k + t ≤ u.degree + Fintype.card B) :
    atom R u k ∈ block B R t H :=
  Submodule.subset_span ⟨u,k,⟨hu,hk⟩,rfl⟩

lemma block_mono {t H N : ℕ} (h : H ≤ N) : block B R t H ≤ block B R t N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,k,⟨hu,hk⟩,rfl⟩
  exact atom_mem (hu.trans h) hk

lemma map_block (a : B → R) (δ : R) (t H : ℕ) (j : Option B) :
    block B R t H ≤ (block B R t (H+1)).comap (column a δ j) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,k,h,rfl⟩
  change u.degree ≤ H ∧ k+t ≤ u.degree + Fintype.card B at h
  rw [SetLike.mem_coe, Submodule.mem_comap]
  have h0 : atom R u k ∈ block B R t (H+1) := atom_mem (by omega) h.2
  have h1 (i : B) : atom R (u + inc i) (k+1) ∈ block B R t (H+1) := by
    apply atom_mem <;> rw [map_add, degree_inc] <;> omega
  cases j with
  | none =>
    rw [star]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h0) (Submodule.sum_mem _ fun i _ => h1 i)
  | some i =>
    have h2 : atom R (u + inc i) k ∈ block B R t (H+1) := by
      apply atom_mem <;> rw [map_add, degree_inc] <;> omega
    rw [pivot]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (h1 i) (Submodule.smul_mem _ _ h2))
      (Submodule.smul_mem _ _ h0)

theorem symbol (a : B → R) (δ : R) (t H : ℕ) (j : Option B)
    {x : Space B R} (hx : x ∈ block B R t H) :
    column a δ j x - column a 0 j x ∈ block B R t H := by
  let D := column a δ j - column a 0 j
  suffices block B R t H ≤ (block B R t H).comap D from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨u,k,⟨hu,hk⟩,rfl⟩
  change column a δ j (atom R u k) - column a 0 j (atom R u k) ∈ block B R t H
  have h0 : atom R u k ∈ block B R t H := atom_mem hu hk
  cases j with
  | none =>
    rw [star, star, zero_mul, zero_smul, zero_sub, sub_neg_eq_add, sub_add_cancel]
    exact Submodule.smul_mem _ _ h0
  | some i =>
    rw [pivot, pivot, zero_mul, zero_smul, sub_zero, sub_right_comm, sub_self, zero_sub]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ h0)

end Fruit.Rank.Line
end

noncomputable section
namespace Fruit.Rank.Line

variable {B R : Type*} [CommRing R]

lemma peel {u : B →₀ ℕ} (hu : 0 < u.degree) :
    ∃ w i, u = w + inc i := by
  obtain ⟨v,hv,hd⟩ := Finsupp.exists_le_degree_eq u 1 hu
  have he : v ∈ Set.range (fun i : B => Finsupp.single i (1 : ℕ)) := by
    rw [Finsupp.range_single_one]
    exact hd
  obtain ⟨i,rfl⟩ := he
  obtain ⟨w,hw⟩ := le_iff_exists_add'.mp hv
  exact ⟨w,i,hw⟩

lemma cancel_unit {M : Type*} [AddCommGroup M] [Module R M] (W : Submodule R M)
    {c : R} (hc : IsUnit c) {x : M} (h : c • x ∈ W) : x ∈ W := by
  obtain ⟨u,rfl⟩ := hc
  have hy := W.smul_mem (↑(u⁻¹) : R) h
  simpa only [smul_smul, Units.inv_mul, one_smul] using hy

/- Eliminate one point from the moments by multiplying by T minus its node.
This version also works over the integral coefficient ring. -/
lemma moments {M : Type*} [AddCommGroup M] [Module R M] (W : Submodule R M)
    (a : B → R) (sep : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (D : Finset B) (x : B → M)
    (hm : ∀ k < D.card, (∑ i ∈ D, a i ^ k • x i) ∈ W) :
    ∀ i ∈ D, x i ∈ W := by
  classical
  induction D using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i D hi ih =>
    rw [card_insert_of_notMem hi] at hm
    have hh := ih (fun j => (a j - a i) • x j) (by
      intro k hk
      have h := W.sub_mem (hm (k+1) (by omega)) (W.smul_mem (a i) (hm k (by omega)))
      rw [sum_insert hi, sum_insert hi, smul_add, pow_succ', mul_smul,
        show ∀ x y z : M, x+y-(x+z) = y-z by intros; abel, smul_sum, ← sum_sub_distrib] at h
      refine (show (∑ j ∈ D, a j ^ k • (a j - a i) • x j) =
          ∑ j ∈ D, (a j ^ (k+1) • x j - a i • a j ^ k • x j) from ?_).symm ▸ h
      apply sum_congr rfl
      intro j _
      rw [pow_succ]
      module)
    have hd (j : B) (hj : j ∈ D) : x j ∈ W := by
      have hne : j ≠ i := by rintro rfl; exact hi hj
      exact cancel_unit W (sep j i hne) (hh j hj)
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · have he := hm 0 (by omega)
      rw [sum_insert hi] at he
      simp only [pow_zero, one_smul] at he
      have hz := W.sub_mem he (W.sum_mem hd)
      rw [show ∀ x y : M, x + y - y = x by intros; abel] at hz
      exact hz
    · exact hd j hj

variable [Fintype B]

def Nodes (a : B → R) : Prop :=
  (∀ i, IsUnit (a i)) ∧ ∀ i j, i ≠ j → IsUnit (a i - a j)

def seed (E : Finset B) (t : ℕ) (u : B →₀ ℕ) (k : ℕ) : Prop :=
  (u = 0 ∧ k + t ≤ Fintype.card B) ∨ (k = 0 ∧ ∃ i ∈ E, u = inc i)

def generated (a : B → R) (δ : R) (E : Finset B) (t H : ℕ) : Submodule R (Space B R) :=
  Submodule.span R {x | ∃ (v : Option B →₀ ℕ) (u : B →₀ ℕ) (k : ℕ), seed E t u k ∧
    v.degree + u.degree ≤ H ∧ x = power a δ v (atom R u k)}

variable {a : B → R} {δ : R} {E : Finset B} {t H : ℕ}

lemma seed_mem {u : B →₀ ℕ} {k : ℕ} (h : seed E t u k) (hh : u.degree ≤ H) :
    atom R u k ∈ generated a δ E t H := by
  refine Submodule.subset_span ⟨0,u,k,h,?_,?_⟩
  · simpa using hh
  · rw [power_zero, one_apply_eq_self]

lemma generated_mono {N : ℕ} (h : H ≤ N) : generated a δ E t H ≤ generated a δ E t N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,u,k,hs,hv,rfl⟩
  exact Submodule.subset_span ⟨v,u,k,hs,hv.trans h,rfl⟩

lemma generated_step (j : Option B) :
    generated a δ E t H ≤ (generated a δ E t (H+1)).comap (column a δ j) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,u,k,hs,hv,rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  refine Submodule.subset_span ⟨v+inc j,u,k,hs,?_,?_⟩
  · rw [map_add, degree_inc]
    omega
  · rw [power_inc, mul_apply_eq_comp]

lemma power_block (a : B → R) (δ : R) (v : Option B →₀ ℕ)
    {x : Space B R} (hx : x ∈ block B R t H) :
    power a δ v x ∈ block B R t (v.degree + H) := by
  induction hd : v.degree generalizing v with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff _).mp hd, power_zero, one_apply_eq_self, zero_add]
    exact hx
  | succ n ih =>
    obtain ⟨w,i,rfl⟩ := peel (show 0 < v.degree by omega)
    rw [map_add, degree_inc] at hd
    rw [power_inc, mul_apply_eq_comp, Nat.succ_add]
    exact map_block a δ t _ i (ih w (by omega))

theorem generated_le (a : B → R) (δ : R) (E : Finset B)
    (ht : t ≤ Fintype.card B + 1) (H : ℕ) :
    generated a δ E t H ≤ block B R t H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,u,k,hs,hv,rfl⟩
  apply block_mono hv
  apply power_block
  apply atom_mem le_rfl
  rcases hs with ⟨rfl,hk⟩ | ⟨rfl,i,_,rfl⟩
  · simpa using hk
  · rw [degree_inc]
    omega

/- At height H+1 we know every lower monomial and all its column images. -/
structure Step (a : B → R) (t H : ℕ) (W : Submodule R (Space B R)) : Prop where
  pivot_step : ∀ (u : B →₀ ℕ) (k : ℕ), u.degree ≤ H → k+t ≤ u.degree + Fintype.card B →
    ∀ i, atom R (u + inc i) (k+1) - a i • atom R (u + inc i) k ∈ W
  star_step : ∀ (u : B →₀ ℕ) (k : ℕ), u.degree ≤ H → k+t ≤ u.degree + Fintype.card B →
    (∑ j : B, atom R (u + inc j) (k+1)) ∈ W

lemma step_of_block (hw : block B R t H ≤ generated a δ E t H) :
    Step a t H (generated a δ E t (H+1)) := by
  let W := generated a δ E t (H+1)
  constructor
  · intro u k hu hk i
    have h := hw (atom_mem hu hk)
    have h1 : column a δ (some i) (atom R u k) ∈ W := generated_step _ h
    rw [pivot] at h1
    have h2 : atom R u k ∈ W := generated_mono (by omega : H ≤ H+1) h
    simpa only [sub_add_cancel] using W.add_mem h1 (W.smul_mem (δ * (u i + 1 : R)) h2)
  · intro u k hu hk
    have h := hw (atom_mem hu hk)
    have h1 : column a δ none (atom R u k) ∈ W := generated_step _ h
    rw [star] at h1
    have h2 : atom R u k ∈ W := generated_mono (by omega : H ≤ H+1) h
    simpa only [sub_sub_cancel] using W.sub_mem (W.smul_mem (δ * k) h2) h1

variable {W : Submodule R (Space B R)}

lemma Step.reduce (hs : Step a t H W) (u : B →₀ ℕ) (hu : u.degree ≤ H) (i : B)
    (k : ℕ) (hk : k+t ≤ u.degree + 1 + Fintype.card B) :
    atom R (u+inc i) k - a i ^ k • atom R (u+inc i) 0 ∈ W := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := W.add_mem (hs.pivot_step u k hu (by omega) i)
      (W.smul_mem (a i) (ih (by omega)))
    rw [smul_sub, show ∀ x y z : Space B R, x-y+(y-z) = x-z by intros; abel,
      ← mul_smul, ← pow_succ'] at h
    exact h

lemma Step.first (hs : Step a t H W) (ha : Nodes a) (E : Finset B)
    (he : t ≤ E.card + 1)
    (hx : ∀ i ∈ E, atom R (inc i) 0 ∈ W) (i : B) :
    atom R (inc i) 0 ∈ W := by
  classical
  let D := univ \ E
  have hd : D.card = Fintype.card B - E.card := by
    rw [show D = univ \ E from rfl, card_sdiff_of_subset (subset_univ E), card_univ]
  have ht := Finset.card_le_univ E
  have hm (k : ℕ) (hk : k < D.card) :
      (∑ j ∈ D, a j ^ k • a j • atom R (inc j) 0) ∈ W := by
    have h := hs.star_step 0 k (by simp) (by rw [map_zero]; omega)
    have hv : (∑ j : B, (atom R (0+inc j) (k+1) -
        a j ^ (k+1) • atom R (0+inc j) 0)) ∈ W :=
      W.sum_mem fun j _ => hs.reduce 0 (by simp) j (k+1) (by rw [map_zero]; omega)
    simp only [zero_add] at h hv
    rw [sum_sub_distrib] at hv
    have hw := W.sub_mem h hv
    rw [sub_sub_cancel, ← sum_sdiff (subset_univ E)] at hw
    have hw' := W.sub_mem hw (W.sum_mem fun j hj => W.smul_mem (a j ^ (k+1)) (hx j hj))
    rw [show ∀ x y : Space B R, x + y - y = x by intros; abel] at hw'
    simpa only [pow_succ, mul_smul] using hw'
  by_cases hi : i ∈ E
  · exact hx i hi
  · exact cancel_unit W (ha.1 i)
      (moments W a ha.2 D (fun j => a j • atom R (inc j) 0) hm i
        (mem_sdiff.mpr ⟨mem_univ i, hi⟩))

lemma Step.higher (hs : Step a t H W) (ha : Nodes a) (ht : t ≤ Fintype.card B + 1)
    (u : B →₀ ℕ) (hu : u.degree ≤ H) (hp : 0 < u.degree) (i : B) :
    atom R (u+inc i) 0 ∈ W := by
  classical
  obtain ⟨w,j,rfl⟩ := peel hp
  rw [map_add, degree_inc] at hu hp
  have h (l : B) := hs.pivot_step (w+inc j) 0
    (by rw [map_add, degree_inc]; omega) (by rw [map_add, degree_inc]; omega) l
  have hm (l : B) (hl : l ≠ j) : atom R (w+inc j+inc l) 0 ∈ W := by
    have hh := hs.pivot_step (w+inc l) 0
      (by rw [map_add, degree_inc]; omega) (by rw [map_add, degree_inc]; omega) j
    rw [add_right_comm w (inc l) (inc j)] at hh
    apply cancel_unit W (ha.2 l j hl)
    rw [sub_smul]
    simpa only [show ∀ x y z : Space B R, x-y-(x-z) = z-y by intros; abel] using
      W.sub_mem hh (h l)
  by_cases hi : i = j
  · subst i
    have hw := hs.star_step (w+inc j) 0
      (by rw [map_add, degree_inc]; omega) (by rw [map_add, degree_inc]; omega)
    rw [← sum_erase_add _ _ (mem_univ j)] at hw
    have hv : (∑ l ∈ univ.erase j, atom R (w+inc j+inc l) 1) ∈ W := by
      apply W.sum_mem
      intro l hl
      simpa only [sub_add_cancel] using
        W.add_mem (h l) (W.smul_mem (a l) (hm l (mem_erase.mp hl).1))
    have hz := W.sub_mem hw hv
    rw [show ∀ x y : Space B R, x + y - x = y by intros; abel] at hz
    exact cancel_unit W (ha.1 j) (by simpa only [sub_sub_cancel] using W.sub_mem hz (h j))
  · exact hm i hi

theorem block_eq (a : B → R) (δ : R) (ha : Nodes a) (E : Finset B) (t H : ℕ)
    (ht : t ≤ Fintype.card B + 1) (he : t ≤ E.card + 1) :
    block B R t H = generated a δ E t H := by
  apply le_antisymm _ (generated_le a δ E ht H)
  induction H with
  | zero =>
    apply Submodule.span_le.mpr
    rintro _ ⟨u,k,h,rfl⟩
    change u.degree ≤ 0 ∧ k+t ≤ u.degree + Fintype.card B at h
    obtain rfl := (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h.1)
    exact seed_mem (Or.inl ⟨rfl,by simpa using h.2⟩) h.1
  | succ H ih =>
    have hs := step_of_block ih
    let W := generated a δ E t (H+1)
    apply Submodule.span_le.mpr
    rintro _ ⟨u,k,h,rfl⟩
    change u.degree ≤ H+1 ∧ k+t ≤ u.degree + Fintype.card B at h
    by_cases hu : u.degree ≤ H
    · exact generated_mono (by omega : H ≤ H+1) (ih (atom_mem hu h.2))
    obtain ⟨w,i,rfl⟩ := peel (show 0 < u.degree by omega)
    rw [map_add, degree_inc] at h hu
    have h0 : atom R (w+inc i) 0 ∈ W := by
      by_cases hw : w.degree = 0
      · obtain rfl := (Finsupp.degree_eq_zero_iff _).mp hw
        rw [zero_add]
        apply hs.first ha E (by omega)
        intro j hj
        exact seed_mem (Or.inr ⟨rfl,j,hj,rfl⟩) (by rw [degree_inc]; omega)
      · exact hs.higher ha ht w (by omega) (by omega) i
    change atom R (w+inc i) k ∈ W
    simpa only [sub_add_cancel] using
      W.add_mem (hs.reduce w (by omega) i k h.2) (W.smul_mem (a i ^ k) h0)

end Fruit.Rank.Line
end
end

/- RankAffine -/
section
open Finset MvPolynomial
noncomputable section
namespace Fruit.Rank

variable {R ι κ : Type*} [CommRing R]

def height (v : ι →₀ ℕ) : ℕ := ∑ i ∈ v.support, v i

lemma bind_height (f : ι → MvPolynomial κ R) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial ι R) : (bind₁ f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro v hv
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  apply le_trans _ (le_totalDegree hv)
  unfold Finsupp.sum
  apply sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (v i) (hf i))

lemma bind_coeff_zero (f : ι → MvPolynomial κ R) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial ι R) (v : κ →₀ ℕ) (h : P.totalDegree < height v) :
    (bind₁ f P).coeff v = 0 :=
  coeff_eq_zero_of_totalDegree_lt ((bind_height f hf P).trans_lt h)

def dilation (p : R) (i : ι) : MvPolynomial ι R := C p * X i

lemma dilate_monomial (p : R) (v : ι →₀ ℕ) (c : R) :
    bind₁ (dilation p) (monomial v c) =
      C (p ^ height v) * monomial v c := by
  rw [bind₁_monomial, monomial_eq]
  simp only [dilation, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum,
    Finsupp.prod, height, map_pow]
  ring

theorem dilate_coeff (p : R) (P : MvPolynomial ι R) (v : ι →₀ ℕ) :
    (bind₁ (dilation p) P).coeff v = p ^ height v * P.coeff v := by
  classical
  conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
  rw [sum_eq_single v]
  · rw [dilate_monomial, coeff_C_mul, coeff_monomial, ite_eq_left rfl]
  · intro u _ hu
    rw [dilate_monomial, coeff_C_mul, coeff_monomial, ite_eq_right hu, mul_zero]
  · intro h
    have hz : P.coeff v = 0 := by simpa only [mem_support_iff, not_not] using h
    simp [hz]

lemma dilate_injective [IsDomain R] {p : R} (hp : p ≠ 0) :
    Function.Injective (bind₁ (dilation (ι := ι) p)) := by
  intro P Q h
  ext v
  have he := congrArg (fun F : MvPolynomial ι R => F.coeff v) h
  rw [dilate_coeff, dilate_coeff] at he
  exact mul_left_cancel₀ (pow_ne_zero _ hp) he

variable [Fintype κ]

def affine (p : R) (c : ι → R) (M : ι → κ → R) (i : ι) : MvPolynomial κ R :=
  C (c i) + ∑ j, C (p * M i j) * X j

lemma affine_height [Nontrivial R] (p : R) (c : ι → R) (M : ι → κ → R) (i : ι) :
    (affine p c M i).totalDegree ≤ 1 := by
  unfold affine
  apply (totalDegree_add _ _).trans
  rw [totalDegree_C]
  apply max_le (by omega)
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, totalDegree_X, zero_add]

lemma affine_factor (p : R) (c : ι → R) (M : ι → κ → R) (P : MvPolynomial ι R) :
    bind₁ (affine p c M) P = bind₁ (dilation p) (bind₁ (affine 1 c M) P) := by
  rw [bind₁_bind₁]
  congr 2
  funext i
  simp only [affine, map_add, bind₁_C_right, map_sum, map_mul, bind₁_X_right,
    dilation, one_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem affine_coeff (p : R) (c : ι → R) (M : ι → κ → R) (P : MvPolynomial ι R)
    (v : κ →₀ ℕ) :
    (bind₁ (affine p c M) P).coeff v =
      p ^ height v * (bind₁ (affine 1 c M) P).coeff v := by
  rw [affine_factor, dilate_coeff]

theorem affine_order [Nontrivial R] (p : R) (c : ι → R) (M : ι → κ → R)
    (P : MvPolynomial ι R) (v : κ →₀ ℕ) (hv : (bind₁ (affine p c M) P).coeff v ≠ 0) :
    height v ≤ P.totalDegree ∧ p ^ height v ∣ (bind₁ (affine p c M) P).coeff v := by
  constructor
  · exact le_of_not_gt fun h => hv (bind_coeff_zero _ (affine_height p c M) P v h)
  · exact ⟨_, affine_coeff p c M P v⟩

theorem affine_injective [IsDomain R] {p : R} (hp : p ≠ 0) (c : ι → R) (M : ι → κ → R)
    (back : κ → MvPolynomial ι R) (h : ∀ i, bind₁ back (affine 1 c M i) = X i) :
    Function.Injective (bind₁ (affine p c M)) := by
  intro P Q he
  rw [affine_factor p c M P, affine_factor p c M Q] at he
  have hu := dilate_injective hp he
  have hv := congrArg (bind₁ back) hu
  simpa only [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply] using hv

lemma affine_parameter [Fintype ι] [DecidableEq ι]
    (c : ι → R) (M : ι → κ → R) (N : κ → ι → R)
    (h : ∀ i l, ∑ j, M i j * N j l = if i = l then 1 else 0) (i : ι) :
    bind₁ (fun j => ∑ l, C (N j l) * (X l - C (c l))) (affine 1 c M i) = X i := by
  simp only [affine, map_add, bind₁_C_right, map_sum, map_mul, bind₁_X_right,
    one_mul]
  simp_rw [mul_sum, ← mul_assoc, ← map_mul]
  rw [sum_comm]
  simp_rw [← sum_mul, ← map_sum, h]
  simp [apply_ite C, ite_mul]

theorem affine_injective_of_matrix [IsDomain R] [Fintype ι] [DecidableEq ι]
    {p : R} (hp : p ≠ 0) (c : ι → R) (M : ι → κ → R) (N : κ → ι → R)
    (h : ∀ i l, ∑ j, M i j * N j l = if i = l then 1 else 0) :
    Function.Injective (bind₁ (affine p c M)) :=
  affine_injective hp c M _ (affine_parameter c M N h)

lemma affine_of_degree (P : MvPolynomial κ R) (hp : P.totalDegree ≤ 1) :
    P = C (P.coeff 0) + ∑ j, C (P.coeff (Finsupp.single j 1)) * X j := by
  classical
  ext v
  have hh : (∑ j, C (P.coeff (Finsupp.single j 1)) * X j : MvPolynomial κ R).coeff v =
      ∑ j, if Finsupp.single j 1 = v then P.coeff (Finsupp.single j 1) else 0 := by
    rw [coeff_sum]
    apply sum_congr rfl
    intro j _
    rw [coeff_C_mul, coeff_X]
    split <;> simp
  rw [show ∀ A B : MvPolynomial κ R, (A+B).coeff v = A.coeff v + B.coeff v from
    fun _ _ => map_add (coeffAddMonoidHom v) _ _, hh, coeff_C]
  by_cases hv : v = 0
  · subst v
    simp
  rw [ite_eq_right (Ne.symm hv), zero_add]
  by_cases hone : v.degree = 1
  · have hr : v ∈ Set.range (fun j : κ => Finsupp.single j (1 : ℕ)) := by
      rw [Finsupp.range_single_one]
      exact hone
    obtain ⟨j, rfl⟩ := hr
    rw [sum_eq_single j]
    · simp
    · intro l _ hne
      rw [ite_eq_right]
      intro he
      have := DFunLike.congr_fun he l
      simp [Finsupp.single_eq_of_ne hne] at this
    · simp
  · have hpv : 1 < v.degree := by
      have hz : v.degree ≠ 0 := by simpa only [Ne, Finsupp.degree_eq_zero_iff] using hv
      omega
    rw [coeff_eq_zero_of_totalDegree_lt (hp.trans_lt hpv)]
    symm
    apply sum_eq_zero
    intro i _
    apply ite_eq_right
    rintro rfl
    simp at hone

theorem shifted_entry [Nontrivial R] {e e' : ℕ}
    (p : R) (c : ι → R) (M : ι → κ → R) (P : MvPolynomial ι R)
    (A : MvPolynomial κ R) (ha : A.totalDegree + e' ≤ e)
    (v : κ →₀ ℕ) (h : (bind₁ (affine p c M) P * A).coeff v ≠ 0) :
    height v + e' ≤ P.totalDegree + e := by
  have h0 : height v ≤ (bind₁ (affine p c M) P * A).totalDegree :=
    le_totalDegree (mem_support_iff.mpr h)
  have h1 := totalDegree_mul (bind₁ (affine p c M) P) A
  have h2 := bind_height _ (affine_height p c M) P
  omega

omit [Fintype κ] in
lemma zero_above_shift {e e' : ℕ} {A : MvPolynomial κ R} (he : e < e')
    (ha : ∀ v, A.coeff v ≠ 0 → height v + e' ≤ e) : A = 0 := by
  ext v
  by_contra hh
  have hn : A.coeff v ≠ 0 := by simpa using hh
  have := ha v hn
  omega

theorem one_shift (A : MvPolynomial κ R)
    (ha : ∀ v, A.coeff v ≠ 0 → height v ≤ 1) :
    A = C (A.coeff 0) + ∑ j, C (A.coeff (Finsupp.single j 1)) * X j := by
  apply affine_of_degree
  unfold totalDegree
  apply Finset.sup_le
  intro v hv
  exact ha v (mem_support_iff.mp hv)

def price (h : ℕ) : ℕ := (11*h+19)/20

lemma price_le (h : ℕ) : price h ≤ h := by unfold price; omega

lemma price_add (i j : ℕ) : price (i+j) ≤ price i + price j := by
  unfold price
  omega

def Paid (p : R) (e : ℕ) (A : MvPolynomial κ R) : Prop :=
  ∀ v, p ^ price (height v + e) ∣ A.coeff v

theorem paid_affine (p : R) (c : ι → R) (M : ι → κ → R) (P : MvPolynomial ι R) :
    Paid p 0 (bind₁ (affine p c M) P) := by
  intro v
  rw [Nat.add_zero, affine_coeff]
  exact dvd_mul_of_dvd_left (pow_dvd_pow p (price_le _)) _

omit [Fintype κ] in
theorem Paid.mul {p : R} {e e' : ℕ} {A B : MvPolynomial κ R}
    (ha : Paid p e A) (hb : Paid p e' B) : Paid p (e+e') (A * B) := by
  classical
  intro v
  rw [MvPolynomial.coeff_mul]
  apply Finset.dvd_sum
  intro u hu
  have he : u.1 + u.2 = v := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
  have hdeg : height v = height u.1 + height u.2 := by
    rw [← he]
    exact map_add Finsupp.degree _ _
  rw [hdeg, add_add_add_comm]
  refine dvd_trans (pow_dvd_pow p (price_add _ _)) ?_
  rw [pow_add]
  exact mul_dvd_mul (ha _) (hb _)

theorem Paid.apply_parameter {p : R} {e : ℕ} {A : MvPolynomial κ R}
    (ha : Paid p e A) (c : ι → R) (M : ι → κ → R) (P : MvPolynomial ι R) :
    Paid p e (bind₁ (affine p c M) P * A) := by
  simpa only [zero_add] using (paid_affine p c M P).mul ha

omit [Fintype κ] in
theorem paid_tensor {p : R} {I : Type*} (s : Finset I) (e : I → ℕ)
    (A : I → MvPolynomial κ R) (ha : ∀ i ∈ s, Paid p (e i) (A i)) :
    Paid p (∑ i ∈ s, e i) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, prod_empty]
    intro v
    by_cases hv : v = 0
    · subst v
      simp [height, price]
    · simp [MvPolynomial.coeff_one, Ne.symm hv]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (ha i (mem_insert_self _ _)).mul (ih fun j hj => ha j (mem_insert_of_mem hj))

section Completion

open Filter Topology

variable {O I : Type*} [NormedCommRing O] [CompleteSpace O] [NonarchimedeanAddGroup O]

/- All coefficients lie in the unit ball of the integral coefficient ring.
The summability estimate works for both a row of the substitution matrix
and that row divided by its prescribed output factor. -/
lemma summable_row (hO : ∀ a : O, ‖a‖ ≤ 1) {x : I → O}
    (hx : Tendsto x cofinite (𝓝 0)) (f : I → O) :
    Summable (fun i => x i * f i) := by
  apply (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mpr
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp hx)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hO _))

lemma sum_preserves_factor (hO : ∀ a : O, ‖a‖ ≤ 1) {x : I → O}
    (hx : Tendsto x cofinite (𝓝 0)) {f : I → O} {z : O} (hf : ∀ i, z ∣ f i) :
    z ∣ ∑' i, x i * f i := by
  choose g hg using hf
  refine ⟨∑' i, x i * g i, ?_⟩
  rw [← (summable_row hO hx g).tsum_mul_left]
  apply tsum_congr
  intro i
  rw [hg, mul_left_comm]

lemma price_tendsto (e : ℕ) :
    Tendsto (fun v : κ →₀ ℕ => price (height v + e)) cofinite atTop := by
  apply tendsto_atTop.2
  intro n
  rw [eventually_cofinite]
  apply (Finsupp.finite_of_degree_lt (σ := κ) (20*n)).subset
  intro v hv
  change ¬n ≤ price (height v + e) at hv
  change height v < 20*n
  unfold price at hv
  omega

variable [NormOneClass O]

omit [CompleteSpace O] [NonarchimedeanAddGroup O] in
lemma paid_decay (hO : ∀ a : O, ‖a‖ ≤ 1) {p : O} (hp : ‖p‖ < 1)
    {F : (κ →₀ ℕ) → O} {e : ℕ} (hf : ∀ v, p ^ price (height v + e) ∣ F v) :
    Tendsto F cofinite (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg p) hp).comp (price_tendsto e))
  obtain ⟨a,ha⟩ := hf v
  rw [ha]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hO a)).trans
    (norm_pow_le _ _))

def action (A : I → MvPolynomial κ O) (x : I → O) (v : κ →₀ ℕ) : O :=
  ∑' i, x i * (A i).coeff v

theorem paid_action (hO : ∀ a : O, ‖a‖ ≤ 1) {p : O} (hp : ‖p‖ < 1)
    {x : I → O} (hx : Tendsto x cofinite (𝓝 0)) {e : ℕ}
    {A : I → MvPolynomial κ O} (ha : ∀ i, Paid p e (A i)) :
    (∀ v, HasSum (fun i => x i * (A i).coeff v) (action A x v)) ∧
    (∀ v, p ^ price (height v + e) ∣ action A x v) ∧
    Tendsto (action A x) cofinite (𝓝 0) := by
  have hf : ∀ v, p ^ price (height v + e) ∣ action A x v :=
    fun v => sum_preserves_factor hO hx (f := fun i => (A i).coeff v) (fun i => ha i v)
  exact ⟨fun v => (summable_row hO hx (fun i => (A i).coeff v)).hasSum,
    hf, paid_decay hO hp hf⟩

theorem affine_action (hO : ∀ a : O, ‖a‖ ≤ 1) {p : O} (hp : ‖p‖ < 1)
    (c : ι → O) (M : ι → κ → O) {x : (ι →₀ ℕ) → O}
    (hx : Tendsto x cofinite (𝓝 0)) :
    let A := fun u : ι →₀ ℕ => bind₁ (affine p c M) (monomial u 1)
    (∀ v, HasSum (fun u => x u * (A u).coeff v) (action A x v)) ∧
    (∀ v, p ^ height v ∣ action A x v) ∧ Tendsto (action A x) cofinite (𝓝 0) := by
  intro A
  have hh := paid_action hO hp hx (A := A)
    (fun u => paid_affine p c M (monomial u 1))
  refine ⟨hh.1, ?_, hh.2.2⟩
  intro v
  apply sum_preserves_factor hO hx (f := fun u => (A u).coeff v)
  intro u
  exact ⟨_, affine_coeff p c M (monomial u 1) v⟩

end Completion

lemma conjugation_rate {p i : ℕ} (hp : 5 ≤ p) (hi : 1 ≤ i) :
    20 * i + 25 ≤ 9 * p ^ i := by
  induction i, hi using Nat.le_induction with
  | base => rw [pow_one]; omega
  | succ i hi ih =>
    have h := Nat.mul_le_mul_left (p^i) hp
    rw [pow_succ]
    omega

end Fruit.Rank

namespace Fruit

abbrev factorialOrder (p u : ℕ) := multiplicity p u.factorial

namespace Rank

lemma factorial_cost {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (u : ℕ) :
    4 * factorialOrder p u ≤ u := by
  by_cases hu : u = 0
  · subst u
    simp [factorialOrder]
  exact (Nat.mul_le_mul_right _ (by omega : 4 ≤ p-1)).trans
    (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hu).le

theorem exponential_cost {p i : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hi : 1 ≤ i) (u : ℕ) :
    11 * (u * p^i) + 20 * factorialOrder p u ≤ 20 * (u * (p^i-1-i)) := by
  have hr := conjugation_rate hp hi
  have he : p^i-1-i+(1+i) = p^i := by omega
  have h1 := Nat.mul_le_mul_left u hr
  have h2 := congrArg (fun t => u*t) he
  have h3 := factorial_cost hp u
  nlinarith only [h1,h2,h3]

theorem slope_room {s : ℕ} (hs : 8 < s) : 10*(s+3) < 11*(s+2) := by omega

theorem affine_koszul_range {r b h t i : ℕ} (hb : b ≤ r)
    (hh : h ≤ r-b) (ht : t ≤ r)
    (hi : (i = 0 ∧ t ≤ h) ∨ (i = b ∧ h+b+1 ≤ t)) :
    i ≤ t ∧ t-i ≤ r-b := by omega

end Rank
end Fruit
end
end

/- RankCoordinates -/
section
open MvPolynomial Finset
open scoped Classical
noncomputable section
namespace Fruit.Rank.Chart

/- Ordinary variables in order are the multipliers, the pivot columns,
the distinguished positive column and the extra column. In the reduced
coordinates they stand for the multipliers, the L coordinates, X and Z. -/
abbrev Axis (B : Type*) := B ⊕ B ⊕ Bool
abbrev RingOf (B R : Type*) [CommRing R] := MvPolynomial (Axis B) R

variable {B R : Type*} [Fintype B] [CommRing R]

def y (i : B) : Axis B := Sum.inl i
def l (i : B) : Axis B := Sum.inr (Sum.inl i)
def x (B : Type*) : Axis B := Sum.inr (Sum.inr true)
def z (B : Type*) : Axis B := Sum.inr (Sum.inr false)

/- P is the matrix of the pivot columns after rescaling each by s.
The coefficient of the original pivot i is P k i divided by s i. -/
structure Frame (B R : Type*) [Fintype B] [CommRing R] where
  P : B → B → R
  Q : B → B → R
  s : B → Rˣ
  a : B → R
  pq : ∀ i j, ∑ k, P i k * Q k j = if i = j then 1 else 0
  qp : ∀ i j, ∑ k, Q i k * P k j = if i = j then 1 else 0

namespace Frame
variable (F : Frame B R)

def old : Axis B → RingOf B R
  | Sum.inl i => ∑ k, C (F.P k i) * X (y k)
  | Sum.inr (Sum.inl i) =>
      C (↑((F.s i)⁻¹) : R) * X (l i) - X (x B) + C (F.a i) * X (z B)
  | Sum.inr (Sum.inr b) => X (Sum.inr (Sum.inr b))

def new : Axis B → RingOf B R
  | Sum.inl k => ∑ i, C (F.Q i k) * X (y i)
  | Sum.inr (Sum.inl i) =>
      C (↑(F.s i) : R) * (X (l i) + X (x B) - C (F.a i) * X (z B))
  | Sum.inr (Sum.inr b) => X (Sum.inr (Sum.inr b))

def potential (B R : Type*) [Fintype B] [CommRing R] : RingOf B R :=
  ∑ i : B, X (y i) * X (l i)

def original : RingOf B R :=
  ∑ k, X (y k) * ∑ i, C (F.P k i) *
    (C (↑((F.s i)⁻¹) : R) * X (l i) - X (x B) + C (F.a i) * X (z B))

def affinePart (j : Axis B) (δ : R) (P : RingOf B R) : RingOf B R :=
  C δ * pderiv j P + pderiv j F.original * P

def eulerPart (j : Axis B) (δ : R) (P : RingOf B R) : RingOf B R :=
  X j * F.affinePart j δ P

/- Construction from the pivot minor A and its inverse D. The distinguished
column gives the unit slopes s. The extra column gives the translated nodes. -/
def ofMinor (A D : B → B → R) (s : B → Rˣ) (d : B → R)
    (h : ∀ i j, ∑ k, A i k * D k j = if i = j then 1 else 0)
    (g : ∀ i j, ∑ k, D i k * A k j = if i = j then 1 else 0) : Frame B R where
  P k i := A k i * ↑(s i)
  Q i k := ↑((s i)⁻¹) * D i k
  s := s
  a i := ↑((s i)⁻¹) * ∑ j, D i j * d j
  pq i j := by
    rw [← h]
    apply sum_congr rfl
    intro k _
    rw [mul_assoc, ← mul_assoc (↑(s k) : R), Units.mul_inv, one_mul]
  qp i j := by
    calc
      _ = (↑((s i)⁻¹) : R) * (∑ k, D i k * A k j) * ↑(s j) := by
        rw [mul_sum, sum_mul]
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by
        rw [g]
        by_cases hij : i = j
        · subst j
          simp
        · simp [hij]

theorem original_expand :
    F.original = ∑ k, X (y k) * ((∑ i, C (F.P k i * ↑((F.s i)⁻¹)) * X (l i)) +
      C (-(∑ i, F.P k i)) * X (x B) + C (∑ i, F.P k i * F.a i) * X (z B)) := by
  rw [original]
  apply sum_congr rfl
  intro k _
  congr 1
  simp only [mul_add, sum_add_distrib, ← mul_assoc,
    ← sum_mul, map_mul, map_neg, map_sum, neg_mul, sub_eq_add_neg]
  rw [mul_neg]

theorem original_tc (tc : B → Option (Option B) → R)
    (hp : ∀ k i, F.P k i * ↑((F.s i)⁻¹) = tc k (some (some i)))
    (hx : ∀ k, -(∑ i, F.P k i) = tc k (some none))
    (hz : ∀ k, (∑ i, F.P k i * F.a i) = tc k none) :
    F.original = ∑ k, X (y k) * ((∑ i, C (tc k (some (some i))) * X (l i)) +
      C (tc k (some none)) * X (x B) + C (tc k none) * X (z B)) := by
  rw [original_expand]
  simp only [hp, hx, hz]

end Frame
end Fruit.Rank.Chart
end
end

/- RankExpand -/
section
open Finset
noncomputable section
namespace Fruit.Rank.Line

/- In the normalized coordinates the linear potential is the sum of y_i L_i.
The first multi-index is the exponent of L and the second is the exponent
of y after removing the common top differential. -/
abbrev RawIndex (B : Type*) := (B →₀ ℕ) × Index B
abbrev Raw (B R : Type*) [Zero R] := RawIndex B →₀ R

variable {B R : Type*} [CommRing R]

def term (R : Type*) [CommRing R] (w u : B →₀ ℕ) (k : ℕ) : Raw B R :=
  Finsupp.single (w,u,k) 1

def insertZero (B R : Type*) [CommRing R] : Space B R →ₗ[R] Raw B R :=
  Finsupp.linearCombination R (fun z : Index B => term R 0 z.1 z.2)

lemma insert_atom (u : B →₀ ℕ) (k : ℕ) :
    insertZero B R (atom R u k) = term R 0 u k := by
  rw [insertZero, atom, Finsupp.linearCombination_single, one_smul]

variable [Fintype B]

def factorial (w u : B →₀ ℕ) : ℕ := ∏ j : B, (u j).descFactorial (w j)

def project (δ : R) : Raw B R →ₗ[R] Space B R :=
  Finsupp.linearCombination R (fun z : RawIndex B =>
    ((-δ)^z.1.degree * (factorial z.1 z.2.1 : R)) • atom R (z.2.1-z.1) z.2.2)

lemma project_term (δ : R) (w u : B →₀ ℕ) (k : ℕ) :
    project δ (term R w u k) =
      ((-δ)^w.degree * (factorial w u : R)) • atom R (u-w) k := by
  rw [project, term, Finsupp.linearCombination_single, one_smul]

lemma project_zero (δ : R) (u : B →₀ ℕ) (k : ℕ) :
    project δ (term R 0 u k) = atom R u k := by
  rw [project_term]
  simp [factorial]

lemma section_project (δ : R) (x : Space B R) : project δ (insertZero B R x) = x := by
  have he : (project δ).comp (insertZero B R) = LinearMap.id := by
    apply test
    intro u k
    rw [LinearMap.comp_apply, insert_atom, project_zero, LinearMap.id_apply]
  exact LinearMap.congr_fun he x

lemma project_overflow (δ : R) {w u : B →₀ ℕ} (hw : ¬w ≤ u) (k : ℕ) :
    project δ (term R w u k) = 0 := by
  classical
  have hi : ∃ i, u i < w i := by
    by_contra! h
    exact hw (Finsupp.le_def.mpr h)
  obtain ⟨i,hi⟩ := hi
  have he : factorial w u = 0 :=
    prod_eq_zero (mem_univ i) (Nat.descFactorial_eq_zero_iff_lt.mpr hi)
  rw [project_term, he, Nat.cast_zero, mul_zero, zero_smul]

lemma factorial_peel (i : B) (w u : B →₀ ℕ) :
    factorial (w+inc i) u = u i * factorial w (u-inc i) := by
  classical
  calc
    _ = ∏ j : B, ((if j = i then u i else 1) * ((u-inc i) j).descFactorial (w j)) := by
      apply prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp only [inc, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
          ite_true]
        cases u i with
        | zero => simp
        | succ n => rw [Nat.succ_descFactorial_succ, Nat.succ_sub_one]
      · simp [inc, hj, Finsupp.single_eq_of_ne hj]
    _ = _ := by rw [prod_mul_distrib, factorial]; simp

lemma project_peel (δ : R) (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    project δ (term R (w+inc i) u k) =
      -(δ * u i) • project δ (term R w (u-inc i) k) := by
  have hs : u-(w+inc i) = u-inc i-w := by
    ext j
    rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.tsub_apply]
    omega
  rw [project_term, project_term, hs, map_add, degree_inc, pow_succ, factorial_peel,
    Nat.cast_mul, smul_smul]
  congr 1
  ring

def relation (δ : R) (i : B) (w u : B →₀ ℕ) (k : ℕ) : Raw B R :=
  term R (w+inc i) u k + (δ * u i) • term R w (u-inc i) k

lemma project_relation (δ : R) (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    project δ (relation δ i w u k) = 0 := by
  rw [relation, map_add, map_smul, project_peel, neg_smul, neg_add_cancel]

def rawBlock (B R : Type*) [CommRing R] [Fintype B] (t H : ℕ) : Submodule R (Raw B R) :=
  Submodule.span R {x | ∃ (w u : B →₀ ℕ) (k : ℕ), u.degree ≤ H ∧
    w.degree + k + t ≤ u.degree + Fintype.card B ∧ x = term R w u k}

def boundaries (B : Type*) [Fintype B] (δ : R) (t H : ℕ) : Submodule R (Raw B R) :=
  Submodule.span R {x | ∃ (i : B) (w u : B →₀ ℕ) (k : ℕ), u.degree ≤ H ∧
    w.degree + 1 + k + t ≤ u.degree + Fintype.card B ∧ x = relation δ i w u k}

variable {t H : ℕ}

omit [Fintype B] in
lemma sub_degree {w u : B →₀ ℕ} (h : w ≤ u) :
    (u-w).degree + w.degree = u.degree := by
  rw [← map_add, tsub_add_cancel_of_le h]

theorem insert_block (B R : Type*) [CommRing R] [Fintype B] (t H : ℕ) :
    block B R t H ≤ (rawBlock B R t H).comap (insertZero B R) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,k,h,rfl⟩
  change u.degree ≤ H ∧ k+t ≤ u.degree + Fintype.card B at h
  rw [SetLike.mem_coe, Submodule.mem_comap, insert_atom]
  exact Submodule.subset_span ⟨0,u,k,h.1,by rw [map_zero, zero_add]; exact h.2,rfl⟩

theorem project_block (δ : R) (t H : ℕ) :
    rawBlock B R t H ≤ (block B R t H).comap (project δ) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,u,k,hu,hk,rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  by_cases h : w ≤ u
  · have hd := sub_degree h
    rw [project_term]
    exact Submodule.smul_mem _ _ (atom_mem (by omega) (by omega))
  · rw [project_overflow δ h]
    exact Submodule.zero_mem _

omit [Fintype B] in
lemma inc_le {u : B →₀ ℕ} {i : B} (hi : u i ≠ 0) : inc i ≤ u := by
  classical
  simpa [inc, Nat.one_le_iff_ne_zero] using hi

lemma relation_mem (δ : R) (i : B) (w u : B →₀ ℕ) (k : ℕ) (hu : u.degree ≤ H)
    (hk : w.degree+1+k+t ≤ u.degree + Fintype.card B) :
    relation δ i w u k ∈ rawBlock B R t H := by
  apply Submodule.add_mem
  · exact Submodule.subset_span ⟨w+inc i,u,k,hu,by rw [map_add, degree_inc]; exact hk,rfl⟩
  · by_cases h : u i = 0
    · rw [h, Nat.cast_zero, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    have hd := sub_degree (inc_le h)
    rw [degree_inc] at hd
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨w,u-inc i,k,by omega,by omega,rfl⟩)

lemma difference_term (δ : R) (w u : B →₀ ℕ) (k : ℕ) (hu : u.degree ≤ H)
    (hk : w.degree+k+t ≤ u.degree + Fintype.card B) :
    term R w u k - insertZero B R (project δ (term R w u k)) ∈ boundaries B δ t H := by
  induction hd : w.degree generalizing w u with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff _).mp hd, project_zero, insert_atom, sub_self]
    exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨w,i,rfl⟩ := peel (show 0 < w.degree by omega)
    rw [map_add, degree_inc] at hd hk
    have hr : relation δ i w u k ∈ boundaries B δ t H :=
      Submodule.subset_span ⟨i,w,u,k,hu,hk,rfl⟩
    rw [relation] at hr
    rw [project_peel, map_smul]
    by_cases h : u i = 0
    · simpa [h] using hr
    have hm := sub_degree (inc_le h)
    rw [degree_inc] at hm
    have hy := ih w (u-inc i) (by omega) (by omega) (by omega)
    have hs := (boundaries B δ t H).sub_mem hr
      ((boundaries B δ t H).smul_mem (δ * u i) hy)
    rw [smul_sub, show ∀ x y z : Raw B R, x+y-(y-z) = x+z by intros; abel] at hs
    rwa [neg_smul, sub_neg_eq_add]

theorem difference (δ : R) {x : Raw B R} (hx : x ∈ rawBlock B R t H) :
    x - insertZero B R (project δ x) ∈ boundaries B δ t H := by
  let D := LinearMap.id - (insertZero B R).comp (project δ)
  suffices rawBlock B R t H ≤ (boundaries B δ t H).comap D from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨w,u,k,hu,hk,rfl⟩
  exact difference_term δ w u k hu hk

theorem kernel (B : Type*) [Fintype B] (δ : R) (t H : ℕ) :
    rawBlock B R t H ⊓ LinearMap.ker (project δ) = boundaries B δ t H := by
  apply le_antisymm
  · intro x hx
    have he := difference δ hx.1
    rw [LinearMap.mem_ker.mp hx.2, map_zero, sub_zero] at he
    exact he
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,w,u,k,hu,hk,rfl⟩
    exact ⟨relation_mem δ i w u k hu hk, LinearMap.mem_ker.mpr (project_relation δ i w u k)⟩

theorem project_range (B : Type*) [Fintype B] (δ : R) (t H : ℕ) :
    (rawBlock B R t H).map (project δ) = block B R t H := by
  apply le_antisymm (Submodule.map_le_iff_le_comap.mpr (project_block δ t H))
  intro x hx
  exact ⟨insertZero B R x, insert_block B R t H hx, section_project δ x⟩

/- Column derivations before passing to the quotient. The pivot coordinate
is L_i + X - a_i Z. The operator drive is y_i + delta times d/dL_i. -/
def mulL (R : Type*) [CommRing R] (i : B) : Module.End R (Raw B R) :=
  Finsupp.linearCombination R (fun z : RawIndex B => term R (z.1+inc i) z.2.1 z.2.2)

def mulX (B R : Type*) [CommRing R] : Module.End R (Raw B R) :=
  Finsupp.linearCombination R (fun z : RawIndex B => term R z.1 z.2.1 (z.2.2+1))

def drive (δ : R) (i : B) (w u : B →₀ ℕ) (k : ℕ) : Raw B R :=
  term R w (u+inc i) k + (δ * w i) • term R (w-inc i) u k

def down (δ : R) (i : B) : Module.End R (Space B R) :=
  operator fun u k => -(δ * u i) • atom R (u-inc i) k

def timesY (R : Type*) [CommRing R] (i : B) : Module.End R (Space B R) :=
  operator fun u k => atom R (u+inc i) k

def timesX (B R : Type*) [CommRing R] : Module.End R (Space B R) :=
  operator fun u k => atom R u (k+1)

omit [Fintype B] in
lemma raw_test {A C : Raw B R →ₗ[R] Space B R}
    (h : ∀ w u k, A (term R w u k) = C (term R w u k)) : A = C := by
  apply Finsupp.lhom_ext
  rintro ⟨w,u,k⟩ c
  have he : Finsupp.single (w,u,k) c = c • term R w u k := by
    rw [term, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, map_smul, h]

lemma project_mulX (δ : R) (x : Raw B R) :
    project δ (mulX B R x) = timesX B R (project δ x) := by
  have he : (project δ).comp (mulX B R) = (timesX B R).comp (project δ) := by
    apply raw_test
    intro w u k
    have hx : mulX B R (term R w u k) = term R w u (k+1) := by
      rw [mulX, term, Finsupp.linearCombination_single, one_smul]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, project_term, project_term,
      map_smul, timesX, operator_atom]
  exact LinearMap.congr_fun he x

lemma factorial_last (i : B) (w u : B →₀ ℕ) :
    factorial (w+inc i) u = (u-w) i * factorial w u := by
  classical
  calc
    _ = ∏ j : B, ((if j = i then (u-w) i else 1) * (u j).descFactorial (w j)) := by
      apply prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [inc, Finsupp.tsub_apply, Nat.descFactorial_succ]
      · simp [inc, hj, Finsupp.single_eq_of_ne hj]
    _ = _ := by rw [prod_mul_distrib, factorial]; simp

lemma project_mulL (δ : R) (i : B) (x : Raw B R) :
    project δ (mulL R i x) = down δ i (project δ x) := by
  have he : (project δ).comp (mulL R i) = (down δ i).comp (project δ) := by
    apply raw_test
    intro w u k
    have hl : mulL R i (term R w u k) = term R (w+inc i) u k := by
      rw [mulL, term, Finsupp.linearCombination_single, one_smul]
    have hs : u-(w+inc i) = u-w-inc i := by
      ext j
      rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.tsub_apply]
      omega
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hl, project_term, project_term,
      map_smul, down, operator_atom, hs, map_add, degree_inc, pow_succ, factorial_last,
      Nat.cast_mul, smul_smul]
    congr 1
    ring
  exact LinearMap.congr_fun he x

private lemma raised_lowered (δ : R) (i : B) (u : B →₀ ℕ) (k : ℕ) :
    timesY R i (down δ i (atom R u k)) = -(δ * u i) • atom R u k := by
  rw [down, operator_atom, map_smul, timesY, operator_atom]
  by_cases hi : u i = 0
  · simp [hi]
  · rw [tsub_add_cancel_of_le (inc_le hi)]

omit [Fintype B] in
lemma drop_inc (u : B →₀ ℕ) (i : B) : u+inc i-inc i = u := by
  ext j
  rw [Finsupp.tsub_apply, Finsupp.add_apply, Nat.add_sub_cancel]

lemma project_drive (δ : R) (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    project δ (drive δ i w u k) = timesY R i (project δ (term R w u k)) := by
  classical
  by_cases hi : w i = 0
  · have hf : factorial w (u+inc i) = factorial w u := by
      apply prod_congr rfl
      intro j _
      by_cases hj : j = i
      · simp [hj, hi]
      · simp [inc, Finsupp.single_eq_of_ne hj]
    have hs : u+inc i-w = u-w+inc i := by
      ext j
      by_cases hj : j = i
      · simp [hj, hi, Finsupp.tsub_apply]
      · simp [inc, Finsupp.single_eq_of_ne hj, Finsupp.tsub_apply]
    rw [drive, hi, Nat.cast_zero, mul_zero, zero_smul, add_zero, project_term, project_term,
      hf, hs, map_smul, timesY, operator_atom]
  obtain ⟨v,rfl⟩ := le_iff_exists_add'.mp (inc_le hi)
  have hl : term R (v+inc i) u k = mulL R i (term R v u k) := by
    symm
    rw [mulL, term, Finsupp.linearCombination_single, one_smul]
  rw [drive, map_add, map_smul, project_peel, hl, project_mulL,
    drop_inc, drop_inc,
    Finsupp.add_apply, Finsupp.add_apply,
    show inc i i = 1 from Finsupp.single_eq_same]
  by_cases hv : v ≤ u
  · have hvi := Finsupp.le_def.mp hv i
    rw [project_term, map_smul, map_smul, raised_lowered, Finsupp.tsub_apply, Nat.cast_sub hvi,
      Nat.cast_add, Nat.cast_add, Nat.cast_one]
    module
  · rw [project_overflow δ hv, smul_zero, smul_zero, zero_add, map_zero, map_zero]

def rawColumn (a : B → R) (δ : R) (j : Option B) : Module.End R (Raw B R) :=
  Finsupp.linearCombination R (fun z : RawIndex B => match j with
    | none => (δ * z.2.2) • term R z.1 z.2.1 z.2.2 -
        ∑ i : B, mulX B R (drive δ i z.1 z.2.1 z.2.2)
    | some i =>
        mulL R i (drive δ i z.1 z.2.1 z.2.2) + mulX B R (drive δ i z.1 z.2.1 z.2.2) -
        a i • drive δ i z.1 z.2.1 z.2.2)

lemma raw_star (a : B → R) (δ : R) (w u : B →₀ ℕ) (k : ℕ) :
    rawColumn a δ none (term R w u k) = (δ*k) • term R w u k -
      ∑ i : B, mulX B R (drive δ i w u k) := by
  rw [rawColumn, term, Finsupp.linearCombination_single, one_smul]
  rfl

lemma raw_pivot (a : B → R) (δ : R) (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    rawColumn a δ (some i) (term R w u k) =
      mulL R i (drive δ i w u k) + mulX B R (drive δ i w u k) -
        a i • drive δ i w u k := by
  rw [rawColumn, term, Finsupp.linearCombination_single, one_smul]

theorem project_column (a : B → R) (δ : R) (j : Option B) (x : Raw B R) :
    project δ (rawColumn a δ j x) = column a δ j (project δ x) := by
  have he : (project δ).comp (rawColumn a δ j) = (column a δ j).comp (project δ) := by
    apply raw_test
    intro w u k
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    cases j with
    | none =>
      rw [raw_star, map_sub, map_sum, map_smul]
      simp only [project_mulX, project_drive, project_term, map_smul, star, timesX, timesY,
        operator_atom, ← Finset.smul_sum]
      module
    | some i =>
      rw [raw_pivot, map_sub, map_add, map_smul, project_mulL, project_mulX, project_drive,
        project_term, map_smul, map_smul, map_smul, map_smul, timesY, operator_atom,
        down, operator_atom, timesX, operator_atom, pivot, drop_inc,
        Finsupp.add_apply, show inc i i = 1 from Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
      module
  exact LinearMap.congr_fun he x

end Fruit.Rank.Line
end
end

/- FiberRow -/
section
open Finset Dwork TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Fiber.Row

open Fruit.Rank.Line

abbrev Key (B : Type) := Fruit.Raw.Index B (Option B)
abbrev Chain (B R : Type) [Zero R] := Key B →₀ R
abbrev Stripped (B R : Type) [Zero R] := ((B →₀ ℕ) × (B →₀ ℕ) × ℕ) →₀ R
abbrev Coeff (B R : Type) := B → Option (Option B) → R

variable {B R : Type} [CommRing R]

def point (R : Type) [CommRing R] (x : Key B) : Chain B R := Finsupp.single x 1

def op (f : Key B → Chain B R) : Module.End R (Chain B R) :=
  Finsupp.linearCombination R f

lemma op_point (f : Key B → Chain B R) (x : Key B) : op f (point R x) = f x := by
  rw [op,point,Finsupp.linearCombination_single,one_smul]

def times (R : Type) [CommRing R] (j : Option (Option B)) :=
  op fun x => point R (Fruit.Raw.raiseX j x)

variable [Fintype B]

def dy (c : Coeff B R) (i : B) :=
  op fun x : Key B => (x.1 i : R) • point R x +
    ∑ j, c i j • point R (Fruit.Raw.shift i j x)

def dx (c : Coeff B R) (j : Option B) :=
  op fun x : Key B => (x.2 j : R) • point R x +
    ∑ i, c i (some j) • point R (Fruit.Raw.shift i (some j) x)

def slice (R : Type) [CommRing R] (t : ℕ) (M : Finset B) (H : ℕ) :
    Submodule R (Chain B R) :=
  Submodule.span R {v | ∃ x, Fruit.Raw.valid t M x ∧ Fruit.Raw.height M x ≤ H ∧ v = point R x}

theorem slice_finite (R : Type) [CommRing R] (t : ℕ) (M : Finset B) (H : ℕ) :
    Module.Finite R (slice R t M H) := by
  apply Module.Finite.span_of_finite
  refine ((Fruit.Raw.valid_finite (J := Option B) t M (H+1)).image (point R)).subset ?_
  rintro _ ⟨x,hx,hh,rfl⟩
  exact ⟨x,⟨hx,Nat.lt_succ_of_le hh⟩,rfl⟩

/-- The full column type has an outer zero column and an inner star column. -/
def pack (M : Finset B) (w u : B →₀ ℕ) (k : ℕ) : Key B :=
  (fun i => u i + if i ∈ M then 0 else 1,fun j => j.elim k w)

def unpack (M : Finset B) (x : Key B) : (B →₀ ℕ) × (B →₀ ℕ) × ℕ :=
  (Finsupp.equivFunOnFinite.symm fun i => x.2 (some i),
   Finsupp.equivFunOnFinite.symm fun i => x.1 i - if i ∈ M then 0 else 1,
   x.2 none)

lemma unpack_pack (M : Finset B) (w u : B →₀ ℕ) (k : ℕ) :
    unpack M (pack M w u k) = (w,u,k) := by
  apply Prod.ext
  · exact Finsupp.ext fun i => rfl
  refine Prod.ext (Finsupp.ext fun i => ?_) rfl
  exact Nat.add_sub_cancel _ _

lemma pack_unpack {x : Key B} {t : ℕ} {M : Finset B} (hx : Fruit.Raw.valid t M x) :
    pack M (unpack M x).1 (unpack M x).2.1 (unpack M x).2.2 = x := by
  apply Prod.ext
  · funext i
    change x.1 i - (if i ∈ M then 0 else 1) + (if i ∈ M then 0 else 1) = _
    apply Nat.sub_add_cancel
    split
    · exact Nat.zero_le _
    · exact hx.1 i ‹_›
  · funext j
    cases j <;> rfl

lemma pack_degree (M : Finset B) (w u : B →₀ ℕ) (k : ℕ) :
    Fruit.Raw.degX (pack M w u k) = w.degree + k := by
  rw [Fruit.Raw.degX,Fintype.sum_option,Finsupp.degree_eq_sum,add_comm]
  rfl

lemma pack_mass (M : Finset B) (w u : B →₀ ℕ) (k : ℕ) :
    Fruit.Raw.mass (pack M w u k) + M.card = u.degree + Fintype.card B := by
  rw [Fruit.Raw.mass,← Fruit.Raw.count_missing,Finsupp.degree_eq_sum,← sum_add_distrib]
  have h (i : B) : (pack M w u k).1 i + (if i ∈ M then 1 else 0) = u i + 1 := by
    by_cases hi : i ∈ M <;> simp [pack,hi]
  simp_rw [h]
  simp [sum_add_distrib]

lemma pack_height (M : Finset B) (w u : B →₀ ℕ) (k : ℕ) :
    Fruit.Raw.height M (pack M w u k) = u.degree := by
  rw [Fruit.Raw.height,pack_mass,Nat.add_sub_cancel]

lemma pack_valid (M : Finset B) (w u : B →₀ ℕ) (k t : ℕ) :
    Fruit.Raw.valid t M (pack M w u k) ↔
      w.degree + k + (t + M.card) ≤ u.degree + Fintype.card B := by
  rw [Fruit.Raw.valid,pack_degree,← pack_mass M w u k]
  have h (i : B) (hi : i ∉ M) : 0 < (pack M w u k).1 i := by simp [pack,hi]
  exact ⟨fun hx => by have := hx.2; omega,fun ht => ⟨h,by omega⟩⟩

def attachRow (M : Finset B) : Stripped B R →ₗ[R] Chain B R :=
  Finsupp.linearCombination R fun z => point R (pack M z.1 z.2.1 z.2.2)

def strip (M : Finset B) : Chain B R →ₗ[R] Stripped B R :=
  Finsupp.linearCombination R fun x => Finsupp.single (unpack M x) 1

omit [Fintype B] in
lemma attach_one (M : Finset B) (w u : B →₀ ℕ) (k : ℕ) :
    attachRow M (Finsupp.single (w,u,k) (1 : R)) = point R (pack M w u k) := by
  rw [attachRow,Finsupp.linearCombination_single,one_smul]

lemma strip_point (M : Finset B) (x : Key B) :
    strip M (point R x) = Finsupp.single (unpack M x) 1 := by
  rw [strip,point,Finsupp.linearCombination_single,one_smul]

theorem strip_attach (M : Finset B) (v : Stripped B R) : strip M (attachRow M v) = v := by
  have he : (strip M).comp (attachRow M) = (LinearMap.id : Module.End R (Stripped B R)) := by
    apply Finsupp.lhom_ext
    rintro ⟨w,u,k⟩ c
    have hc : Finsupp.single (w,u,k) c = c • Finsupp.single (w,u,k) (1 : R) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [hc,map_smul,map_smul,LinearMap.comp_apply,attach_one,strip_point,unpack_pack,
      LinearMap.id_apply]
  exact LinearMap.congr_fun he v

theorem attach_strip {M : Finset B} {t H : ℕ} {v : Chain B R} (hv : v ∈ slice R t M H) :
    attachRow M (strip M v) = v := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,hx,_,rfl⟩ := h
    rw [strip_point,attachRow,Finsupp.linearCombination_single,one_smul,pack_unpack hx]
  | zero => simp
  | add _ _ _ _ ih jh => rw [map_add,map_add,ih,jh]
  | smul _ _ _ ih => rw [map_smul,map_smul,ih]

variable (M : Finset B) (w u : B →₀ ℕ) (k : ℕ)

omit [Fintype B] in
lemma zero_step : Fruit.Raw.raiseX none (pack M w u k) = pack M w u k := by
  apply Prod.ext
  · rfl
  funext j
  simp [Fruit.Raw.raiseX]

omit [Fintype B] in
lemma star_step :
    Fruit.Raw.raiseX (some none) (pack M w u k) = pack M w u (k+1) := by
  apply Prod.ext
  · rfl
  funext j
  cases j <;> simp [Fruit.Raw.raiseX,pack]

omit [Fintype B] in
lemma pivot_step (i : B) :
    Fruit.Raw.raiseX (some (some i)) (pack M w u k) = pack M (w+inc i) u k := by
  apply Prod.ext
  · rfl
  funext j
  cases j <;> simp [Fruit.Raw.raiseX,pack,inc,Finsupp.single_apply,eq_comm]

omit [Fintype B] in
lemma step_same (i : B) (j : Option (Option B)) :
    Fruit.Raw.shift i j (pack M w u k) =
      Fruit.Raw.raiseX j (pack M w (u+inc i) k) := by
  refine Prod.ext ?_ rfl
  funext b
  simp [Fruit.Raw.shift,Fruit.Raw.raiseX,pack,inc,Finsupp.single_apply,add_right_comm,eq_comm]

variable [DecidableEq B]

omit [Fintype B] in
lemma step_erase (i : B) (j : Option (Option B)) (hi : i ∉ M) :
    Fruit.Raw.shift i j (pack (insert i M) w u k) =
      Fruit.Raw.raiseX j (pack M w u k) := by
  refine Prod.ext ?_ rfl
  funext b
  by_cases h : b = i
  · subst b
    simp [Fruit.Raw.shift,Fruit.Raw.raiseX,pack,hi]
  · simp [Fruit.Raw.shift,Fruit.Raw.raiseX,pack,h]

omit [Fintype B] in
lemma lower_erase (i : B) (hi : i ∉ M) (hu : u i ≠ 0) :
    pack (insert i M) w u k = pack M w (u-inc i) k := by
  refine Prod.ext ?_ rfl
  funext b
  by_cases h : b = i
  · subst b
    simp [pack,hi,inc,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hu)]
  · simp [pack,h,inc,Finsupp.single_eq_of_ne h]

lemma dy_insert (c : Coeff B R) (i : B) (hi : i ∉ M) :
    dy c i (point R (pack (insert i M) w u k)) =
      (u i : R) • point R (pack M w (u-inc i) k) +
      ∑ j, c i j • times R j (point R (pack M w u k)) := by
  rw [dy,op_point]
  simp_rw [times,op_point,fun j => step_erase M w u k i j hi]
  have he : (pack (insert i M) w u k).1 i = u i := by simp [pack]
  rw [he]
  by_cases h : u i = 0
  · simp [h]
  · rw [lower_erase M w u k i hi h]

omit [DecidableEq B] in
lemma dx_term (c : Coeff B R) (j : Option B) :
    dx c j (point R (pack M w u k)) =
      ((j.elim k w : ℕ) : R) • point R (pack M w u k) +
      ∑ i, c i (some j) • times R (some j) (point R (pack M w (u+inc i) k)) := by
  rw [dx,op_point]
  simp_rw [times,op_point,step_same]
  rfl

section

variable {p : ℕ} [Fact p.Prime]

def weighted (p : ℕ) [Fact p.Prime] : Chain B ℂ_[p] →ₗ[ℂ_[p]] Fruit.Raw.Space p (Key B) :=
  Finsupp.linearCombination ℂ_[p] fun x => WeightedC0.single x 1

omit [Fintype B] [DecidableEq B] in
lemma weighted_point (x : Key B) :
    weighted p (point ℂ_[p] x) = WeightedC0.single x 1 := by
  rw [weighted,point,Finsupp.linearCombination_single,one_smul]

omit [DecidableEq B] in
theorem weighted_dy (c : Coeff B (Bar p)) (i : B) (x : Key B) :
    weighted p (dy (fun l j => teichLift p (c l j)) i (point ℂ_[p] x)) =
      Fruit.Raw.derivY c i x := by
  simp only [dy,op_point,map_add,map_smul,map_sum,weighted_point,Fruit.Raw.derivY]

omit [DecidableEq B] in
theorem weighted_dx (c : Coeff B (Bar p)) (j : Option B) (x : Key B) :
    weighted p (dx (fun l s => teichLift p (c l s)) j (point ℂ_[p] x)) =
      Fruit.Raw.derivX c j x := by
  simp only [dx,op_point,map_add,map_smul,map_sum,weighted_point,Fruit.Raw.derivX]

end

end Fruit.Fiber.Row
end
end

/- RowCertificate -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Fiber.Row
open Rank.Chart Rank.Line

variable {B R : Type} [Fintype B] [DecidableEq B] [CommRing R]

def matchesFrame (F : Frame B R) (c : Coeff B R) : Prop :=
  (∀ k i, F.P k i * ↑((F.s i)⁻¹) = c k (some (some i))) ∧
  (∀ k, -(∑ i, F.P k i) = c k (some none)) ∧
  ∀ k, (∑ i, F.P k i * F.a i) = c k none

def lineMult (F : Frame B R) : Option (Option B) → Module.End R (Space B R)
  | none => 1
  | some none => timesX B R
  | some (some i) => (↑(F.s i):R) • (down 1 i + timesX B R - F.a i • 1)

/- Only the diagonal blocks of the homotopy enter the trace. The
incidence signs are absorbed into the corresponding components of H. -/
structure Certificate (F : Frame B R) (c : Coeff B R) where
  project : Chain B R →ₗ[R] Space B R
  lift : Space B R →ₗ[R] Chain B R
  H : ℕ → Finset B → B → Module.End R (Chain B R)
  project_mem : ∀ t n v, v ∈ slice R t ∅ n → project v ∈ block B R t n
  lift_mem : ∀ t n w, w ∈ block B R t n → lift w ∈ slice R t ∅ n
  project_lift : ∀ t n w, w ∈ block B R t n → project (lift w) = w
  H_mem : ∀ t M i, i ∉ M → ∀ n v, v ∈ slice R t M n →
    H t M i v ∈ slice R t (insert i M) n
  homotopy : ∀ t M n v, v ∈ slice R t M n →
    v = (if M = ∅ then lift (project v) else 0) +
      (∑ i ∈ M, H t (M.erase i) i (dy c i v)) +
      ∑ i ∈ Mᶜ, dy c i (H t M i v)
  project_dy : ∀ t i n v, v ∈ slice R t {i} n → project (dy c i v) = 0
  project_dx : ∀ t j n v, v ∈ slice R t ∅ n →
    project (dx c j v) = column F.a 1 j (project v)
  project_times : ∀ t j n v, v ∈ slice R (t+1) ∅ n →
    project (times R j v) = lineMult F j (project v)

end Fruit.Fiber.Row
end
end

/- RankBasis -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Rank.Tate

variable {I J K R : Type} [CommRing R]

def unitVec (R : Type) [CommRing R] (i : I) : I →₀ R := Finsupp.single i 1

lemma linear_test {A B : (I →₀ R) →ₗ[R] (J →₀ R)}
    (h : ∀ i, A (unitVec R i) = B (unitVec R i)) : A = B := by
  apply Finsupp.lhom_ext
  intro i r
  have hf : Finsupp.single i r = r • unitVec R i := by
    rw [unitVec, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hf, map_smul, map_smul, h]

lemma lc_unit (f : I → J →₀ R) (i : I) :
    Finsupp.linearCombination R f (unitVec R i) = f i := by
  rw [unitVec, Finsupp.linearCombination_single, one_smul]

def wordWeight (w : I → ℕ) (p : I × (J →₀ ℕ)) : ℕ := w p.1 + p.2.degree

def translate (R : Type) [CommRing R] (j : J) : Module.End R ((I × (J →₀ ℕ)) →₀ R) :=
  Finsupp.linearCombination R (fun q : I × (J →₀ ℕ) => unitVec R (q.1,q.2 + Line.inc j))

lemma translate_unit (R : Type) [CommRing R] (j : J) (e : I) (v : J →₀ ℕ) :
    translate R j (unitVec R (e,v)) = unitVec R (e,v + Line.inc j) := by
  rw [translate, lc_unit]

end Fruit.Rank.Tate

namespace Fruit.Rank.Line
open Fruit.Rank.Tate

variable {B R : Type} [Fintype B] [CommRing R]

def indexWeight (z : Index B) := z.1.degree

def usable (t : ℕ) (z : Index B) := z.2+t ≤ z.1.degree + Fintype.card B

abbrev Generator (E : Finset B) (t : ℕ) := Fin (Fintype.card B + 1 - t) ⊕ ↥E
abbrev Mon (B : Type) := Option B →₀ ℕ
abbrev Source (E : Finset B) (t : ℕ) := Generator E t × Mon B

def generatorShift (E : Finset B) (t : ℕ) : Generator E t → ℕ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

def seedVector (R : Type) [CommRing R] (E : Finset B) (t : ℕ) : Generator E t → Space B R
  | Sum.inl k => atom R 0 k.val
  | Sum.inr i => atom R (inc i.val) 0

def freeAug (a : B → R) (δ : R) (E : Finset B) (t : ℕ) :
    (Source E t →₀ R) →ₗ[R] Space B R :=
  Finsupp.linearCombination R (fun z : Source E t =>
    power a δ z.2 (seedVector R E t z.1))

lemma free_unit (a : B → R) (δ : R) (E : Finset B) (t : ℕ)
    (e : Generator E t) (v : Mon B) :
    freeAug a δ E t (unitVec R (e,v)) = power a δ v (seedVector R E t e) := by
  rw [freeAug, lc_unit]

lemma free_param (a : B → R) (δ : R) (E : Finset B) (t : ℕ) (j : Option B) :
    (freeAug a δ E t).comp (Tate.translate R j) =
      (column a δ j).comp (freeAug a δ E t) := by
  apply linear_test
  rintro ⟨e,v⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, translate_unit, free_unit,
    free_unit, power_inc, mul_apply_eq_comp]

/- In degree zero the constant basis is indexed by the positive columns
themselves. The boundary sends each monomial to the vector of shifted
monomials, with one copy in each generator coordinate. -/
abbrev Columns (B : Type) := Option B × Mon B
abbrev Relations (B : Type) := Unit × Mon B

def colDegree (z : Columns B) : ℕ := z.2.degree
def relDegree (z : Relations B) : ℕ := z.2.degree+1

def diagonal (B R : Type) [Fintype B] [CommRing R] :
    (Relations B →₀ R) →ₗ[R] (Columns B →₀ R) :=
  Finsupp.linearCombination R (fun z : Relations B =>
    ∑ j : Option B, unitVec R (j,z.2+inc j))

lemma diagonal_unit (B R : Type) [Fintype B] [CommRing R] (v : Mon B) :
    diagonal B R (unitVec R ((),v)) =
      ∑ j : Option B, unitVec R (j,v+inc j) := by
  rw [diagonal, lc_unit]

lemma diagonal_param (R : Type) [CommRing R] (j : Option B) :
    (diagonal B R).comp (Tate.translate R j) =
      (Tate.translate R j).comp (diagonal B R) := by
  apply linear_test
  rintro ⟨⟨⟩,v⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, translate_unit, diagonal_unit, diagonal_unit,
    map_sum]
  apply sum_congr rfl
  intro i _
  rw [translate_unit, add_right_comm v (inc j) (inc i)]

end Fruit.Rank.Line
end
end
