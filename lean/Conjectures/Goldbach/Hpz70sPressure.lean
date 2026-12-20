import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

/- Motivated by the edge allocation question in section 4 of Le Cao,
   SHIFTED-EDGE-WITNESSES.md. The proof uses the unused fractions
   to count the load constraints and handles equality by dependence. -/

/-- Each group has positive integral mass. Each selected load consumes
    at least two units of the remaining capacity. -/
private theorem pressureCapacity (I J B : Finset ℕ) (g k : ℕ → ℕ)
    (x : ℕ → ℚ) (a : ℕ → ℕ → ℚ)
    (hx : ∀ i ∈ I, 0 < x i ∧ x i < 1 ∧ (∀ j ∈ J, 0 ≤ a i j) ∧ (∑ j ∈ J, a i j) ≤ 2)
    (hk : ∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), x i) = (k h : ℚ))
    (hB : B ⊆ J) (hb : ∀ j ∈ B, 2 ≤ ∑ i ∈ I, a i j * (1 - x i)) :
    (I.image g).card + B.card ≤ I.card ∧
      ((I.image g).card + B.card = I.card → ∀ i ∈ I, ∑ j ∈ B, a i j = 2) := by
  have hmass (h : ℕ) (hh : h ∈ I.image g) :
      1 ≤ ∑ i ∈ I.filter (fun i => g i = h), x i := by
    have hn : (I.filter (fun i => g i = h)).Nonempty := by
      obtain ⟨i, hi, he⟩ := mem_image.mp hh
      exact ⟨i, mem_filter.mpr ⟨hi, he⟩⟩
    have hpos := sum_pos (f := x) (fun i hi => (hx i (mem_filter.mp hi).1).1) hn
    rw [hk h hh] at hpos ⊢
    exact_mod_cast (show 1 ≤ k h from Nat.cast_pos.mp hpos)
  have hg : ((I.image g).card : ℚ) ≤ ∑ i ∈ I, x i := by
    have hm := sum_le_sum hmass
    rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem g hi) x] at hm
    simpa using hm
  let w (i : ℕ) := ∑ j ∈ B, a i j
  have hw (i : ℕ) (hi : i ∈ I) : w i ≤ 2 := by
    exact (sum_le_sum_of_subset_of_nonneg hB
      (fun j hj _ => (hx i hi).2.2.1 j hj)).trans (hx i hi).2.2.2
  have hl : 2 * (B.card : ℚ) ≤ ∑ i ∈ I, w i * (1 - x i) := by
    have hm := sum_le_sum hb
    rw [sum_const, nsmul_eq_mul, mul_comm, sum_comm] at hm
    simpa only [w, sum_mul] using hm
  have hpoint (i : ℕ) (hi : i ∈ I) : w i * (1 - x i) ≤ 2 * (1 - x i) :=
    mul_le_mul_of_nonneg_right (hw i hi) (sub_nonneg.mpr (hx i hi).2.1.le)
  have htot : (∑ i ∈ I, 2 * (1 - x i)) = 2 * ((I.card : ℚ) - ∑ i ∈ I, x i) := by
    rw [← mul_sum, sum_sub_distrib]
    simp
  constructor
  · have hs := sum_le_sum hpoint
    have h : ((I.image g).card : ℚ) + B.card ≤ I.card := by
      linarith only [hg, hl, hs, htot]
    exact_mod_cast h
  · intro he i hi
    have h : ((I.image g).card : ℚ) + B.card = I.card := by exact_mod_cast he
    have hs : (∑ i ∈ I, w i * (1 - x i)) = ∑ i ∈ I, 2 * (1 - x i) := by
      apply le_antisymm (sum_le_sum hpoint)
      linarith only [h, hg, hl, htot]
    have hi' := (sum_eq_sum_iff_of_le hpoint).mp hs i hi
    exact mul_right_cancel₀ (sub_pos.mpr (hx i hi).2.1).ne' hi'

/-- A system with fewer rows than columns has a nonzero rational solution
    to the homogeneous equations. The two row types have separate indices. -/
private theorem pressureKernel (I G B : Finset ℕ) (g : ℕ → ℕ) (a : ℕ → ℕ → ℚ)
    (hc : G.card + B.card < I.card) :
    ∃ d : ℕ → ℚ, (∃ i ∈ I, d i ≠ 0) ∧
      (∀ h ∈ G, (∑ i ∈ I.filter (fun i => g i = h), d i) = 0) ∧
      (∀ j ∈ B, (∑ i ∈ I, a i j * d i) = 0) := by
  classical
  let c : (↥G ⊕ ↥B) → ℕ → ℚ :=
    Sum.elim (fun h i => if g i = h.val then 1 else 0) (fun j i => a i j.val)
  let A : Matrix (↥G ⊕ ↥B) ↥I ℚ := fun t i => c t i.val
  have hn : ¬Function.Injective A.mulVecLin := by
    intro hi
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sum,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hle
    exact hc.not_ge hle
  have hex : ∃ v : ↥I → ℚ, v ≠ 0 ∧ A.mulVecLin v = 0 := by
    by_contra he
    apply hn
    intro u v huv
    exact sub_eq_zero.mp (by
      by_contra hne
      exact he ⟨u - v, hne, by rw [map_sub, huv, sub_self]⟩)
  obtain ⟨v,hv,hz⟩ := hex
  let d : ℕ → ℚ := fun i => if hi : i ∈ I then v ⟨i,hi⟩ else 0
  have hd (i : ↥I) : d i.val = v i := by simp [d, i.property]
  have hrow (t : ↥G ⊕ ↥B) : ∑ i ∈ I, c t i * d i = 0 := by
    rw [← sum_coe_sort I (fun i => c t i * d i)]
    simp only [hd]
    exact congrFun hz t
  refine ⟨d, ?_, ?_, ?_⟩
  · by_contra h
    apply hv
    funext i
    rw [← hd]
    exact of_not_not fun hne => h ⟨i.val, i.property, hne⟩
  · intro h hh
    rw [sum_filter]
    simpa [c, ite_mul] using hrow (.inl ⟨h,hh⟩)
  · intro j hj
    exact hrow (.inr ⟨j,hj⟩)

/-- If every coefficient row is saturated, the sum of all load equations
    is twice the sum of all group equations. Thus one group can be omitted. -/
private theorem pressureRestore (I B : Finset ℕ) (g : ℕ → ℕ)
    (a : ℕ → ℕ → ℚ) (d : ℕ → ℚ) (h₀ : ℕ) (hh : h₀ ∈ I.image g)
    (hs : ∀ i ∈ I, ∑ j ∈ B, a i j = 2)
    (hg : ∀ h ∈ (I.image g).erase h₀, (∑ i ∈ I.filter (fun i => g i = h), d i) = 0)
    (hb : ∀ j ∈ B, (∑ i ∈ I, a i j * d i) = 0) :
    ∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), d i) = 0 := by
  have htotal : 2 * ∑ i ∈ I, d i = 0 := by
    calc
      _ = ∑ i ∈ I, (∑ j ∈ B, a i j) * d i := by
        rw [mul_sum]
        exact sum_congr rfl fun i hi => by rw [hs i hi]
      _ = ∑ j ∈ B, ∑ i ∈ I, a i j * d i := by simp_rw [sum_mul]; rw [sum_comm]
      _ = 0 := sum_eq_zero hb
  have hd : ∑ i ∈ I, d i = 0 := by linarith only [htotal]
  let F (h : ℕ) := ∑ i ∈ I.filter (fun i => g i = h), d i
  have hsum : ∑ h ∈ I.image g, F h = 0 :=
    (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem g hi) d).trans hd
  have herase : ∑ h ∈ (I.image g).erase h₀, F h = 0 := sum_eq_zero hg
  rw [← add_sum_erase _ F hh, herase, add_zero] at hsum
  intro h hm
  by_cases e : h = h₀
  · subst h
    exact hsum
  · exact hg h (mem_erase.mpr ⟨e,hm⟩)

theorem Conjectures.Goldbach.Hpz70sPressure : (by
  classical
  exact
    ∀ (I J : Finset ℕ) (g k : ℕ → ℕ) (x : ℕ → ℚ) (a : ℕ → ℕ → ℚ),
      I.Nonempty →
      (∀ i ∈ I, 0 < x i ∧ x i < 1 ∧ (∀ j ∈ J, 0 ≤ a i j) ∧ (∑ j ∈ J, a i j) ≤ 2) →
      (∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), x i) = (k h : ℚ)) →
      ∃ d : ℕ → ℚ, (∃ i ∈ I, d i ≠ 0) ∧
        (∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), d i) = 0) ∧
        ∀ j ∈ J, 2 ≤ (∑ i ∈ I, a i j * (1-x i)) →
          (∑ i ∈ I, a i j * d i) = 0) := by
  classical
  intro I J g k x a hI hx hk
  let B := J.filter (fun j => 2 ≤ ∑ i ∈ I, a i j * (1 - x i))
  have hs : B ⊆ J := filter_subset _ _
  have hb (j : ℕ) (hj : j ∈ B) : 2 ≤ ∑ i ∈ I, a i j * (1 - x i) :=
    (mem_filter.mp hj).2
  obtain ⟨hc,he⟩ := pressureCapacity I J B g k x a hx hk hs hb
  suffices ∃ d : ℕ → ℚ, (∃ i ∈ I, d i ≠ 0) ∧
      (∀ h ∈ I.image g, (∑ i ∈ I.filter (fun i => g i = h), d i) = 0) ∧
      (∀ j ∈ B, (∑ i ∈ I, a i j * d i) = 0) by
    obtain ⟨d,hd,hg,hl⟩ := this
    exact ⟨d,hd,hg,fun j hj h => hl j (mem_filter.mpr ⟨hj,h⟩)⟩
  rcases hc.eq_or_lt with heq | hlt
  · obtain ⟨i,hi⟩ := hI
    have hm : g i ∈ I.image g := mem_image_of_mem g hi
    have hcard := card_erase_add_one hm
    have hlt : ((I.image g).erase (g i)).card + B.card < I.card := by omega
    obtain ⟨d,hd,hg,hl⟩ := pressureKernel I ((I.image g).erase (g i)) B g a hlt
    exact ⟨d,hd,pressureRestore I B g a d (g i) hm (he heq) hg hl,hl⟩
  · exact pressureKernel I (I.image g) B g a hlt
