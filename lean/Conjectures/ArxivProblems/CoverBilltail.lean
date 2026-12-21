import Mathlib

open Finset



namespace RevealBill
open Finset Real
lemma step {p t v d r : ℝ} (hp : 0 ≤ p) (h : t*v ≤ p*(1-exp (-t))) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    (1-p) * exp (-t*r) + p * exp (-t*(r+d)) ≤ exp (-t*(r+v*d)) := by
  have hc : exp (-t*d) ≤ d * exp (-t) + (1-d) := by
    have hx := convexOn_exp.2 (Set.mem_univ (-t)) (Set.mem_univ (0:ℝ))
      hd (sub_nonneg.mpr hd') (by ring)
    simpa only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,mul_comm d (-t)] using hx
  have hh : 1 - p + p * exp (-t*d) ≤ exp (-t*(v*d)) := by
    apply le_trans _ (add_one_le_exp _)
    linarith [mul_le_mul_of_nonneg_left hc hp,mul_le_mul_of_nonneg_right h hd]
  rw [mul_add (-t) r d, mul_add (-t) r (v*d),exp_add,exp_add]
  linarith [mul_le_mul_of_nonneg_left hh (exp_pos (-t*r)).le]

section
variable {ι : Type} [DecidableEq ι]
noncomputable def avg (p : ℝ) (f : Finset ι → ℝ) (X R : Finset ι) :=
  ∑ Y ∈ R.powerset, p^Y.card * (1-p)^(R.card-Y.card) * f (X ∪ Y)

lemma split_avg (p : ℝ) (f : Finset ι → ℝ) (X R : Finset ι) (i : ι) (hi : i ∈ R) :
    avg p f X R = (1-p) * avg p f X (R.erase i) + p * avg p f (insert i X) (R.erase i) := by
  suffices h : ∀ S : Finset ι, i ∉ S → avg p f X (insert i S) =
      (1-p) * avg p f X S + p * avg p f (insert i X) S by
    simpa only [insert_erase hi] using h _ (notMem_erase i R)
  intro S hn
  unfold avg
  rw [sum_powerset_insert hn,mul_sum,mul_sum,card_insert_of_notMem hn]
  congr 1
  · apply sum_congr rfl
    intro Y hy
    have hk := card_le_card (mem_powerset.mp hy)
    rw [show S.card+1-Y.card = S.card-Y.card+1 by omega,pow_succ]
    ring
  apply sum_congr rfl
  intro Y hy
  have hny : i ∉ Y := fun h => hn ((mem_powerset.mp hy) h)
  rw [card_insert_of_notMem hny,Nat.add_sub_add_right,pow_succ,union_insert,insert_union]
  ring
end
end RevealBill

theorem Conjectures.ArxivProblems.CoverBilltail : (∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
let mass := fun (x : ℝ) (X : Finset (Fin n)) => x ^ X.card * (1-x) ^ (n-X.card)
∀ (H : Finset (Finset (Fin n))) (b : Finset (Fin n) → Finset (Fin n) → ℝ) (v p t : ℝ),
0 < v → 0 ≤ p → p ≤ 1 → 0 ≤ t → t*v ≤ p*(1-Real.exp (-t)) →
(∀ X R, Disjoint X R → ¬hit H X →
  (R = ∅ → b X R ≤ 0) ∧ (R.Nonempty → ∃ i ∈ R, ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧
    b X R ≤ b X (R.erase i) + v*d ∧
    (¬hit H (insert i X) → b X (R.erase i) + d ≤ b (insert i X) (R.erase i)))) →
(∑ X ∈ S.filter (fun X => ¬hit H X), mass p X) ≤ Real.exp (-t * b ∅ U)) := by
  classical
  intro n U S hit mass H b v p t hv hp hp' ht ht' h
  letI := Classical.propDecidable
  let f (Y : Finset (Fin n)) : ℝ := if ¬hit H Y then 1 else 0
  have bound (R X : Finset (Fin n)) (hd : Disjoint X R) :
      RevealBill.avg p f X R ≤ Real.exp (-t * b X R) := by
    induction R using Finset.strongInductionOn generalizing X with
    | _ R ih =>
      by_cases bad : hit H X
      · have hz (Y) : f (X ∪ Y) = 0 := by
          have hu : hit H (X ∪ Y) := by
            obtain ⟨E,he,hs⟩ := bad
            exact ⟨E,he,hs.trans subset_union_left⟩
          unfold f
          exact ite_eq_right (not_not.mpr hu)
        simp only [RevealBill.avg,hz,mul_zero,sum_const_zero]
        exact (Real.exp_pos _).le
      obtain ⟨h0,h1⟩ := h X R hd bad
      rcases R.eq_empty_or_nonempty with hR|hR
      · subst R
        have hx : f X = 1 := ite_eq_left bad
        simpa [RevealBill.avg,hx] using Real.one_le_exp_iff.mpr
          (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht) (h0 rfl))
      obtain ⟨i,hi,d,hd0,hd1,hb,hg⟩ := h1 hR
      have hss := erase_ssubset hi
      have hd' := hd.mono_right (erase_subset i R)
      have h2 : RevealBill.avg p f (insert i X) (R.erase i) ≤
          Real.exp (-t * (b X (R.erase i)+d)) := by
        by_cases hn : hit H (insert i X)
        · have hz (Y) : f (insert i X ∪ Y) = 0 := by
            have hu : hit H (insert i X ∪ Y) := by
              obtain ⟨E,he,hs⟩ := hn
              exact ⟨E,he,hs.trans subset_union_left⟩
            unfold f
            exact ite_eq_right (not_not.mpr hu)
          simp only [RevealBill.avg,hz,mul_zero,sum_const_zero]
          exact (Real.exp_pos _).le
        exact (ih _ hss _ (disjoint_insert_left.mpr ⟨notMem_erase i R,hd'⟩)).trans
          (Real.exp_monotone (mul_le_mul_of_nonpos_left (hg hn) (neg_nonpos.mpr ht)))
      rw [RevealBill.split_avg _ _ _ _ i hi]
      apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih _ hss X hd') (sub_nonneg.mpr hp'))
        (mul_le_mul_of_nonneg_left h2 hp))
      exact (RevealBill.step hp ht' hd0 hd1).trans
        (Real.exp_monotone (mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr ht)))
  have hb := bound U ∅ (disjoint_empty_left _)
  rw [sum_filter]
  apply le_trans _ hb
  unfold RevealBill.avg
  apply le_of_eq
  apply sum_congr rfl
  intro Y _
  have hn : U.card = n := by simp [U]
  rw [hn,empty_union]
  unfold mass f
  split <;> simp
