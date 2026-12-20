import Conjectures.Goldbach.BuchstabD1aMultibandL2c.BBFourier

/- Group by Rosser degree and then by the original dyadic boxes. The
   large-level selection is made on the tail before adjoining marks.
   Adapted from MarkCombine.lean and CutBoxes.lean, Goldbach-Proofs
   contributors and logtrusoul, Apache-2.0. -/
noncomputable section
namespace L2cCurve
open Finset WangSieve Dyadic2k.RI L2cAlt Goldbach.Dyadic2k.HighModulus
open Wang2.Sort (tagWeight)
open scoped Classical

def bigBoxes (l : Box) (k D r : ℕ) (u : Bool) (P : Finset ℕ) : Finset (Fin r → ℕ) :=
  (boxProfiles P (2^k) r D u).filter fun j =>
    0.495 ≤ (l.map Prod.snd).sum + ∑ i, tagWeight k (j i)

def bigDegree (l : Box) (L : List (Finset ℕ)) (k D r : ℕ) (u : Bool)
    (P : Finset ℕ) (n : ℕ) : ℂ :=
  ∑ j ∈ bigBoxes l k D r u P, markCount L (rosserBoxCount P j D u) n

variable {k D r R : ℕ} {l : Box} {P : Finset ℕ} {η θ : ℝ} {u : Bool}

theorem big_box_iff (f : Wang2.Sort.Frame θ k D P) {j : Fin r → ℕ} {n : ℕ}
    (l : Box) (hn : rosserBoxCount P j D u n ≠ 0) :
    BB.Mark.large k (l.map Prod.snd).sum 0 n ↔
      0.495 ≤ (l.map Prod.snd).sum + ∑ i, tagWeight k (j i) := by
  obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hh : tupleRosserCut D u x ∧ (∏ i, x i) = n := by
    by_contra h
    exact hne (ite_eq_right h)
  have hp (i : Fin r) := f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have he := (tuple_primes_facts hh.1.1 hp).1
  have hw := JointTenth.Sort.weight_eq (k:=k) hx
  rw [BB.Mark.large,add_zero,← hh.2,he,tuplePrimes,
    image_val_of_injOn hh.1.1.injective.injOn,Multiset.map_map]
  change (0.495 ≤ (l.map Prod.snd).sum + ∑ i, JointTenth.Sort.bin k (x i)) ↔ _
  rw [hw]

theorem all_selected (f : Wang2.Sort.Frame θ k D P) (r n : ℕ) (u : Bool) :
    Wang2.Sort.selected (fun _ => True) u k D r P n =
      ∑ j ∈ boxProfiles P (2^k) r D u, rosserBoxCount P j D u n := by
  have h : u = true ∨ Wang2.Cut.Pass (Wang2.Sort.allow k (fun _ => True)) n.primeFactors :=
    Or.inr (fun _ _ _ => trivial)
  rw [Wang2.Sort.selected_eq f,if_pos h]
  exact rosser_group_by_bins P (2^k) r D n u f.cap'

theorem big_selected (f : Wang2.Sort.Frame θ k D P) (l : Box) (r n : ℕ) (u : Bool) :
    (if BB.Mark.large k (l.map Prod.snd).sum 0 n then
      Wang2.Sort.selected (fun _ => True) u k D r P n else 0) =
      ∑ j ∈ bigBoxes l k D r u P, rosserBoxCount P j D u n := by
  rw [all_selected f,bigBoxes,sum_filter,ite_sum_zero]
  apply sum_congr rfl
  intro j _
  by_cases hn : rosserBoxCount P j D u n = 0
  · simp [hn]
  simp only [big_box_iff f l hn]

theorem markCount_sum {α : Type} (F : Finset α) (c : α → ℕ → ℂ)
    (L : List (Finset ℕ)) (n : ℕ) :
    markCount L (fun t => ∑ j ∈ F, c j t) n = ∑ j ∈ F, markCount L (c j) n := by
  induction L generalizing n with
  | nil => rfl
  | cons A L ih =>
    simp only [markCount,prefixCount,ih,ite_sum_zero]
    rw [sum_comm]

theorem rank_marks (b : Weight) (q : Fin (R+1) → ℕ → ℂ)
    (h : ∀ n, b n = ∑ i, (-1:ℝ)^i.val * (q i n).re)
    (L : List (Finset ℕ)) (n : ℕ) :
    ((L.map BB.Mark.tags).prod * b) n =
      ∑ i, (-1:ℝ)^i.val * (markCount L (q i) n).re := by
  induction L generalizing n with
  | nil => simpa only [List.map_nil,List.prod_nil,one_mul,markCount] using h n
  | cons A L ih =>
    rw [List.map_cons,List.prod_cons,mul_assoc,BB.Mark.tags_mul]
    simp only [markCount,prefixCount,Complex.re_sum,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    by_cases hpt : p ∣ n
    · simp only [ite_eq_left hpt]
      exact ih _
    simp [hpt]

theorem big_rank (f : Wang2.Sort.Frame θ k D P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ):ℝ)^η ≤ p)
    (l : Box) (L : List (Finset ℕ)) (u : Bool) (n : ℕ) :
    ((L.map BB.Mark.tags).prod * selectBB true k l (rosserArithmeticWeight P D u)) n =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val * (bigDegree l L k D r.val u P n).re := by
  let q (r : Fin (R+1)) (n : ℕ) := ∑ j ∈ bigBoxes l k D r.val u P, rosserBoxCount P j D u n
  have h (t : ℕ) : selectBB true k l (rosserArithmeticWeight P D u) t =
      ∑ i, (-1:ℝ)^i.val * (q i t).re := by
    rw [← full_cut k D u P,selectBB_apply]
    simp only [iff_true,Wang2.Sort.rank_expansion f hη hR hp,q,← big_selected f]
    by_cases ht : BB.Mark.large k (l.map Prod.snd).sum 0 t <;> simp [ht]
  rw [rank_marks _ q h]
  simp only [q,markCount_sum,bigDegree]

end L2cCurve
end
