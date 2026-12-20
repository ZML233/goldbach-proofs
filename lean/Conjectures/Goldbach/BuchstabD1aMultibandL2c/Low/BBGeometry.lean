import Conjectures.Goldbach.BuchstabD1aMultibandL2c.BBInterface
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.TailProfile

/- The tail tags are clipped only at 201/1000 for the large-divisor
   test. At the first position the dyadic rounding costs at most 1/k.
   Adapted from TailProfile and the allocation lemmas of JointTenth.Sort,
   Goldbach-Proofs contributors, Apache-2.0. -/
noncomputable section
namespace L2cCurve
open scoped Classical
open Finset Dyadic2k.RI L2cAlt
open WangSieve (band band_mem)
open ChenMass.Pack (bin tag bin_log bin_mono weight_eq)
open WangS1.Split (term acc mass acc_zero acc_succ term_out term_fin
  initial mem_initial acc_fin Room room_of_prefix)
open JointTenth.Sort (marked prior_marked)
variable {g H ν η : ℝ} {k r D N : ℕ} {u : Bool} {x : Fin r → ℕ} {l : Box}

private theorem first_bin (hk : 400000 ≤ k) {p : ℕ} (hp : 0 < p)
    (h : (p:ℝ) ≤ (2^k:ℝ)^(cutR g)) :
    bin (201/1000) k p ≤ cutR g + 1/400000 := by
  have hk' : 0 < k := by omega
  have hL := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : Real.log 2 ≤ 1/400000 * Real.log (2^k:ℝ) := by
    have hh : (400000:ℝ) ≤ k := by exact_mod_cast hk
    rw [Real.log_pow,← mul_assoc]
    exact le_mul_of_one_le_left hL.le (by linarith)
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_rpow (by positivity)] at h'
  apply le_of_mul_le_mul_right _ (show 0 < Real.log (2^k:ℝ) by rw [Real.log_pow]; positivity)
  linarith only [bin_log (201/1000) hk' hp,he,h']

private theorem bb_budget (hg : 0 < g) (hk : (r+2)*200000 ≤ k) (hp : ∀ i, 0 < x i)
    (hx : ∀ i, (x i:ℝ) ≤ (2^k:ℝ)^(cutR g))
    (hD : (D:ℝ) ≤ (2^k:ℝ)^(g+0.000002)) (h : tupleRosserCut D u x) :
    ∀ i, acc (fun j => bin (201/1000) k (x j)) (List.finRange r) i +
      2 * term (fun j => bin (201/1000) k (x j)) (List.finRange r) i ≤ g + 0.00001 := by
  let v (i : Fin r) := bin (201/1000) k (x i)
  let xs := List.finRange r
  have hz : 0 < cutR g := lt_min (by norm_num) (by positivity)
  have hpos (i : ℕ) : 0 ≤ term v xs i := by
    by_cases hi : i < r
    · rw [show xs = List.finRange r by rfl,term_fin hi]
      exact le_min (by norm_num) (by positivity)
    rw [show xs = List.finRange r by rfl,term_out (le_of_not_gt hi)]
  have hcap (i : ℕ) : term v xs i ≤ cutR g + 1/400000 := by
    by_cases hi : i < r
    · rw [show xs = List.finRange r by rfl,term_fin hi]
      exact first_bin (by omega) (hp _) (hx _)
    rw [show xs = List.finRange r by rfl,term_out (le_of_not_gt hi)]
    positivity
  have hm : Antitone (term v xs) := by
    intro i j hij
    by_cases hj : j < r
    · rw [show xs = List.finRange r by rfl,term_fin hj,term_fin (hij.trans_lt hj)]
      exact bin_mono _ _ (h.1.antitone hij)
    rw [show xs = List.finRange r by rfl,term_out (le_of_not_gt hj)]
    exact hpos i
  have hc (i : ℕ) (hi : i < r) (ho : marked u i) :
      acc v xs i + 3 * term v xs i ≤ g + 0.00001 := by
    let j : Fin r := ⟨i,hi⟩
    have hj := h.2.2 j ho
    have he : Iic j = initial r (i+1) := by
      ext t
      rw [mem_Iic,mem_initial]
      exact (Nat.lt_succ_iff (m := t.val) (n := i)).symm
    rw [he] at hj
    have h₀ := short_prefix (201/1000) hk hp hD _ _ hj
    rw [← acc_fin (show i+1 ≤ r by omega),acc_succ,term_fin hi] at h₀
    rw [show xs = List.finRange r by rfl,term_fin hi]
    change acc v xs i + v j + 2 * v j ≤ _ at h₀
    change acc v xs i + 3 * v j ≤ _
    linarith
  change ∀ i, acc v xs i + 2 * term v xs i ≤ g + 0.00001
  intro i
  induction i with
  | zero =>
    rw [acc_zero]
    have h₁ : cutR g ≤ g/2 := min_le_right _ _
    linarith only [hcap 0,h₁]
  | succ i ih =>
    by_cases hi : i+1 < r
    · by_cases he : marked u (i+1)
      · linarith only [hc _ hi he,hpos (i+1)]
      rw [acc_succ]
      linarith only [hc i (by omega) (prior_marked he),hm (Nat.le_succ i)]
    rw [show xs = List.finRange r by rfl,term_out (le_of_not_gt hi),acc_succ]
    change acc v xs i + term v xs i + 2 * 0 ≤ g + 0.00001
    linarith only [hpos i,ih]


private theorem upper_near {α : Type} {v : α → ℝ} {ms : List α}
    (h : ∀ w ∈ l, 0.07 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 0.3328)
    (he : ms.map v = l.map Prod.snd) : Near v ms l := by
  induction l generalizing ms with
  | nil =>
    have : ms = [] := by simpa using he
    subst ms
    exact .nil
  | cons w t ih =>
    cases ms with
    | nil => simp at he
    | cons a ms =>
      obtain ⟨ha,ht⟩ := List.cons.inj he
      refine .cons ?_ (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) ht)
      change v a = w.2 at ha
      constructor <;> linarith [((h w List.mem_cons_self).2.1)]

private theorem room_copy {α β : Type} {v : α → ℝ} {f : β → ℝ} {xs : List α} {ys : List β}
    (he : xs.map v = ys.map f)
    (h : ∀ i, acc f ys i + 2 * term f ys i ≤ g) : Room v g xs := by
  have ht (i : ℕ) : acc v xs i = acc f ys i := by
    simp only [acc,mass,List.map_take,he]
  refine room_of_prefix fun i => ?_
  have h' := ht (i+1)
  rw [acc_succ,acc_succ,ht] at h'
  rw [ht,add_left_cancel h']
  exact h i

theorem bb_geometry (hN : N ≤ 2^k) (hg : 0 < g) (ha : Admissible l) (hf : Fine l)
    (hb : BBFit l H) (he : g + center l = H-0.00012)
    (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.4045) :
    GeomBB l k ⌊(N:ℝ)^(g+0.000002)⌋₊ (band η (cutR g) N) u ν := by
  intro r j hk hj ht α v marks xs hm hx
  obtain ⟨x,hx',ht'⟩ := (mem_filter.mp hj).2
  have hp (i : Fin r) := band_mem.mp (mem_filter.mp (Fintype.mem_piFinset.mp hx' i)).1
  have hn : (N:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hN
  let f (i : Fin r) := tag (201/1000) k (j i)
  change xs.map v = (List.finRange r).map f at hx
  apply bb_leaf hb he hν hν' ha hf (upper_near ha.2.2 hm)
  · apply room_copy hx
    unfold f
    rw [← weight_eq (201/1000) k hx']
    exact bb_budget hg hk (fun i => (hp i).1.pos)
      (fun i => (hp i).2.2.2.2.trans (Real.rpow_le_rpow (by positivity) hn
        (le_min (by norm_num) (by positivity))))
      ((Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn (by positivity))) ht'
  · intro a ha'
    have hmem : v a ∈ (List.finRange r).map f := hx ▸ List.mem_map_of_mem ha'
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hmem
    rw [← hi]
    exact ⟨le_min (by norm_num) (by positivity),
      (min_le_left _ _).trans (by norm_num : (201:ℝ)/1000 ≤ 0.4)⟩
  · rw [WangS1.Split.mass_append,mass,mass,hm,hx,← List.ofFn_eq_map,List.sum_ofFn]
    exact ht

end L2cCurve
end
