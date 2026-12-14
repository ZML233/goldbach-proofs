import QuarterPrefix
namespace QuarterFifth.Recovery
open Finset OAI.LargePrimeGaps MathlibNt.SieveTheory.LinearSieve
open scoped Classical

noncomputable def countAt (S : BoundingSieve) (c L : ℕ) : ℝ :=
  ∑ n ∈ S.support with c ∣ n ∧ L.Coprime n, S.weights n

theorem countAt_eq (S : BoundingSieve) (N c L : ℕ)
    (hs : ∀ n ∈ S.support, n ≤ N) (hc : 0 < c) (hl : L.Coprime c) :
    countAt S c L =
      ∑ m ∈ range (N+1) with L.Coprime m ∧ c*m ∈ S.support, S.weights (c*m) := by
  symm
  unfold countAt
  apply sum_bij (fun m _ => c*m)
  · intro m hm
    obtain ⟨_,h,t⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨t,dvd_mul_right _ _,hl.mul_right h⟩
  · intro m _ n _ h
    exact Nat.eq_of_mul_eq_mul_left hc h
  · intro n hn
    obtain ⟨t,h,l⟩ := mem_filter.mp hn
    obtain ⟨m,rfl⟩ := h
    have hm : m ≤ N := (Nat.le_mul_of_pos_left m hc).trans (hs _ t)
    exact ⟨m,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hm),
      (Nat.coprime_mul_iff_right.mp l).2,t⟩,rfl⟩
  · intros; rfl

theorem swap_pair (S : BoundingSieve) (N q L : ℕ) (R : Finset ℕ)
    (hs : ∀ n ∈ S.support, n ≤ N) (hq : 0 < q)
    (hr : ∀ r ∈ R, 0 < r) (hl : ∀ r ∈ R, L.Coprime (q*r)) :
    (∑ r ∈ R, countAt S (q*r) L) =
      ∑ m ∈ range (N+1) with L.Coprime m,
        ∑ r ∈ R with q*r*m ∈ S.support, S.weights (q*r*m) := by
  rw [sum_filter]
  simp_rw [sum_filter,ite_sum_zero]
  rw [sum_comm (s := range (N+1))]
  apply sum_congr rfl
  intro r h
  rw [countAt_eq S N _ _ hs (Nat.mul_pos hq (hr r h)) (hl r h),sum_filter]
  apply sum_congr rfl
  intro m _
  split_ifs <;> first | rfl | grind

theorem first_hit (S : BoundingSieve) (c L : ℕ) (F : Finset ℕ)
    (hp : ∀ p ∈ F, Nat.Prime p) :
    countAt S c L = countAt S c (L * F.prod id) +
      ∑ p ∈ F, ∑ n ∈ S.support with c ∣ n ∧ L.Coprime n ∧ p ∣ n ∧
        (∀ t ∈ F, t < p → ¬ t ∣ n), S.weights n := by
  let T := S.support.filter (fun n => c ∣ n ∧ L.Coprime n)
  let A := fun n => F.filter (fun p => p ∣ n)
  let bad := T.filter (fun n => (A n).Nonempty)
  let g := fun n => if h : (A n).Nonempty then (A n).min' h else 0
  have hg : ∀ n ∈ bad, g n ∈ F := by
    intro n hn
    have h := (mem_filter.mp hn).2
    simp only [g,dite_eq_left h]
    exact (mem_filter.mp (min'_mem _ h)).1
  have ht : T.filter (fun n => ¬ (A n).Nonempty) =
      S.support.filter (fun n => c ∣ n ∧ (L * F.prod id).Coprime n) := by
    ext n
    have he : ¬ (A n).Nonempty ↔ (F.prod id).Coprime n := by
      rw [Nat.coprime_prod_left_iff]
      simp only [A,filter_nonempty_iff,not_exists,not_and]
      exact forall_congr' fun p => forall_congr' fun h => (hp p h).coprime_iff_not_dvd.symm
    simp only [T,mem_filter,he,Nat.coprime_mul_iff_left,and_assoc]
  change (∑ n ∈ T, S.weights n) = _
  rw [← sum_filter_add_sum_filter_not T (fun n => (A n).Nonempty),ht,add_comm]
  congr 1
  change (∑ n ∈ bad, S.weights n) = _
  rw [← sum_fiberwise_of_maps_to hg]
  apply sum_congr rfl
  intro p h
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [bad,T,mem_filter]
  constructor
  · rintro ⟨⟨⟨hn,hc,hl⟩,ha⟩,he⟩
    simp only [g,dite_eq_left ha] at he
    subst p
    refine ⟨hn,hc,hl,(mem_filter.mp (min'_mem _ ha)).2,?_⟩
    intro t ht hlt hd
    exact (not_le.mpr hlt) (min'_le _ _ (mem_filter.mpr ⟨ht,hd⟩))
  · rintro ⟨hn,hc,hl,hd,hmin⟩
    have hx : p ∈ A n := mem_filter.mpr ⟨h,hd⟩
    have ha : (A n).Nonempty := ⟨p,hx⟩
    refine ⟨⟨⟨hn,hc,hl⟩,ha⟩,?_⟩
    simp only [g,dite_eq_left ha]
    have hm := mem_filter.mp (min'_mem _ ha)
    exact le_antisymm (min'_le _ _ hx) (le_of_not_gt fun lt => hmin _ hm.1 lt hm.2)

theorem excess_compare (Q : Finset ℕ) (base excess : ℕ → ℝ) :
    |(∑ q ∈ Q, max (base q + excess q) 0) - (∑ q ∈ Q, max (excess q) 0)| ≤
      ∑ q ∈ Q, |base q| := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro q _
  rw [abs_le]
  have h := le_abs_self (base q)
  have h' := neg_le_abs (base q)
  have h0 := abs_nonneg (base q)
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem preliminary_cost (Q T : Finset ℕ) (D : ℕ) (R : ℕ → ℝ)
    (keep : ℕ → ℕ → Prop) [DecidableRel keep] :
    (∑ q ∈ Q, |∑ e ∈ T with keep q e, firstSign D q e.primeFactors * R e|) ≤
    ∑ e ∈ T, |R e| := by
  refine le_trans (b := ∑ q ∈ Q, ∑ e ∈ T, |firstSign D q e.primeFactors * R e|) ?_ ?_
  · apply sum_le_sum
    intro q _
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _))
  · rw [sum_comm]
    exact sum_le_sum fun e _ => sign_cost D e Q (R e)
end QuarterFifth.Recovery
#print axioms QuarterFifth.Recovery.swap_pair
#print axioms QuarterFifth.Recovery.first_hit
#print axioms QuarterFifth.Recovery.excess_compare
#print axioms QuarterFifth.Recovery.preliminary_cost
