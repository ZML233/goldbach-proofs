import Conjectures.TriangleLogSaving.SI16V2.Patch
import Conjectures.TriangleLogSaving.SI16V2.Edges

namespace Sixteen
open Finset Real
noncomputable section

def keep (Q P j : ℕ) (h : ℝ) := (box P).filter fun n =>
    h ≤ slot Q j (coord P n) ∧ slot Q j (coord P n) ≤ 1-h

def noise (P : ℕ) (a : ℕ → ℂ) (φ : ℝ → ℝ) (n : ℕ) := ‖a n-E (φ (coord P n))‖^2

variable {Q P j K : ℕ} {X δ H u h M m r : ℝ} {p q w B : ℝ → ℝ}
    {D : ℕ → ℝ} {a : ℕ → ℂ}

lemma add_cells (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hQ : 1 ≤ Q) (hP : 1 ≤ P) (h : ℝ) :
    (∑ n ∈ box P, f n) ≤ (∑ j ∈ range Q, ∑ n ∈ keep Q P j h, f n) +
      ∑ i ∈ range (Q+1), ∑ n ∈ edge Q P i h, f n := by
  unfold keep edge
  simp_rw [sum_filter]
  rw [sum_comm (s := range Q),sum_comm (s := range (Q+1)),← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have ht := (box_data hP hn).2.2
  rcases locate hQ ht.1 ht.2 h with ⟨j,hj,h₁,h₂⟩|⟨i,hi,h₁⟩
  · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => by split; exact hf _; exact le_rfl)
    refine le_trans ?_ (single_le_sum (fun _ _ => ?_) hj)
    · rw [ite_eq_left (And.intro h₁ h₂)]
    · split
      · exact hf _
      · exact le_rfl
  · refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => by split; exact hf _; exact le_rfl) ?_
    refine le_trans ?_ (single_le_sum (fun _ _ => ?_) hi)
    · rw [ite_eq_left h₁]
    · split
      · exact hf _
      · exact le_rfl

lemma noise_edge (ha : UnitCM a) (φ : ℝ → ℝ) (hQ : 1 ≤ Q) (hP : 1 ≤ P) (hh : 0 < h) :
    (∑ i ∈ range (Q+1), ∑ n ∈ edge Q P i h, noise P a φ n) ≤
      ((Q:ℝ)+1)*(4*(P:ℝ)*h+1)*4 := by
  have he (i : ℕ) : (∑ n ∈ edge Q P i h, noise P a φ n) ≤ (4*(P:ℝ)*h+1)*4 := by
    have hb (n) (hn : n ∈ edge Q P i h) : noise P a φ n ≤ 4 := by
      have hn' := (box_data hP (mem_filter.mp hn).1).1
      have hz := norm_sub_le (a n) (E (φ (coord P n)))
      rw [ha.unit _ hn',en] at hz
      exact (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans (by norm_num)
    apply (sum_le_sum hb).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (edge_count hQ hP i hh) (by norm_num)
  apply (sum_le_sum (s := range (Q+1)) (fun i _ => he i)).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_assoc]

lemma Sweep.keep_bound (hsw : Sweep D X δ u H B) (sc : Scale X δ Q P)
    (hk : (K:ℝ) = 4*X) (hw : Window w) (ha : UnitCM a)
    (hc : Cut p q h M) (hm : 0 < m)
    (hwm : ∀ x, δ/64 ≤ x → x ≤ 1-δ/64 → m ≤ w x) (hj : j ∈ range Q) :
    (∑ n ∈ keep Q P j h, noise P (twist a (baseTwist X u)) (blend p X δ u H B a Q P) n) ≤
      totalLoss w u H B K a / m := by
  let d := mulAt X δ Q P j
  let S := keep Q P j h
  let L := fun k => wt w u H B k * loss u H B a k
  have him (n) (hn : n ∈ S) :
      d*n ∈ band u H B K ∧ m ≤ wt w u H B (d*n) := by
    obtain ⟨hn',hl,hu⟩ := mem_filter.mp hn
    have ht : slot Q j (coord P n) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨hc.pos.le.trans hl,by linarith [hc.pos]⟩
    have hcov := sc.covers hj ht
    rw [at_sample sc.pp (box_data sc.pp hn').1] at hcov
    exact hsw.central_wt hk hcov hwm
  rw [le_div_iff₀ hm,Finset.sum_mul]
  refine le_trans (b := ∑ n ∈ S, L (d*n)) (sum_le_sum fun n hn => ?_) ?_
  · obtain ⟨hn',hl,hu⟩ := mem_filter.mp hn
    have hh := (him n hn).2
    unfold noise blend
    rw [hc.patch_eq hj hl hu,piece_at X δ u H B ha (sc.mul_pos j) sc.pp (box_data sc.pp hn').1,
      mul_comm]
    exact mul_le_mul_of_nonneg_right hh (loss_nn _ _ _ _ _)
  · have hi : Set.InjOn (fun n => d*n) ↑S := fun _ _ _ _ he => Nat.mul_left_cancel (sc.mul_pos j) he
    rw [← sum_image (f := L) hi]
    apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => mul_nonneg (hw.nn _ _ _) (loss_nn _ _ _ _ k))
    intro k hk'
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk'
    exact (him n hn).1

lemma Sweep.noise_bound (hsw : Sweep D X δ u H B) (sc : Scale X δ Q P)
    (hk : (K:ℝ) = 4*X) (hw : Window w) (ha : UnitCM a)
    (hc : Cut p q h M) (hm : 0 < m)
    (hwm : ∀ x, δ/64 ≤ x → x ≤ 1-δ/64 → m ≤ w x)
    (he : totalLoss w u H B K a ≤ r*X) :
    (∑ n ∈ box P, noise P (twist a (baseTwist X u)) (blend p X δ u H B a Q P) n) ≤
      Q*(r*X/m) + ((Q:ℝ)+1)*(4*(P:ℝ)*h+1)*4 := by
  have hq : 1 ≤ Q := by have := sc.qp; omega
  have hh (j) (hj : j ∈ range Q) := (hsw.keep_bound sc hk hw ha hc hm hwm hj).trans
    (div_le_div_of_nonneg_right he hm.le)
  apply (add_cells _ (fun _ => sq_nonneg _) hq sc.pp h).trans
  refine add_le_add ?_ (noise_edge (ha.tw _) _ hq sc.pp hc.pos)
  apply (sum_le_sum hh).trans
  rw [sum_const,card_range,nsmul_eq_mul]

end
end Sixteen
