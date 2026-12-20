import QuarterJoint14
namespace QuarterFifth.Dyadic11
open Finset Mass12
open scoped Classical
noncomputable section

abbrev Triple14 := ℕ × ℕ × ℕ
abbrev Oriented14 := Σ _ : ℕ × Finset ℕ, ℕ
def orient14 (x : Oriented14) : Triple14 :=
  (x.1.1, x.2, prodPair x.1.2 / x.2)
def orientations14 (N : ℕ) := (keys14 N).sigma fun z => z.2
def tripleWeight14 (x : Triple14) : ℝ := (x.1:ℝ)⁻¹ * (x.2.1:ℝ)⁻¹ * (x.2.2:ℝ)⁻¹

private theorem keyPair14 {N : ℕ} {z : ℕ × Finset ℕ} (hz : z ∈ keys14 N) :
    z.2.card = 2 ∧ ∀ a ∈ z.2, 0 < a := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have h := (mem_sigma.mp hx).2
  unfold activeSet14 at h
  split at h
  next =>
    have p := (mem_filter.mp h).1
    refine ⟨(parent_dvd p).1,?_⟩
    intro a ha
    exact (Nat.mem_primeFactors.mp (mem_filter.mp
      ((mem_powersetCard.mp (mem_filter.mp p).1).1 ha)).1).1.pos
  next => exact False.elim (notMem_empty _ h)

private theorem decode14 {N : ℕ} {z : ℕ × Finset ℕ} {a : ℕ}
    (hz : z ∈ keys14 N) (ha : a ∈ z.2) :
    z.2 = {a,prodPair z.2/a} ∧ a*(prodPair z.2/a) = prodPair z.2 := by
  have hp := (keyPair14 hz).2 a ha
  have hd : a ∣ prodPair z.2 := dvd_prod_of_mem id ha
  refine ⟨?_,Nat.mul_div_cancel' hd⟩
  have hc := (keyPair14 hz).1
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (z.2.erase a).card = 1 by rw [card_erase_of_mem ha,hc])
  have he : prodPair z.2 = a*b := by
    unfold prodPair
    rw [← mul_prod_erase _ _ ha,hb,prod_singleton]
  rw [he,Nat.mul_div_cancel_left _ hp,← hb,insert_erase ha]

theorem ordered14 {N : ℕ} (hn : 0 < N) (hl : 500 ≤ Real.log N) :
    2 * (total N (canonical12 N (cutoff14 N)) * Real.log N) ≤
      23.1*N * ∑ x ∈ (orientations14 N).image orient14, tripleWeight14 x := by
  have inj : Set.InjOn orient14 ↑(orientations14 N) := by
    rintro ⟨⟨s,P⟩,a⟩ hx ⟨⟨t,Q⟩,b⟩ hy he
    simp only [orient14,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,he⟩ := he
    obtain ⟨hx1,hx2⟩ := mem_sigma.mp hx
    obtain ⟨hy1,hy2⟩ := mem_sigma.mp hy
    have eq : P = Q := (decode14 hx1 hx2).1.trans
      (by rw [he]; exact (decode14 hy1 hy2).1.symm)
    rw [eq]
  refine (mul_le_mul_of_nonneg_left (joint14 hn hl) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [sum_image inj]
  unfold orientations14
  rw [sum_sigma,mul_sum,mul_sum]
  apply sum_congr rfl
  intro z hz
  have he (a : ℕ) (ha : a ∈ z.2) :
      tripleWeight14 (orient14 ⟨z,a⟩) = ((z.1*prodPair z.2:ℕ):ℝ)⁻¹ := by
    unfold tripleWeight14 orient14
    simp only [Nat.cast_mul]
    rw [mul_assoc,← mul_inv,← Nat.cast_mul,(decode14 hz ha).2, mul_inv]
  rw [sum_congr rfl he,sum_const,(keyPair14 hz).1,nsmul_eq_mul]
  push_cast
  ring

def box14 (A B C : Finset ℕ) := A ×ˢ (B ×ˢ C)
def invSum14 (A : Finset ℕ) := ∑ a ∈ A, (a:ℝ)⁻¹

theorem boxes14 {ι : Type} (I : Finset ι) (A B C : ι → Finset ℕ) (w : ι → ℝ)
    {N : ℕ} (hn : 0 < N) (hl : 500 ≤ Real.log N)
    (cover : (orientations14 N).image orient14 ⊆ I.biUnion fun i => box14 (A i) (B i) (C i))
    (cost : ∀ i ∈ I, invSum14 (A i) * invSum14 (B i) * invSum14 (C i) ≤ w i) :
    total N (canonical12 N (cutoff14 N)) * Real.log N ≤ 11.55*N * ∑ i ∈ I, w i := by
  have pos (x : Triple14) : 0 ≤ tripleWeight14 x := by unfold tripleWeight14; positivity
  have h : ∑ x ∈ (orientations14 N).image orient14, tripleWeight14 x ≤ ∑ i ∈ I, w i := by
    refine (sum_le_sum_of_subset_of_nonneg cover (fun x _ _ => pos x)).trans ?_
    have union (J : Finset ι) :
        ∑ x ∈ J.biUnion (fun i => box14 (A i) (B i) (C i)), tripleWeight14 x ≤
        ∑ i ∈ J, ∑ x ∈ box14 (A i) (B i) (C i), tripleWeight14 x := by
      induction J using Finset.induction_on with
      | empty => simp
      | @insert a J ha ih =>
        rw [biUnion_insert, sum_insert ha]
        refine le_trans ?_ (add_le_add le_rfl ih)
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun x _ => pos x)
    refine (union I).trans ?_
    apply sum_le_sum
    intro i hi
    refine le_trans (le_of_eq ?_) (cost i hi)
    unfold invSum14 box14 tripleWeight14
    rw [sum_product,mul_assoc,sum_mul_sum]
    simp_rw [sum_product,sum_mul_sum,mul_assoc,mul_sum]
  linarith only [ordered14 hn hl,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)]

end
end QuarterFifth.Dyadic11
