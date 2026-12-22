import Conjectures.Goldbach.RoughShortSubsetIncidenceAndRankMoments.Rows
import Conjectures.Goldbach.RoughShortSubsetIncidenceAndRankMoments.Flow
open Finset ShortRank
set_option maxHeartbeats 2400000 in

theorem Conjectures.Goldbach.RoughShortSubsetIncidenceAndRankMoments : (by
  classical
  exact
    ∀ (V I : Finset ℕ) (F : ℕ → Finset ℕ) (c ν b : ℕ → ℝ)
      (e : Finset ℕ → ℝ) (a A w : ℝ) (l j : ℕ),
    let m := fun S : Finset ℕ => ∑ p ∈ S, c p
    let M := fun S : Finset ℕ => A * (∏ p ∈ S, ν p) + e S
    let T := V.powerset.filter fun S => m S ≤ a
    let U := T.filter fun S => S.card = j
    let X := ∑ S ∈ T, (a - m S) * (w - 1)^S.card * M S
    let Y := (l : ℝ) * ∑ S ∈ U, (a - m S) * M S
    0 < a → a < 1 → 0 ≤ A → 1 ≤ w → 1 - 1 / w < a →
    0 < l → j ≤ l → (j : ℝ) < a * (l : ℝ) →
    (∀ p ∈ V, 0 ≤ c p ∧ 0 ≤ ν p) →
    (∀ i ∈ I, F i ⊆ V ∧ m (F i) ≤ 1 ∧ 0 ≤ b i) →
    (∀ S ∈ T, 0 ≤ e S ∧ (∑ i ∈ I.filter (fun i => S ⊆ F i), b i) ≤ M S) →
    (a - 1 + 1 / w) * (∑ i ∈ I, b i * w^(F i).card) ≤ X ∧
    X ≤ a * (A * (∏ p ∈ V, (1 + (w - 1) * ν p)) +
      ∑ S ∈ T, (w - 1)^S.card * e S) ∧
    (a * (l : ℝ) - (j : ℝ)) * (Nat.choose l j : ℝ) *
      (∑ i ∈ I.filter (fun i => (F i).card = l), b i) ≤ Y ∧
    (j.factorial : ℝ) * Y ≤ a * (l : ℝ) * (A * (∑ p ∈ V, ν p)^j +
      (j.factorial : ℝ) * ∑ S ∈ U, e S)) := by
  classical
  intro V I F c ν b e a A w l j m M T U X Y ha _ hA hw _ hl _ _ hV hI hT
  have bn : ∀ i ∈ I, 0 ≤ b i := fun i hi => (hI i hi).2.2
  have nν : ∀ p ∈ V, 0 ≤ ν p := fun p h => (hV p h).2
  have nn (S : Finset ℕ) (h : S ⊆ V) : 0 ≤ ∏ p ∈ S, ν p :=
    prod_nonneg fun p g => nν p (h g)
  have wn (S : Finset ℕ) : 0 ≤ (w-1)^S.card := pow_nonneg (sub_nonneg.mpr hw) _
  have sub : ∀ S ∈ T, S ⊆ V := fun _ h => mem_powerset.mp (mem_filter.mp h).1
  have ok : ∀ S ∈ T, 0 ≤ a - m S := fun _ h => sub_nonneg.mpr (mem_filter.mp h).2
  have small : ∀ S ∈ T, a - m S ≤ a := fun S h =>
    sub_le_self _ (sum_nonneg fun p g => (hV p (sub S h g)).1)
  have mn : ∀ S ∈ T, 0 ≤ M S := fun S h => by
    exact add_nonneg (mul_nonneg hA (nn S (sub S h))) (hT S h).1
  have us : U ⊆ T := filter_subset _ _
  have up : U ⊆ powersetCard j V :=
    fun S h => mem_powersetCard.mpr ⟨sub S (us h),(mem_filter.mp h).2⟩
  refine ⟨?_,?_,?_,?_⟩
  · let G := fun S : Finset ℕ => (a - m S) * (w-1)^S.card
    apply le_trans _ (transport (F:=F) (G:=G) (D:=T) (M:=M) (Subset.refl I) bn
      (fun S h => (hT S h).2) (fun S h => mul_nonneg (ok S h) (wn S)))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (bn i hi)
    apply (moment (F i) c a w hw (hI i hi).2.1).trans
    apply drop_long (G:=G) (F i).powerset (F i)
    · exact fun S hs => mem_powerset.mpr (mem_filter.mp hs).2
    · intro S hs hn
      have u := mem_powerset.mp hs
      have t : a ≤ m S := le_of_not_ge (fun z => hn (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_powerset.mpr (u.trans (hI i hi).1),z⟩,u⟩))
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr t) (wn S)
  · have p : ∑ S ∈ T, (w-1)^S.card * ∏ q ∈ S, ν q ≤ ∏ q ∈ V, (1+(w-1)*ν q) := by
      rw [prod_one_add]
      simp only [prod_mul_distrib,prod_const]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun S hs _ => mul_nonneg (wn S) (nn S (mem_powerset.mp hs))
    calc
      X ≤ a * ∑ S ∈ T, (w-1)^S.card * M S := by
        rw [mul_sum]
        apply sum_le_sum
        intro S h
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (small S h) (wn S)) (mn S h)
      _ = a * (A * (∑ S ∈ T, (w-1)^S.card * ∏ q ∈ S, ν q) +
          ∑ S ∈ T, (w-1)^S.card * e S) := by
        rw [mul_sum (a:=A),← sum_add_distrib]
        congr 1
        exact sum_congr rfl fun S _ => by dsimp [M];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left p hA) _) ha.le
  · let J := I.filter fun i => (F i).card = l
    let G := fun S : Finset ℕ => a - m S
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (transport (F:=F) (G:=G) (D:=U) (M:=M) (show J ⊆ I from filter_subset _ _) bn
        (fun S h => (hT S (us h)).2) (fun S h => ok S (us h))) (Nat.cast_nonneg l))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi',eq⟩ := mem_filter.mp hi
    rw [mul_comm _ (b i),mul_left_comm (l:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (bn i hi')
    apply (rank_cost (F i) c a l j eq hl (hI i hi').2.1).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg l)
    apply drop_long (G:=G) (powersetCard j (F i)) (F i)
    · intro S hs
      obtain ⟨u,v⟩ := mem_filter.mp hs
      exact mem_powersetCard.mpr ⟨v,(mem_filter.mp u).2⟩
    · intro S hs hn
      obtain ⟨u,v⟩ := mem_powersetCard.mp hs
      exact sub_nonpos.mpr (le_of_not_ge fun z => hn (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_powerset.mpr (u.trans (hI i hi').1),z⟩,v⟩,u⟩))
  · have p : (j.factorial:ℝ) * (∑ S ∈ U, ∏ q ∈ S, ν q) ≤ (∑ q ∈ V, ν q)^j :=
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg up
        (fun S hs _ => nn S (mem_powersetCard.mp hs).1)) (Nat.cast_nonneg _)).trans
        (distinct V ν nν j)
    have t : ∑ S ∈ U, (a-m S)*M S ≤ a * ∑ S ∈ U, M S := by
      rw [mul_sum]
      exact sum_le_sum fun S h => mul_le_mul_of_nonneg_right (small S (us h)) (mn S (us h))
    calc
      _ ≤ (j.factorial:ℝ) * (l * (a * ∑ S ∈ U, M S)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      _ = a*l * (A*((j.factorial:ℝ)*(∑ S ∈ U, ∏ q ∈ S, ν q)) +
          (j.factorial:ℝ) * ∑ S ∈ U, e S) := by
        dsimp only [M]
        rw [sum_add_distrib,← mul_sum]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left p hA) _) (by positivity)
