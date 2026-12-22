import Mathlib
noncomputable section
open Finset
open scoped Classical
/- Count all functions giving d outgoing arcs per vertex. The chance
of missing a fixed pair of large subsets is at most 4^(-n), and fewer
than 4^n pairs are large. Trim targets of excessive indegree before
symmetrizing. The lost targets cannot hide a rectangle of density τ. -/
namespace SparseWeb
variable {I : Type*} [Fintype I] [Nonempty I] {d k : ℕ}

def bad (d : ℕ) (A B : Finset I) : Finset (I × Fin d → I) :=
  Fintype.piFinset (fun t : I × Fin d => if t.1 ∈ A then Bᶜ else univ)

lemma count (d : ℕ) (A B : Finset I) :
    ((bad d A B).card : ℝ) / Fintype.card (I × Fin d → I) =
    ((Bᶜ.card : ℝ) / Fintype.card I) ^ (d*A.card) := by
  classical
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  let V (t : I × Fin d) := if t.1 ∈ A then Bᶜ else (univ : Finset I)
  change ((Fintype.piFinset V).card : ℝ) / _ = _
  rw [Fintype.card_piFinset, Fintype.card_fun, Nat.cast_prod,Nat.cast_pow]
  have hn : (Fintype.card I:ℝ)^Fintype.card (I × Fin d) =
      ∏ _ : I × Fin d, (Fintype.card I:ℝ) := by simp
  rw [hn,← Finset.prod_div_distrib, Fintype.prod_prod_type]
  have each (x : I) (j : Fin d) : ((V (x,j)).card:ℝ) / Fintype.card I =
      if x ∈ A then ((Bᶜ.card : ℝ) / Fintype.card I) else 1 := by
    by_cases hx : x ∈ A <;> simp [V,hx,h]
  simp_rw [each,prod_const,card_univ,Fintype.card_fin,ite_pow,one_pow]
  rw [Finset.prod_ite_mem,univ_inter,prod_const, pow_mul]

variable {α : ℝ}
lemma small (hk : (1-α)^k < (1:ℝ)/4) (hd : (k:ℝ) ≤ d*α)
    (A B : Finset I) (ha : α*Fintype.card I < A.card) (hb : α*Fintype.card I < B.card) :
    ((bad d A B).card : ℝ) / Fintype.card (I × Fin d → I) ≤ ((1:ℝ)/4)^Fintype.card I := by
  rw [count]
  let r := (Bᶜ.card : ℝ) / Fintype.card I
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hr1 : r ≤ 1 := by
    rw [show r = _ from rfl, div_le_one hn]
    exact_mod_cast card_le_univ Bᶜ
  have hr' : r ≤ 1-α := by
    unfold r
    rw [div_le_iff₀ hn, card_compl, Nat.cast_sub (card_le_univ _)]
    linarith
  have hmul : k*Fintype.card I ≤ d*A.card := by
    have hu : (k:ℝ)*Fintype.card I ≤ d*A.card :=
      (mul_le_mul_of_nonneg_right hd hn.le).trans (by rw [mul_assoc]; gcongr)
    exact_mod_cast hu
  calc
    _ ≤ r ^ (k*Fintype.card I) := pow_le_pow_of_le_one hr hr1 hmul
    _ = _ := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hr _) ((pow_le_pow_left₀ hr hr' _).trans hk.le) _

lemma rows (I : Type*) [Fintype I] [Nonempty I] {α : ℝ}
    (hk : (1-α)^k < (1:ℝ)/4) (hd : (k:ℝ) ≤ d*α) :
    ∃ f : I → Finset I, (∀ i, (f i).card ≤ d) ∧
      ∀ A B : Finset I, α*Fintype.card I < A.card → α*Fintype.card I < B.card →
        ∃ i ∈ A, ∃ j ∈ B, j ∈ f i := by
  classical
  let D := (univ : Finset (Finset I × Finset I)).filter fun p =>
    α*Fintype.card I < p.1.card ∧ α*Fintype.card I < p.2.card
  let W := D.biUnion fun p => bad d p.1 p.2
  let n := Fintype.card I
  let m := Fintype.card (I × Fin d → I)
  have hm : (0:ℝ) < m := by unfold m; positivity
  have ha : 0 < α := by
    by_contra! h
    have u := one_le_pow₀ (show (1:ℝ) ≤ 1-α by linarith) (n := k)
    linarith
  have hD : (D.card:ℝ) < 4^n := by
    have hsub : D ⊂ univ := by
      refine ⟨subset_univ _, fun h => ?_⟩
      have h0 := (mem_filter.mp (h (mem_univ (∅,∅)))).2.1
      simp at h0
      exact not_lt_of_ge (by positivity) h0
    have eq : (univ : Finset (Finset I × Finset I)).card = 4^n := by
      rw [card_univ,Fintype.card_prod,Fintype.card_finset,←mul_pow]
      rfl
    have hle := (card_lt_card hsub).trans_eq eq
    exact_mod_cast hle
  have hW : (W.card:ℝ) / m < 1 := by
    calc
      _ ≤ ((∑ p ∈ D, (bad d p.1 p.2).card : ℕ) : ℝ) / m :=
        div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) hm.le
      _ ≤ ∑ _p ∈ D, ((1:ℝ)/4)^n := by
        rw [Nat.cast_sum,Finset.sum_div]
        exact sum_le_sum fun p hp => small hk hd p.1 p.2
          (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
      _ = (D.card:ℝ) * ((1:ℝ)/4)^n := by rw [sum_const,nsmul_eq_mul]
      _ < 4^n * ((1:ℝ)/4)^n := mul_lt_mul_of_pos_right hD (by positivity)
      _ = 1 := by rw [←mul_pow];norm_num
  have lt : W.card < (univ : Finset (I × Fin d → I)).card := by
    rw [card_univ]
    exact_mod_cast (div_lt_one hm).mp hW
  obtain ⟨g,_,hg⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨fun i => univ.image (fun j => g (i,j)), fun i =>
    card_image_le.trans (by simp), ?_⟩
  intro A B hA hB
  by_contra! h
  apply hg
  refine mem_biUnion.mpr ⟨(A,B),mem_filter.mpr ⟨mem_univ _,hA,hB⟩,?_⟩
  apply Fintype.mem_piFinset.mpr
  rintro ⟨i,j⟩
  dsimp
  split
  · next hi =>
      exact mem_compl.mpr (fun e => h i hi _ e (mem_image.mpr ⟨j,mem_univ _,rfl⟩))
  · apply mem_univ

def inc (f : I → Finset I) (j : I) := univ.filter fun i => j ∈ f i
def heavy (f : I → Finset I) (D : ℕ) := univ.filter fun j => D < (inc f j).card

lemma cap {D : ℕ} {α : ℝ} (hp : 0 < D) (hD : (d:ℝ) ≤ D*α)
    (f : I → Finset I) (hf : ∀ i, (f i).card ≤ d) :
    ((heavy f D).card:ℝ) ≤ α * Fintype.card I := by
  have hcount : (heavy f D).card * D ≤ Fintype.card I * d := calc
    _ = ∑ _j ∈ heavy f D, D := by simp
    _ ≤ ∑ j ∈ heavy f D, (inc f j).card := sum_le_sum fun j hj => (mem_filter.mp hj).2.le
    _ ≤ ∑ j, (inc f j).card := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = ∑ i, (f i).card := by
      simp only [inc,card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [←card_filter,filter_mem_eq_inter,univ_inter]
    _ ≤ ∑ _i : I, d := sum_le_sum fun i _ => hf i
    _ = _ := by simp
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hp : (0:ℝ) < D)
  calc
    _ ≤ (Fintype.card I:ℝ) * d := by exact_mod_cast hcount
    _ ≤ ↑(Fintype.card I) * (D * α) := by gcongr
    _ = _ := by ring

lemma symm {D : ℕ} (f : I → Finset I) (hf : ∀ i, (f i).card ≤ d) :
    ∃ nb : I → Finset I, (∀ i, i ∈ nb i) ∧ (∀ i j, j ∈ nb i → i ∈ nb j) ∧
      (∀ i, (nb i).card ≤ d + D + 1) ∧
      (∀ i j, j ∈ f i → j ∉ heavy f D → j ∈ nb i) := by
  classical
  let g (i : I) := f i \ heavy f D
  have hin (i : I) : (inc g i).card ≤ D := by
    by_cases h : i ∈ heavy f D
    · simp [inc,g,h]
    · have le : (inc f i).card ≤ D := le_of_not_gt fun hc =>
        h (mem_filter.mpr ⟨mem_univ _,hc⟩)
      simpa [inc,g,h] using le
  refine ⟨fun i => insert i (g i ∪ inc g i), fun _ => mem_insert_self ..,?_,?_,?_⟩
  · simp [inc, or_comm,or_left_comm,or_assoc,eq_comm]
  · intro i
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add ((card_le_card sdiff_subset).trans (hf i)) (hin i))) _
  · intro i j hj hh
    exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨hj,hh⟩))

lemma bound {τ α : ℝ} (ha : 0 < α) (ht : α + α ≤ τ)
    (A B S : Finset I) (hs : (S.card:ℝ) ≤ α*Fintype.card I)
    (hn : α*Fintype.card I < A.card → α*Fintype.card I < (B \ S).card → False) :
    (A.card:ℝ) * B.card ≤ τ * Fintype.card I * Fintype.card I := by
  have ht0 : 0 < τ := by linarith
  have h1 : (A.card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ A
  have h2 : (B.card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ B
  by_cases he : α*Fintype.card I < A.card
  · have hb' : (B.card:ℝ) ≤ τ*Fintype.card I := by
      have hh : (B.card:ℝ) ≤ (B \ S).card + (S.card:ℝ) := by
        exact_mod_cast card_le_card_sdiff_add_card
      have hbs := le_of_not_gt (hn he)
      linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]
    rw [mul_comm (A.card:ℝ)]
    gcongr
  · have h3 := (le_of_not_gt he).trans (mul_le_mul_of_nonneg_right
      (show α ≤ τ by linarith) (Nat.cast_nonneg _))
    gcongr

lemma density (A B : I → Prop) :
    univ.expect (fun i : I => univ.expect (fun j : I => if A i ∧ B j then (1:ℝ) else 0)) =
    ((univ.filter A).card:ℝ)*(univ.filter B).card / Fintype.card I / Fintype.card I := by
  simp_rw [expect_eq_sum_div_card,card_univ,← Finset.sum_div]
  have row (i : I) :
      (∑ j, if A i ∧ B j then (1:ℝ) else 0) =
      if A i then ((univ.filter B).card:ℝ) else 0 := by
    by_cases h : A i <;> simp [h,sum_boole]
  simp_rw [row]
  rw [←sum_filter,sum_const,nsmul_eq_mul]

end SparseWeb
end

open SparseWeb Finset
theorem Conjectures.Bsd.ClosureWebExistsHits : (by classical exact ∀ {τ : ℝ}, 0 < τ → ∃ d : ℕ, ∀ (I : Type*) [Fintype I] [Nonempty I], ∃ nb : I → Finset I, (∀ i : I, i ∈ nb i) ∧ (∀ i j : I, j ∈ nb i → i ∈ nb j) ∧ (∀ i : I, (nb i).card ≤ d) ∧ (∀ (A B : I → Prop), (∀ i j : I, j ∈ nb i → ¬(A i ∧ B j)) → Finset.expect (Finset.univ : Finset I) (fun i : I => Finset.expect (Finset.univ : Finset I) (fun j : I => if A i ∧ B j then (1 : ℝ) else 0)) ≤ τ)) := by
  classical
  intro τ hτ
  let α := τ/2
  have ha : 0 < α := half_pos hτ
  have rate (k : ℕ) : ∃ d : ℕ, 0 < d ∧ (k:ℝ) ≤ d*α := by
    obtain ⟨d,hd⟩ := exists_nat_gt ((k:ℝ)/α)
    exact ⟨d,by exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ (k:ℝ)/α) hd,
      ((div_lt_iff₀ ha).mp hd).le⟩
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ)<1/4)
    (show 1-α < 1 by linarith)
  obtain ⟨d,_,hd⟩ := rate k
  obtain ⟨D,hp,hD⟩ := rate d
  refine ⟨d+D+1,?_⟩
  intro I _ _
  obtain ⟨f,hf,he⟩ := rows I hk hd
  obtain ⟨nb,hi,hj,hc,hg⟩ := SparseWeb.symm (D := D) f hf
  refine ⟨nb,hi,hj,hc,?_⟩
  intro A B hm
  have hn : (0:ℝ) < Fintype.card I := by positivity
  rw [density,div_le_iff₀ hn,div_le_iff₀ hn]
  apply bound ha (by unfold α; linarith) _ _ _ (cap hp hD f hf)
  intro hA hB
  obtain ⟨i,hi,j,hj,hij⟩ := he _ _ hA hB
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
  exact hm i j (hg _ _ hij h2) ⟨(mem_filter.mp hi).2,(mem_filter.mp h1).2⟩
