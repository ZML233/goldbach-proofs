import Mathlib
open Finset

private theorem extend (P : Finset ℕ) (k : ℕ) (f : Finset ℕ → ℚ) :
    (∑ A ∈ P.powersetCard k, ∑ i ∈ P \ A, f (insert i A)) =
    ((k:ℚ)+1) * ∑ A ∈ P.powersetCard (k+1), f A := by
  let T := Sigma (fun _ : Finset ℕ => ℕ)
  let g : T → T := fun z => ⟨insert z.2 z.1,z.2⟩
  let h : T → T := fun z => ⟨z.1.erase z.2,z.2⟩
  have eq : (∑ A ∈ P.powersetCard k, ∑ i ∈ P \ A, f (insert i A)) =
      ∑ B ∈ P.powersetCard (k+1), ∑ _j ∈ B, f B := by
    rw [sum_sigma',sum_sigma']
    refine sum_bij' (fun z _ => g z) (fun z _ => h z) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A,i⟩ hz
      obtain ⟨ha,hi⟩ := mem_sigma.mp hz
      obtain ⟨hp,hk⟩ := mem_powersetCard.mp ha
      obtain ⟨hip,hni⟩ := mem_sdiff.mp hi
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hip hp,by simp [g,card_insert_of_notMem hni,hk]⟩,mem_insert_self _ _⟩
    · rintro ⟨A,i⟩ hz
      obtain ⟨ha,hi⟩ := mem_sigma.mp hz
      obtain ⟨hp,hk⟩ := mem_powersetCard.mp ha
      change i ∈ A at hi
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr
        ⟨(erase_subset _ _).trans hp,by simp [h,card_erase_of_mem hi,hk]⟩,
        mem_sdiff.mpr ⟨hp hi,notMem_erase _ _⟩⟩
    · rintro ⟨A,i⟩ hz
      have hni : i ∉ A := (mem_sdiff.mp (mem_sigma.mp hz).2).2
      simp [h,g,hni]
    · rintro ⟨A,i⟩ hz
      have hi : i ∈ A := (mem_sigma.mp hz).2
      simp [h,g,insert_erase hi]
    · exact fun _ _ => rfl
  rw [eq,mul_sum]
  refine sum_congr rfl fun B hB => ?_
  simp [(mem_powersetCard.mp hB).2]

private def weight (P Q : Finset ℕ) (k l : ℕ) (c : Finset ℕ → Finset ℕ → ℚ) :=
  ∑ z ∈ (P.powersetCard k) ×ˢ (Q.powersetCard l),
    ∑ i ∈ P \ z.1, ∑ _j ∈ Q \ z.2, c (insert i z.1) z.2

private theorem mass (P Q : Finset ℕ) (k l : ℕ) (c : Finset ℕ → Finset ℕ → ℚ) :
    weight P Q k l c = ((Q.card-l:ℕ):ℚ) * ((k:ℚ)+1) *
    ∑ z ∈ (P.powersetCard (k+1)) ×ˢ (Q.powersetCard l), c z.1 z.2 := by
  unfold weight
  rw [sum_product_right,sum_product_right,mul_sum]
  refine sum_congr rfl fun B hb => ?_
  obtain ⟨hB,hc⟩ := mem_powersetCard.mp hb
  have h := extend P k (fun A => c A B)
  rw [mul_assoc,← h]
  simp_rw [mul_sum]
  refine sum_congr rfl fun A _ => sum_congr rfl fun i _ => ?_
  simp [card_sdiff_of_subset hB,hc]

private theorem flipSum (P Q : Finset ℕ) (k l : ℕ) (c : Finset ℕ → Finset ℕ → ℚ) :
    (∑ z ∈ (P.powersetCard k) ×ˢ (Q.powersetCard l), ∑ _i ∈ P \ z.1,
       ∑ j ∈ Q \ z.2, c z.1 (insert j z.2)) = weight Q P l k (fun B A => c A B) := by
  unfold weight
  rw [sum_product,sum_product_right]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  exact sum_comm

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.Hpz29sQuotaLast : (by
  classical
  exact
    ∀ (P Q : Finset ℕ) (k l : ℕ) (c : Finset ℕ → Finset ℕ → ℚ),
      k < P.card → l < Q.card →
      let pool := fun a b => (P.powersetCard a) ×ˢ (Q.powersetCard b)
      let avg := fun a b => (∑ z ∈ pool a b, c z.1 z.2) / ((pool a b).card : ℚ)
      (avg (k+1) l ≤ avg k (l+1) ↔
        (∑ z ∈ pool k l, ∑ i ∈ P \ z.1, ∑ j ∈ Q \ z.2,
          (c (insert i z.1) z.2 - c z.1 (insert j z.2))) ≤ 0)) := by
  classical
  intro P Q k l c hk hl pool avg
  let x := ((Q.card-l:ℕ):ℚ) * ((k:ℚ)+1)
  let y := ((P.card-k:ℕ):ℚ) * ((l:ℚ)+1)
  let a := (pool (k+1) l).card
  let b := (pool k (l+1)).card
  have left (f : Finset ℕ → Finset ℕ → ℚ) :
      (∑ z ∈ pool k l, ∑ i ∈ P \ z.1, ∑ _j ∈ Q \ z.2, f (insert i z.1) z.2) =
      x * ∑ z ∈ pool (k+1) l, f z.1 z.2 := mass P Q k l f
  have right (f : Finset ℕ → Finset ℕ → ℚ) :
      (∑ z ∈ pool k l, ∑ _i ∈ P \ z.1, ∑ j ∈ Q \ z.2, f z.1 (insert j z.2)) =
      y * ∑ z ∈ pool k (l+1), f z.1 z.2 := by
    unfold pool y
    rw [flipSum,mass,sum_product_right,sum_product]
  have equal : x*a = y*b := by
    have h := (left (fun _ _ => 1)).symm.trans (right (fun _ _ => 1))
    simpa [a,b] using h
  have xp : 0 < x := by
    have : 0 < Q.card-l := Nat.sub_pos_of_lt hl
    unfold x
    positivity
  have ap : 0 < (a:ℚ) := by
    exact_mod_cast card_pos.mpr (show (pool (k+1) l).Nonempty from
      (powersetCard_nonempty.mpr hk).product (powersetCard_nonempty.mpr hl.le))
  have bp : 0 < (b:ℚ) := by
    exact_mod_cast card_pos.mpr (show (pool k (l+1)).Nonempty from
      (powersetCard_nonempty.mpr hk.le).product (powersetCard_nonempty.mpr hl))
  simp_rw [sum_sub_distrib]
  rw [left,right,sub_nonpos]
  unfold avg
  rw [div_le_div_iff₀ ap bp]
  let u := ∑ z ∈ pool (k+1) l, c z.1 z.2
  let v := ∑ z ∈ pool k (l+1), c z.1 z.2
  change u * (b:ℚ) ≤ v * (a:ℚ) ↔ x*u ≤ y*v
  have eq := congrArg (fun s : ℚ => v*s) equal
  constructor
  · intro h
    apply le_of_mul_le_mul_right _ bp
    linarith only [mul_le_mul_of_nonneg_left h xp.le,eq]
  · intro h
    apply le_of_mul_le_mul_left _ xp
    linarith only [mul_le_mul_of_nonneg_right h bp.le,eq]
