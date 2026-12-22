import Mathlib

namespace LanternAssembly

theorem tileSet {I J L : Type*} [Finite J] [Finite L] (s : J × L ≃ I)
    (t : J → Finset L) (δ : ℝ)
    (ht : ∀ x, ((t x).card : ℝ) ≤ δ * Nat.card L) :
    ∃ u : Finset I, (∀ x i, i ∈ t x → s (x,i) ∈ u) ∧ (u.card : ℝ) ≤ δ * Nat.card I := by
  classical
  let _ := Fintype.ofFinite J
  let v : J → Finset I := fun x => (t x).image (fun i => s (x,i))
  refine ⟨Finset.univ.biUnion v, ?_, ?_⟩
  · intro x i hi
    exact Finset.mem_biUnion.mpr
      ⟨x, Finset.mem_univ x, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  · calc
      ((Finset.univ.biUnion v).card : ℝ) ≤ ↑(∑ x : J, (t x).card) := by
        apply Nat.cast_le.mpr
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      _ = ∑ x : J, ((t x).card : ℝ) := Nat.cast_sum _ _
      _ ≤ ∑ _x : J, δ * Nat.card L := Finset.sum_le_sum (fun x _ => ht x)
      _ = δ * Nat.card I := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_congr s, Nat.card_prod, Nat.cast_mul, Nat.card_eq_fintype_card (α := J)]
        exact mul_left_comm _ _ _

end LanternAssembly

open LanternAssembly


theorem Conjectures.Bsd.ClosureSup2RcLanternTile : (by classical exact ∀ {K I J L : Type*} [NormedRing K] [Finite J] [Finite L]
  (S : I → I → Prop) (s : J × L ≃ I) {h δ ε : ℝ} {a : J → Matrix L L K},
  (let weight : K → ℝ := fun a => if a = 0 then 0 else max 1 ‖a‖;
   let GuardI : ℝ → Matrix I I K → Prop := fun u A => ∀ i : I, ∑' j : I, weight (A i j) ≤ Real.exp u;
   let GuardL : ℝ → Matrix L L K → Prop := fun u A => ∀ i : L, ∑' j : L, weight (A i j) ≤ Real.exp u;
   let LanternI : ℝ → ℝ → ℝ → (I → I → Prop) → Matrix I I K → Prop := fun h δ ε S A =>
     GuardI h A ∧ ∃ (B U V : Matrix I I K) (t : Finset I),
       GuardI h B ∧ GuardI h U ∧ GuardI h V ∧
       (∀ i j, ¬ S i j → B i j = 0) ∧
       (∀ i j, i ∉ t → V i j = 0) ∧
       (t.card : ℝ) ≤ δ * Nat.card I ∧
       ∀ i j, ‖A i j - B i j - ∑' k, U i k * V k j‖ ≤ Real.exp ε;
   let LanternL : ℝ → ℝ → ℝ → (L → L → Prop) → Matrix L L K → Prop := fun h δ ε S A =>
     GuardL h A ∧ ∃ (B U V : Matrix L L K) (t : Finset L),
       GuardL h B ∧ GuardL h U ∧ GuardL h V ∧
       (∀ i j, ¬ S i j → B i j = 0) ∧
       (∀ i j, i ∉ t → V i j = 0) ∧
       (t.card : ℝ) ≤ δ * Nat.card L ∧
       ∀ i j, ‖A i j - B i j - ∑' k, U i k * V k j‖ ≤ Real.exp ε;
   let tile : (J → Matrix L L K) → Matrix I I K := fun a => Matrix.of fun i j =>
     if (s.symm i).1 = (s.symm j).1 then a (s.symm i).1 (s.symm i).2 (s.symm j).2 else 0;
   (∀ x, LanternL h δ ε (fun (i j : L) => S (s (x, i)) (s (x, j))) (a x)) → LanternI h δ ε S (tile a))) := by
  classical
  intro K I J L _ _ _ S s h δ ε a weight gI gL lI lL tile H
  let _ := Fintype.ofFinite J
  let _ := Fintype.ofFinite L
  have entry (A : J → Matrix L L K) (x y : J) (i j : L) :
      tile A (s (x,i)) (s (y,j)) = if x = y then A x i j else 0 := by
    simp only [tile, Matrix.of_apply, Equiv.symm_apply_apply]
  have guard (A : J → Matrix L L K) (G : ∀ x, gL h (A x)) : gI h (tile A) := by
    intro r
    obtain ⟨⟨x,i⟩,rfl⟩ := s.surjective r
    rw [← s.tsum_eq, tsum_fintype, Fintype.sum_prod_type,
      Finset.sum_eq_single x]
    · simpa only [entry, ↓reduceIte, tsum_fintype] using G x i
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro j _
      rw [entry, ite_eq_right (Ne.symm hy)]
      simp [weight]
    · simp
  have ga : ∀ x, gL h (a x) := fun x => (H x).1
  have rest := fun x => (H x).2
  choose B U V t prop using rest
  obtain ⟨u, hu, hcard⟩ := tileSet s t δ (fun x => (prop x).2.2.2.2.2.1)
  refine ⟨guard a ga, tile B, tile U, tile V, u,
    guard B (fun x => (prop x).1), guard U (fun x => (prop x).2.1),
    guard V (fun x => (prop x).2.2.1), ?_, ?_, hcard, ?_⟩
  · intro r c hrc
    obtain ⟨⟨x,i⟩,rfl⟩ := s.surjective r
    obtain ⟨⟨y,j⟩,rfl⟩ := s.surjective c
    rw [entry]
    split
    · subst y
      exact (prop x).2.2.2.1 i j hrc
    · rfl
  · intro r c hr
    obtain ⟨⟨x,i⟩,rfl⟩ := s.surjective r
    obtain ⟨⟨y,j⟩,rfl⟩ := s.surjective c
    rw [entry]
    split
    · exact (prop x).2.2.2.2.1 i j (fun hi => hr (hu x i hi))
    · rfl
  · intro r c
    obtain ⟨⟨x,i⟩,rfl⟩ := s.surjective r
    obtain ⟨⟨y,j⟩,rfl⟩ := s.surjective c
    rw [← s.tsum_eq, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst y
        simpa only [entry, ↓reduceIte, tsum_fintype] using (prop x).2.2.2.2.2.2 i j
      · simpa [entry, hxy] using (Real.exp_pos ε).le
    · intro z _ hz
      apply Finset.sum_eq_zero
      intro k _
      rw [entry, ite_eq_right (Ne.symm hz), zero_mul]
    · simp
