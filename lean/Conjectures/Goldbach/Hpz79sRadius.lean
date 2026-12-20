import Mathlib
open Finset


theorem Conjectures.Goldbach.Hpz79sRadius : (by
  classical
  exact
    ∀ (U : Finset ℕ) (m t d : ℕ), d < m → m + t ≤ U.card →
      let L := U.powersetCard m
      let R := U.powersetCard t
      let err := fun (X : Finset ℕ) (b : Finset ℕ → Prop) =>
        (R.filter fun Y => ¬ (b Y ↔ Disjoint X Y)).card
      let h := Nat.choose (U.card - m) t - Nat.choose (U.card - m - (d+1)) t
      (∀ (F : Finset (Finset ℕ)) (b : Finset ℕ → Prop), F ⊆ L →
        (∀ X ∈ F, err X b < h) → ∀ X ∈ F, ∀ Z ∈ F, (X \ Z).card ≤ d) ∧
      (m + d + 1 ≤ U.card → ∃ X ∈ L, ∃ Z ∈ L, ∃ b : Finset ℕ → Prop,
        (X \ Z).card = d+1 ∧ err X b = h ∧ err Z b = h)) := by
  classical
  intro U m t d hd hu L R err h
  let G := fun X : Finset ℕ => R.filter fun Y => Disjoint X Y
  have cnt (X : Finset ℕ) (hx : X ⊆ U) : (G X).card = (U.card-X.card).choose t := by
    have e : G X = (U \ X).powersetCard t := by
      ext Y
      simp only [G,R,mem_filter,mem_powersetCard,subset_iff,mem_sdiff,disjoint_left]
      grind
    rw [e,card_powersetCard,card_sdiff_of_subset hx]
  have inter (X Z : Finset ℕ) : G X ∩ G Z = G (X ∪ Z) := by
    ext; simp [G]; tauto
  have diff (X Z : Finset ℕ) (hx : X ∈ L) (hz : Z ∈ L) :
      (G X \ G Z).card = (U.card-m).choose t - (U.card-m-(X \ Z).card).choose t := by
    obtain ⟨sx,cx⟩ := mem_powersetCard.mp hx
    obtain ⟨sz,cz⟩ := mem_powersetCard.mp hz
    have e := card_sdiff_add_card X Z
    rw [card_sdiff,inter,union_comm Z X,cnt X sx,cnt _ (union_subset sx sz),cx,
      show U.card - (X ∪ Z).card = U.card-m-(X \ Z).card by omega]
  constructor
  · intro F b hf he X hx Z hz
    by_contra! big
    have lower (A B : Finset ℕ) (ha : A ∈ L) (hb : B ∈ L) (hh : d < (A \ B).card) :
        h ≤ (G A \ G B).card := by
      rw [diff A B ha hb]
      exact Nat.sub_le_sub_left (Nat.choose_le_choose _ (by omega)) _
    have rev : d < (Z \ X).card := by
      have e := card_sdiff_add_card X Z
      have f := card_sdiff_add_card Z X
      rw [union_comm] at f
      have := (mem_powersetCard.mp (hf hx)).2
      have := (mem_powersetCard.mp (hf hz)).2
      omega
    have lo := lower X Z (hf hx) (hf hz) big
    have lr := lower Z X (hf hz) (hf hx) rev
    let bad := fun A => R.filter fun Y => ¬ (b Y ↔ Disjoint A Y)
    have sub : (G X \ G Z) ∪ (G Z \ G X) ⊆ bad X ∪ bad Z := by
      intro Y
      simp only [G,bad,mem_union,mem_sdiff,mem_filter]
      tauto
    have hs := (card_le_card sub).trans (card_union_le _ _)
    rw [card_union_of_disjoint (by simp only [disjoint_left,mem_sdiff]; tauto)] at hs
    have bx : (bad X).card < h := he X hx
    have bz : (bad Z).card < h := he Z hz
    omega
  · intro hn
    obtain ⟨X,sx,cx⟩ := exists_subset_card_eq (show m ≤ U.card by omega)
    obtain ⟨A,sa,ca⟩ := exists_subset_card_eq (show d+1 ≤ X.card by omega)
    obtain ⟨B,sb,cb⟩ := exists_subset_card_eq (show d+1 ≤ (U \ X).card by
      rw [card_sdiff_of_subset sx]; omega)
    let Z := (X \ A) ∪ B
    have hx : X ∈ L := mem_powersetCard.mpr ⟨sx,cx⟩
    have hz : Z ∈ L := by
      apply mem_powersetCard.mpr
      refine ⟨union_subset (sdiff_subset.trans sx) (sb.trans sdiff_subset),?_⟩
      unfold Z
      rw [card_union_of_disjoint (disjoint_left.mpr fun i hi hb =>
        (mem_sdiff.mp (sb hb)).2 (mem_sdiff.mp hi).1),card_sdiff_of_subset sa]
      omega
    have e : X \ Z = A := by
      ext i
      simp only [Z,mem_sdiff,mem_union]
      have := @sa i
      have := fun hi => (mem_sdiff.mp (@sb i hi)).2
      tauto
    have f : Z \ X = B := by
      ext i
      simp only [Z,mem_sdiff,mem_union]
      have := fun hi => (mem_sdiff.mp (@sb i hi)).2
      tauto
    let b := fun Y => Disjoint X Y ∧ Disjoint Z Y
    have ex : err X b = (G X \ G Z).card := by
      unfold err
      congr 1
      ext; simp only [b,G,mem_sdiff,mem_filter]; tauto
    have ez : err Z b = (G Z \ G X).card := by
      unfold err
      congr 1
      ext; simp only [b,G,mem_sdiff,mem_filter]; tauto
    exact ⟨X,hx,Z,hz,b,by rw [e,ca],by rw [ex,diff X Z hx hz,e,ca],
      by rw [ez,diff Z X hz hx,f,cb]⟩


