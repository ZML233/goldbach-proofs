import Conjectures.MolsTen.FiveNetWeightTwentyAndTwoRelationObstructions.FlowBridge

theorem Conjectures.MolsTen.FiveNetWeightTwentyAndTwoRelationObstructions : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Net4 : Type := Fin 4 → Grid → Letter
  let Net6 : Type := Fin 6 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop :=
    fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j : Fin 5, i ≠ j → Joint (P i) (P j)
  let Four : Net4 → Prop := fun F => ∀ i j : Fin 4, i ≠ j → Joint (F i) (F j)
  let Six : Net6 → Prop := fun Q => ∀ i j : Fin 6, i ≠ j → Joint (Q i) (Q j)
  let IsRel : Net → (Fin 5 → Finset Letter) → Prop :=
    fun P S => ∀ x : Grid, Even (Finset.univ.filter (fun i : Fin 5 => P i x ∈ S i)).card
  let IsRel4 : Net4 → (Fin 4 → Finset Letter) → Prop :=
    fun F R => ∀ x : Grid, Even (Finset.univ.filter (fun i : Fin 4 => F i x ∈ R i)).card
  let IncMat6 : Net6 → Matrix Grid (Fin 6 × Letter) (ZMod 2) :=
    fun Q x l => if Q l.1 x = l.2 then 1 else 0
  let S24446 : Fin 5 → Finset Letter :=
    ![({0, 1} : Finset Letter), {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3, 4, 5}]
  let S44444 : Fin 5 → Finset Letter :=
    ![({0, 1, 2, 3} : Finset Letter), {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}]
  let NormWeight20 : Net → Prop := fun P =>
    Five P ∧
    (∀ x : Grid, P 0 x = x.1 ∧ P 1 x = x.2) ∧
    (IsRel P S24446 ∨ IsRel P S44444)
  exact
    ((∀ (P : Net) (S : Fin 5 → Finset Letter),
       Five P → IsRel P S →
       (((S 0).card, (S 1).card, (S 2).card, (S 3).card, (S 4).card) = (2, 4, 4, 4, 6) ∨
        ((S 0).card, (S 1).card, (S 2).card, (S 3).card, (S 4).card) = (4, 4, 4, 4, 4)) →
       ∃ P' : Net, NormWeight20 P') ∧
     (∀ Q : Net6, Six Q →
       Module.finrank (ZMod 2) (LinearMap.range (IncMat6 Q).mulVecLin) ≤ 53 ∧
       7 ≤ Module.finrank (ZMod 2) (LinearMap.ker (IncMat6 Q).mulVecLin)) ∧
     (∀ (F : Net4) (R1 R2 : Fin 4 → Finset Letter),
       Four F → IsRel4 F R1 → IsRel4 F R2 → R1 ≠ R2 →
       (∀ i : Fin 4, (R1 i).card = 4 ∧ (R2 i).card = 4) →
       (∀ i : Fin 4, (R1 i ∩ R2 i).card = 1 ∨ (R1 i ∩ R2 i).card = 2) ∧
       (∑ i : Fin 4, (R1 i ∩ R2 i).card) ≠ 5 ∧
       (∑ i : Fin 4, (R1 i ∩ R2 i).card) ≠ 6 ∧
       (∑ i : Fin 4, (R1 i ∩ R2 i).card) ≠ 7))) := by
  classical
  refine ⟨MNorm.norm, MSix.six, ?_⟩
  intro F R1 R2 h h1 h2 hne hc
  obtain ⟨hs, s5, s7⟩ := MTwo.twoBase F R1 R2 h h1 h2 hne hc
  exact ⟨hs, s5, MCert.noSix F R1 R2 h h1 h2 hc hs, s7⟩
