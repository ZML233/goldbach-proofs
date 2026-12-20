import YesMetaZFC.SetTheory.Ideal.ClubLimits
import YesMetaZFC.Model.SetTheory.DirectedSystem.Predicate
import Conjectures.YesMetaSetTheory.StackingThreadOrdinalHeightAndGroundSegment.ThreadOrdinalReadback
import Conjectures.YesMetaSetTheory.StackingThreadOrdinalHeightAndGroundSegment.ThreadOrdinalHeight
import Conjectures.YesMetaSetTheory.StackingThreadOrdinalHeightAndGroundSegment.ThreadGroundSegment

theorem Conjectures.YesMetaSetTheory.StackingThreadOrdinalHeightAndGroundSegment :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ν B L A p T R Y H P : M.Domain}
    (height : M.IsOrdinal ν) (club : YesMetaZFC.SetTheory.Ideal.Oc_club_d ν B)
    (index : ∀ i j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j))
    (system : YesMetaZFC.SetTheory.Internal.Di_system_d B L A p T R) (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A p T R H Y P)
    (transitive : M.TransitiveSet Y)
    (stages : ∀ i, M.mem i B → ∃ X E Q F, ((∀ s, M.mem s X ↔ M.mem s A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s i p) ∧
      YesMetaZFC.SetTheory.Wc_iso_d X E Q F ∧
      (∀ s t, M.mem s X → M.mem t X → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t E ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t R ∧ s ≠ t)) ∧
      M.MemberSubset i Q)),
    (∀ (read : ∀ i x y u v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x i p → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y i p →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x u H → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y v H →
        (M.mem u v ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y R ∧ x ≠ y))
      (moves : ∀ (i j X E Q F X' E' Q' F' x y a : M.Domain), M.mem i j →
        ((∀ s, M.mem s X ↔ M.mem s A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s i p) ∧
          YesMetaZFC.SetTheory.Wc_iso_d X E Q F ∧
          (∀ s t, M.mem s X → M.mem t X → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t E ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t R ∧ s ≠ t)) ∧
          M.MemberSubset i Q) →
        ((∀ s, M.mem s X' ↔ M.mem s A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s j p) ∧
          YesMetaZFC.SetTheory.Wc_iso_d X' E' Q' F' ∧
          (∀ s t, M.mem s X' → M.mem t X' → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t E' ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t R ∧ s ≠ t)) ∧
          M.MemberSubset j Q') →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y T → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y j p → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x a F →
        (M.mem a i → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y a F') ∧ (a = i → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y j F')),
      (∀ i X E Q F a x u, M.mem i B → ((∀ s, M.mem s X ↔ M.mem s A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s i p) ∧
          YesMetaZFC.SetTheory.Wc_iso_d X E Q F ∧
          (∀ s t, M.mem s X → M.mem t X → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t E ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t R ∧ s ≠ t)) ∧
          M.MemberSubset i Q) →
        M.mem a i → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x a F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x u H → u = a) ∧
      M.MemberSubset ν Y ∧
      (∀ i X E Q F x u, ((∀ s, M.mem s X ↔ M.mem s A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s i p) ∧
          YesMetaZFC.SetTheory.Wc_iso_d X E Q F ∧
          (∀ s t, M.mem s X → M.mem t X → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t E ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t R ∧ s ≠ t)) ∧
          M.MemberSubset i Q) →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x i F → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x u H → u = ν) ∧
      ((∃ i X E Q F, ((∀ s, M.mem s X ↔ M.mem s A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s i p) ∧
          YesMetaZFC.SetTheory.Wc_iso_d X E Q F ∧
          (∀ s t, M.mem s X → M.mem t X → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t E ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t R ∧ s ≠ t)) ∧
          M.MemberSubset i Q) ∧ M.mem i Q) → M.mem ν Y)) ∧
    (∀ {U G V : M.Domain}
      (read : ∀ i x y u v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x i p → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y i p →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x u H → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y v H →
        (M.mem u v ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y R ∧ x ≠ y) ∧ (M.mem u U ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x R))
      (groundPredicate : M.MemberSubset V G)
      (pieces : ∀ a, M.mem a G → ∃ i X E Q F C,
        ((∀ s, M.mem s X ↔ M.mem s A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s i p) ∧
          YesMetaZFC.SetTheory.Wc_iso_d X E Q F ∧
          (∀ s t, M.mem s X → M.mem t X → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t E ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t R ∧ s ≠ t)) ∧
          M.MemberSubset i Q) ∧
        M.mem a C ∧ M.TransitiveSet C ∧ M.MemberSubset C G ∧ M.MemberSubset C Q ∧
        (∀ j X' E' Q' F' x y b, M.mem i j →
          ((∀ s, M.mem s X' ↔ M.mem s A ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s j p) ∧
            YesMetaZFC.SetTheory.Wc_iso_d X' E' Q' F' ∧
            (∀ s t, M.mem s X' → M.mem t X' → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t E' ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t R ∧ s ≠ t)) ∧
            M.MemberSubset j Q') →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y T → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y j p → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x b F → M.mem b C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y b F') ∧
        (∀ x b, M.mem b C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x b F → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x R ↔ M.mem b V))),
      M.TransitiveSet G ∧ M.MemberSubset G Y ∧ ∀ a, M.mem a V ↔ M.mem a G ∧ M.mem a U) := by
  intro M Z ν B L A p T R Y H P height club index system limit transitive stages
  have stages' : ∀ i, M.mem i B → ∃ X E Q F, YesMetaZFC.SetTheory.Ideal.Thread_stage_d A p R i X E Q F := by
    intro i hi
    obtain ⟨X, E, Q, F, row⟩ := stages i hi
    exact ⟨X, E, Q, F, ⟨row.1, row.2.1, row.2.2.1, row.2.2.2⟩⟩
  constructor
  · intro read moves
    have moves' : YesMetaZFC.SetTheory.Ideal.Thread_ordinal_moves_d A p R T := by
      intro i j X E Q F X' E' Q' F' x y a ij row row' xy yj xa
      exact moves i j X E Q F X' E' Q' F' x y a ij
        ⟨row.carrier, row.collapse, row.membership, row.below⟩
        ⟨row'.carrier, row'.collapse, row'.membership, row'.below⟩ xy yj xa
    obtain ⟨included, topImage, topIn⟩ :=
      YesMetaZFC.SetTheory.Ideal.stacking_thread_ordinal_height_l Z height club index system limit
        transitive read stages' moves'
    refine ⟨?_, included, ?_, ?_⟩
    · intro i X E Q F a x u hi row ai xa xu
      exact YesMetaZFC.SetTheory.Ideal.stacking_thread_fix_below_l Z height club index system limit
        transitive read stages' moves' hi ⟨row.1, row.2.1, row.2.2.1, row.2.2.2⟩ a x u ai xa xu
    · intro i X E Q F x u row xi xu
      exact topImage i X E Q F x u ⟨row.1, row.2.1, row.2.2.1, row.2.2.2⟩ xi xu
    · rintro ⟨i, X, E, Q, F, row, iQ⟩
      exact topIn ⟨i, X, E, Q, F, ⟨row.1, row.2.1, row.2.2.1, row.2.2.2⟩, iQ⟩
  · intro U G V read groundPredicate pieces
    refine YesMetaZFC.SetTheory.Ideal.stacking_thread_ground_segment_l Z height club index system limit
      transitive read stages' groundPredicate ?_
    intro a aG
    obtain ⟨i, X, E, Q, F, C, row, aC, transC, subG, subQ, moves, marked⟩ := pieces a aG
    refine ⟨i, X, E, Q, F, C, ⟨row.1, row.2.1, row.2.2.1, row.2.2.2⟩, aC, transC, subG, subQ, ?_, marked⟩
    intro j X' E' Q' F' x y b ij row' xy yj xb bC
    exact moves j X' E' Q' F' x y b ij ⟨row'.carrier, row'.collapse, row'.membership, row'.below⟩ xy yj xb bC
