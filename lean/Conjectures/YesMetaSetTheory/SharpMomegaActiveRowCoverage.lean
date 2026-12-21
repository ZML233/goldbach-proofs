import Conjectures.YesMetaSetTheory.SharpMomegaBoundedSequenceGraph
import Conjectures.YesMetaSetTheory.SharpMomegaActiveRowCoverage.ActiveSequence

theorem Conjectures.YesMetaSetTheory.SharpMomegaActiveRowCoverage :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω E α X κ₀ κ L F zero one A B D j C₀ C V R₀ R θ₀ θ i S : M.Domain},
  let pairing := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let eligible (r ξ : M.Domain) : Prop :=
    M.mem r R ∧ M.mem r E ∧ M.mem ξ θ ∧
      ∃ l H K, YesMetaZFC.SetTheory.InnerModel.Rd_triple_d r l κ H ∧
        M.IsOrdinal l ∧ M.mem ξ l ∧
        YesMetaZFC.SetTheory.InnerModel.Momega_support_cut_d ω ξ H K ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_local_d pairing ω C V κ ξ K
  let seed (ξ H : M.Domain) : Prop :=
    ∃ μ P f g, YesMetaZFC.SetTheory.Fseq_space_d pairing ω μ P ∧
      YesMetaZFC.SetTheory.LargeCardinal.Es_family_d pairing f κ μ P H ∧
      M.IsSetFunction pairing f ∧ M.MemberSubset ξ μ ∧
      (∀ x x' y y', M.PairMember pairing x x' g → M.PairMember pairing y y' g →
        (M.mem x y ↔ M.mem x' y')) ∧
      (∀ x y z, M.PairMember pairing x y f → M.PairMember pairing y z g →
        M.PairMember pairing x z i) ∧
      ∀ n a T, M.mem n ω → YesMetaZFC.SetTheory.InnerModel.Fn0_d n ξ a → M.mem T C →
        (∀ s, M.mem s T → YesMetaZFC.SetTheory.InnerModel.Fn0_d n κ s) →
        ∃ Y Y', M.PairMember pairing T Y f ∧ M.PairMember pairing Y Y' g ∧ M.PairMember pairing a a g
  M.IsOmega ω → M.IsOrdinal α → YesMetaZFC.SetTheory.InnerModel.Ja_value_d E α X →
  M.TransitiveSet B → YesMetaZFC.SetTheory.InnerModel.Momega_active_predicate_d X E F zero one A →
  zero ≠ one → YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F →
  YesMetaZFC.SetTheory.InnerModel.Spred_s1_emb_d pairing B D X A j →
  (∀ n, M.mem n ω → M.PairMember pairing n n j) → M.mem zero ω → M.mem one ω →
  M.PairMember pairing ω ω j → M.PairMember pairing κ₀ κ j → M.PairMember pairing C₀ C j →
  M.PairMember pairing R₀ R j → M.PairMember pairing θ₀ θ j →
  M.TransitiveSet C → M.mem ω C → (∃ b, YesMetaZFC.SetTheory.Internal.Smem_d pairing b C V) →
  M.IsOrdinal θ → M.MemberSubset θ L → M.IsSetFunction pairing i →
  YesMetaZFC.SetTheory.LargeCardinal.Es_family_d pairing i κ L S F →
  (∀ r ξ l H K, M.mem r R → M.mem r E → M.mem ξ θ →
    YesMetaZFC.SetTheory.InnerModel.Rd_triple_d r l κ H → M.IsOrdinal l → M.mem ξ l →
    YesMetaZFC.SetTheory.InnerModel.Momega_support_cut_d ω ξ H K →
    YesMetaZFC.SetTheory.LargeCardinal.It_local_d pairing ω C V κ ξ K → seed ξ H) →
  ∃ J J' V₀ G, M.mem J B ∧ M.PairMember pairing J J' j ∧
    (∀ q, M.mem q J' ↔ ∃ r ξ, YesMetaZFC.SetTheory.KPair_d M q r ξ ∧ eligible r ξ) ∧
    (∀ p, M.mem p J ↔ ∃ s ξ₀ r ξ, YesMetaZFC.SetTheory.KPair_d M p s ξ₀ ∧
      M.PairMember pairing s r j ∧ M.PairMember pairing ξ₀ ξ j ∧ eligible r ξ) ∧
    (∀ p, M.mem p J → ∃ s ξ₀, YesMetaZFC.SetTheory.KPair_d M p s ξ₀ ∧
      YesMetaZFC.SetTheory.InnerModel.Momega_source_short_row_d pairing ω E κ L F C V j s ξ₀) ∧
    M.mem G B ∧ M.IsSetFunctionFromTo pairing G J C₀ ∧ M.TransitiveSet C₀ ∧
    (∃ b, YesMetaZFC.SetTheory.Internal.Smem_d pairing b C₀ V₀) ∧
    (∀ p K, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p K G ↔ M.mem p J ∧
      ∃ s ξ₀, YesMetaZFC.SetTheory.KPair_d M p s ξ₀ ∧
        YesMetaZFC.SetTheory.InnerModel.Momega_short_row_d pairing ω C₀ V₀ s ξ₀ K) ∧
    (∀ p K, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p K G → ∃ s ξ₀ l k H v t,
      YesMetaZFC.SetTheory.KPair_d M p s ξ₀ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_triple_d s l k H ∧
      M.PairMember pairing k κ j ∧ YesMetaZFC.SetTheory.InnerModel.Momega_short_row_d pairing ω C₀ V₀ s ξ₀ K ∧
      M.mem v B ∧ YesMetaZFC.SetTheory.LargeCardinal.It_payload_d v k ξ₀ K ∧
      YesMetaZFC.SetTheory.KPair_d M t zero s ∧ M.mem t D ∧
      YesMetaZFC.SetTheory.InnerModel.Momega_active_measure_d ω C₀ D one ξ₀ K) ∧
    (∀ p s ξ₀ r ξ l H μ δ, YesMetaZFC.SetTheory.KPair_d M p s ξ₀ →
      M.PairMember pairing s r j → M.PairMember pairing ξ₀ ξ j →
      M.mem r R → M.mem r E → M.mem ξ θ →
      YesMetaZFC.SetTheory.InnerModel.Rd_triple_d r l κ H → M.IsOrdinal l → M.mem ξ l →
      YesMetaZFC.SetTheory.LargeCardinal.Ex_short_d pairing ω κ μ H → M.mem κ ξ →
      M.MemberSubset ξ μ → YesMetaZFC.SetTheory.V_d pairing δ C → M.IsLimitOrdinal δ →
      M.mem ξ C → M.mem p J) ∧
    ∀ r ξ l H K n a T U, M.mem r R → M.mem r E → M.mem ξ θ →
      YesMetaZFC.SetTheory.InnerModel.Rd_triple_d r l κ H → M.IsOrdinal l → M.mem ξ l →
      YesMetaZFC.SetTheory.InnerModel.Momega_support_cut_d ω ξ H K →
      YesMetaZFC.SetTheory.LargeCardinal.It_local_d pairing ω C V κ ξ K →
      M.mem n ω → YesMetaZFC.SetTheory.InnerModel.Fn0_d n ξ a → M.mem T C →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F →
      (M.mem T U ↔ ∃ Q, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a Q H ∧ M.mem T Q) := by
  intro M Z ω E α X κ₀ κ L F zero one A B D j C₀ C V R₀ R θ₀ θ i S
  dsimp only
  intro hw oa lev tb active ne family emb fixed hz ho ww kk cc rr ss tc wC code oθ θL topFn top seeds
  obtain ⟨J, J', V₀, G, jB, jj, target, source, requests, gB, fn, tc₀, code₀, read, certificates⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_active_sequence_window_l Z
      hw oa lev tb active ne family emb fixed hz ho ww kk cc rr ss tc wC code oθ θL topFn top seeds
  refine ⟨J, J', V₀, G, jB, jj, target, source, requests, gB, fn, tc₀, code₀, read, certificates, ?_, ?_⟩
  · intro p s ξ₀ r ξ l H μ δ pair sr ξξ rR rE ξθ row ol lt full kξ ξμ rank limit ξC
    exact YesMetaZFC.SetTheory.InnerModel.momega_active_request_rank_key_l Z
      source pair sr ξξ rR rE ξθ row ol lt full kξ ξμ rank limit ξC code
  · intro r ξ l H K n a T U rR rE ξθ row ol lt cut localShort hn ha tC aU
    have bound : M.MemberSubset ξ L := fun x hx => θL x (oθ.transitive ξ ξθ x hx)
    exact YesMetaZFC.SetTheory.InnerModel.Momega_window_seed_d.agreement_l Z
      (ω := ω) (κ := κ) (C := C) (H := H)
      (seeds r ξ l H K rR rE ξθ row ol lt cut localShort) topFn top bound n a T U hn ha tC aU
