import Conjectures.YesMetaSetTheory.SteelTaggedStablePayoff.WeakRawFirstStop
import Conjectures.YesMetaSetTheory.SteelRawLengthReadback.WeakRawLengthFailure
import Conjectures.YesMetaSetTheory.SteelFirstLengthStopCertificate.WeakRawLengthTagged
import Conjectures.YesMetaSetTheory.SteelFirstLengthStopCertificate.WeakRawCheckedStop
import Conjectures.YesMetaSetTheory.SteelFirstLengthStopCertificate.WeakRawCheckedStopCode
import Conjectures.YesMetaSetTheory.SteelFirstLengthStopCertificate.WeakRawCheckedStopCut

theorem Conjectures.YesMetaSetTheory.SteelFirstLengthStopCertificate :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω J z o κ η A W U : M.Domain},
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := @YesMetaZFC.SetTheory.InnerModel.Rd_entry_d M
  let tagged := YesMetaZFC.SetTheory.LargeCardinal.It_weak_tagged_answer_d I ω J
  let lengthShape := YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_length_syntax_d I ω J z
  let challenge := YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_length_challenge_d I ω J
  let readable := fun (v : M.Domain) =>
    ∃ c l α, YesMetaZFC.SetTheory.Internal.Num_d 1 c ∧ YesMetaZFC.SetTheory.Descriptive.Row_d I J c v l ∧
      YesMetaZFC.SetTheory.Descriptive.Rc_read_d I ω l α ∧ M.IsOrdinal α
  let lengthAnswer := fun (v a : M.Domain) =>
    ∃ c f, YesMetaZFC.SetTheory.Internal.Num_d 1 c ∧ tagged a η c f ∧ challenge v f
  let canonical := fun (v a : M.Domain) =>
    ∃ c f D R, YesMetaZFC.SetTheory.Internal.Num_d 1 c ∧ tagged a η c f ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_relation_d I ω J v c D R ∧
      YesMetaZFC.SetTheory.Wf_least_numeric_descent_d ω z D R f
  let continues := fun (A U i : M.Domain) =>
    YesMetaZFC.SetTheory.LargeCardinal.It_weak_continue_at_d K ω J z o A U i ∧
    ∃ v, entry i v A ∧ readable v
  let first := fun (A U i : M.Domain) =>
    M.mem i ω ∧ ¬ continues A U i ∧ ∀ j, M.mem j i → continues A U j
  let evidence := fun (A W U i e c f : M.Domain) =>
    ∃ v, entry i v A ∧
      ((M.SameMembers e z ∧ YesMetaZFC.SetTheory.Internal.Num_d 1 c ∧ M.SameMembers f v ∧ ¬ lengthShape v) ∨
       (∃ a, entry i a U ∧
         ((M.SameMembers e η ∧ lengthShape v ∧ YesMetaZFC.SetTheory.Internal.Num_d 1 c ∧
           tagged a η c f ∧ challenge v f) ∨
          (M.SameMembers e κ ∧ readable v ∧ ∃ w, entry i w W ∧
            tagged a κ c f ∧ YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_challenge_d I ω J z w c f))))
  let code := fun (A W U b : M.Domain) =>
    ∃ i e c f p, first A U i ∧ evidence A W U i e c f ∧
      YesMetaZFC.SetTheory.Descriptive.Np_d I J i c p ∧ tagged b e p f
  let wins := fun (infinite : Prop) =>
    (∃ i e c f, first A U i ∧ evidence A W U i e c f) ∨
    ((∀ i, M.mem i ω → continues A U i) ∧ infinite)
  (∀ {B i v : M.Domain} {infinite : Prop},
    YesMetaZFC.SetTheory.Descriptive.Baire_d I ω B → (∀ x, ¬ M.mem x z) →
    YesMetaZFC.SetTheory.Descriptive.Npair_d I ω J → M.mem η ω → YesMetaZFC.SetTheory.InnerModel.Fn0_d ω B A →
    M.IsSetFunction I U → M.mem i ω → entry i v A → ¬ readable v →
    (∀ j, M.mem j i → continues A U j) →
    first A U i ∧
      ((¬ lengthShape v ∧ ∃ b, M.mem b B ∧ code A W U b) ∨
       (lengthShape v ∧ ∃ a, canonical v a ∧ (∀ b, canonical v b → b = a) ∧
         ∀ b, entry i b U → (wins infinite ↔ lengthAnswer v b)))) ∧
  (∀ {k : M.Domain}, YesMetaZFC.SetTheory.Descriptive.Npair_d I ω J → M.IsOrdinal k →
    ∃ A₀ W₀ U₀, M.IsRestrictionOf I A₀ A k ∧ M.IsRestrictionOf I W₀ W k ∧
      M.IsRestrictionOf I U₀ U k ∧
      ∀ b i e c f p, YesMetaZFC.SetTheory.Descriptive.Np_d I J i c p → tagged b e p f →
        (code A₀ W₀ U₀ b ↔ M.mem i k ∧ first A U i ∧ evidence A W U i e c f)) := by
  intro M Z ω J z o κ η A W U K I entry tagged lengthShape challenge readable lengthAnswer canonical continues first evidence code wins
  constructor
  · intro B i v infinite space empty pair hη requests answers hi iv unreadable prior
    exact YesMetaZFC.SetTheory.LargeCardinal.it_weak_first_length_failure_l Z space empty pair hη requests answers hi iv unreadable prior
  · intro k pair ordinal
    exact YesMetaZFC.SetTheory.LargeCardinal.it_weak_checked_stop_code_cut_l Z pair ordinal
