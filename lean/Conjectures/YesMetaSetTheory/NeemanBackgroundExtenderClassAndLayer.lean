import YesMetaZFC.SetTheory.InnerModel.Separation.Formula
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix
import Conjectures.YesMetaSetTheory.SharpFiniteSuccessorDiagonalElementarity.ClassExpandedLanguage
import Conjectures.YesMetaSetTheory.NeemanBackgroundExtenderClassAndLayer.BackgroundExtenderClass
import Conjectures.YesMetaSetTheory.NeemanBackgroundExtenderClassAndLayer.BackgroundExtenderLayer

theorem Conjectures.YesMetaSetTheory.NeemanBackgroundExtenderClassAndLayer :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {n : Nat} (F : YesMetaZFC.SetTheory.Definitional.Project.BinarySchema n)
  (ρ : YesMetaZFC.SetTheory.Env M n)
  (cofinal : ∀ a : M.Domain, M.IsOrdinal a →
    ∃ b E, M.IsOrdinal b ∧ M.mem a b ∧ F.denote ρ b E)
  (indexed : ∀ {b E : M.Domain}, M.IsOrdinal b → F.denote ρ b E →
    YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_indexed_d E)
  (restriction : ∀ {a b A B : M.Domain}, M.IsOrdinal a → M.IsOrdinal b →
    F.denote ρ a A → F.denote ρ b B → M.MemberSubset a b →
    YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d B a A),
  let Expanded := YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula
  let Term := YesMetaZFC.SetTheory.Definitional.Term
  let Bounded {m : Nat} (f : Expanded m) : Prop :=
    ∀ (C : (k : Nat) → Expanded k → Prop),
      (∀ {k : Nat}, C k (.falsum : Expanded k)) →
      (∀ {k : Nat}, C k (.truth : Expanded k)) →
      (∀ {k : Nat} (s t : Term k), C k (.mem s t)) →
      (∀ {k : Nat} (r : YesMetaZFC.SetTheory.InnerModel.LpExpandedAtom)
        (h : YesMetaZFC.SetTheory.InnerModel.lp_expanded_signature.stage r < 1)
        (args : YesMetaZFC.SetTheory.Definitional.TermVector
          (YesMetaZFC.SetTheory.InnerModel.lp_expanded_signature.arity r) k),
        C k (.atom r h args)) →
      (∀ {k : Nat} {p : Expanded k}, C k p → C k (.neg p)) →
      (∀ {k : Nat} {p q : Expanded k}, C k p → C k q → C k (.conj p q)) →
      (∀ {k : Nat} {p q : Expanded k}, C k p → C k q → C k (.disj p q)) →
      (∀ {k : Nat} {p q : Expanded k}, C k p → C k q → C k (.imp p q)) →
      (∀ {k : Nat} {p q : Expanded k}, C k p → C k q → C k (.iff p q)) →
      (∀ {k : Nat} (s : Term k) {p : Expanded (k + 1)}, C (k + 1) p →
        C k (.forallE (.imp (.mem .newest s.weaken) p))) →
      (∀ {k : Nat} (s : Term k) {p : Expanded (k + 1)}, C (k + 1) p →
        C k (.existsE (.conj (.mem .newest s.weaken) p))) →
      C m f
  ∃ Q : YesMetaZFC.SetTheory.Definitional.Project.UnarySchema n,
    (∀ p, Q.denote ρ p ↔ ∃ b E, M.IsOrdinal b ∧ F.denote ρ b E ∧ M.mem p E) ∧
    (∀ {a A : M.Domain}, M.IsOrdinal a → F.denote ρ a A → ∀ p,
      M.mem p A ↔ Q.denote ρ p ∧
        YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_index_below_d p a) ∧
    (∀ {η : M.Domain}, M.IsOrdinal η →
      ∃ s b E P, M.SuccessorOf s η ∧ M.IsOrdinal b ∧ M.mem s b ∧ F.denote ρ b E ∧
        YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d E s P ∧
        ∀ i x y p, YesMetaZFC.SetTheory.InnerModel.Rd_triple_d p i x y →
          (M.mem p P ↔ Q.denote ρ p ∧ (M.mem i η ∨ i = η))) ∧
    ∀ {a η b E X : M.Domain} (oa : M.IsOrdinal a) (ob : M.IsOrdinal b),
      F.denote ρ b E → YesMetaZFC.SetTheory.InnerModel.Ja_value_d E a X →
      YesMetaZFC.SetTheory.InnerModel.Ra_height_d η X → M.MemberSubset η b →
      ∃ P T, ∃ classLayer : YesMetaZFC.SetTheory.InnerModel.Jp_value_d Q ρ a X,
        YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d E η P ∧
        YesMetaZFC.SetTheory.InnerModel.Ja_value_d P a X ∧
        YesMetaZFC.SetTheory.InnerModel.Ra_cut_d P X T ∧
        YesMetaZFC.SetTheory.InnerModel.Lp_d Q ρ T ∧
        (∀ p, M.mem p T ↔ M.mem p X ∧ Q.denote ρ p) ∧
        ∀ (nx : Nonempty {x // M.mem x X}) {m : Nat} (f : Expanded m),
          Bounded f → ∀ θ : YesMetaZFC.SetTheory.Env
            (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx) m,
            let L := YesMetaZFC.SetTheory.InnerModel.lp_model_l Z Q ρ
            let e (x : (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).Domain) : L.Domain :=
              ⟨x.val, ⟨a, X, oa, classLayer, x.property⟩⟩
            YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l
              (fun x : (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).Domain => M.mem x.val T) θ f ↔
              YesMetaZFC.SetTheory.InnerModel.lp_expanded_sat_l Z Q ρ
                (YesMetaZFC.SetTheory.image_env_l e θ) f := by
  intro M Z n F ρ cofinal indexed restriction
  dsimp only
  have family : YesMetaZFC.SetTheory.InnerModel.Neeman.Neeman_extender_prefixes_d F ρ :=
    ⟨cofinal, indexed, restriction⟩
  refine ⟨YesMetaZFC.SetTheory.InnerModel.Neeman.neeman_extender_class_s F,
    YesMetaZFC.SetTheory.InnerModel.Neeman.neeman_extender_class_sat_l
      (YesMetaZFC.SetTheory.ZF.modelsKP Z) F ρ,
    ?_, ?_, ?_⟩
  · intro a A oa hA p
    exact family.read_prefix_l (YesMetaZFC.SetTheory.ZF.modelsKP Z) oa hA p
  · intro η oη
    exact family.successor_cut_l Z oη
  · intro a η b E X oa ob hE level height ηb
    obtain ⟨P, T, classLayer, cut, rebuilt, slice, traceInClass, read, truth⟩ :=
      family.jensen_layer_l Z oa ob hE level height ηb
    refine ⟨P, T, classLayer, cut, rebuilt, slice, traceInClass, read, ?_⟩
    intro nx m f bounded θ
    have syntactic : YesMetaZFC.SetTheory.InnerModel.LpExpandedDelta0 f :=
      bounded (fun k p => YesMetaZFC.SetTheory.InnerModel.LpExpandedDelta0 p)
        (@YesMetaZFC.SetTheory.InnerModel.LpExpandedDelta0.falsum)
        (@YesMetaZFC.SetTheory.InnerModel.LpExpandedDelta0.truth)
        (@YesMetaZFC.SetTheory.InnerModel.LpExpandedDelta0.mem)
        (@YesMetaZFC.SetTheory.InnerModel.LpExpandedDelta0.atom)
        (@YesMetaZFC.SetTheory.InnerModel.LpExpandedDelta0.neg)
        (@YesMetaZFC.SetTheory.InnerModel.LpExpandedDelta0.conj)
        (@YesMetaZFC.SetTheory.InnerModel.LpExpandedDelta0.disj)
        (@YesMetaZFC.SetTheory.InnerModel.LpExpandedDelta0.imp)
        (@YesMetaZFC.SetTheory.InnerModel.LpExpandedDelta0.iff)
        (@YesMetaZFC.SetTheory.InnerModel.LpExpandedDelta0.forallMem)
        (@YesMetaZFC.SetTheory.InnerModel.LpExpandedDelta0.existsMem)
    exact truth nx f syntactic θ
