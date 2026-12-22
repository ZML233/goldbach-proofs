import Conjectures.YesMetaSetTheory.SharpMomegaIscActiveAtoms
import Conjectures.YesMetaSetTheory.SharpMomegaIscBoundedFormulas.ActiveIscBoundedAtom
import Conjectures.YesMetaSetTheory.SharpMomegaIscBoundedFormulas.ActiveIscBoundedFormula
import Conjectures.YesMetaSetTheory.SharpMomegaIscBoundedFormulas.ActiveIscBoundedTransfer

theorem Conjectures.YesMetaSetTheory.SharpMomegaIscBoundedFormulas :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let edge := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let atom := YesMetaZFC.SetTheory.InnerModel.Momega_extender_atom_d Kp
  let jensenLevel := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let sourceCode := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let familyCode := YesMetaZFC.SetTheory.LargeCardinal.Em_source_d (M := M)
  let rankWindow := YesMetaZFC.SetTheory.InnerModel.Momega_isc_rank_window_d Z
  let iscFactor := YesMetaZFC.SetTheory.InnerModel.Momega_top_isc_factor_d Z
  let supportCut := YesMetaZFC.SetTheory.InnerModel.Momega_support_cut_d (M := M)
  let system := YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I
  let shortLimit := YesMetaZFC.SetTheory.Internal.Di_limit_d (M := M)
  let wellFounded := YesMetaZFC.SetTheory.Wf_rel_d (M := M)
  let realize := YesMetaZFC.SetTheory.LargeCardinal.Ep_realizer_d Z
  let critical := YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I
  let evaluate := YesMetaZFC.SetTheory.LargeCardinal.Ee_node_d (M := M)
  let query (n : Nat) := (M.Domain → M.Domain → M.Domain → Prop) → YesMetaZFC.SetTheory.Env M n → Prop
  let generated (n : Nat) (p : query n) : Prop :=
    ∀ J : (m : Nat) → query m → Prop,
      (∀ m (φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 m),
        YesMetaZFC.SetTheory.Definitional.Project.Formula.IsDelta0 φ →
        YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed φ →
        J m (fun _ ρ => YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies ρ φ)) →
      (∀ m (D g ζ : Fin m), J m (fun A ρ => A (ρ.bound D) (ρ.bound g) (ρ.bound ζ))) →
      (∀ m (f : query m), J m f → J m (fun A ρ => ¬ f A ρ)) →
      (∀ m (f g : query m), J m f → J m g → J m (fun A ρ => f A ρ ∧ g A ρ)) →
      (∀ m (f g : query m), J m f → J m g → J m (fun A ρ => f A ρ ∨ g A ρ)) →
      (∀ m (s : Fin m) (f : query (m + 1)), J (m + 1) f →
        J m (fun A ρ => ∀ x, M.mem x (ρ.bound s) → f A (ρ.push x))) →
      (∀ m (s : Fin m) (f : query (m + 1)), J (m + 1) f →
        J m (fun A ρ => ∃ x, M.mem x (ρ.bound s) ∧ f A (ρ.push x))) →
      J n p
  ∀ {E α X Y ω κ K R j k ξ η F G H q c C W r δ₀ δ₁ v₀ v₁ U₀ U₁ T₀ T₁ : M.Domain}
    (oa : M.IsOrdinal α) (level : jensenLevel E α X) (src : sourceCode ω κ K X R)
    (ξη : M.mem ξ η) (ηα : M.mem η α) (family : familyCode ω κ α X F)
    (window₀ : rankWindow E α X δ₀ ω κ ξ r G v₀ U₀ T₀)
    (window₁ : rankWindow E α X δ₁ ω κ η r H v₁ U₁ T₁)
    (cut₀ : supportCut ω ξ F G) (cut₁ : supportCut ω η F H)
    (left : iscFactor ω X Y R j κ k ξ G q c C W)
    (right : iscFactor ω X Y R j κ k η H q c C W),
    ∃ q₀ c₀ C₀ W₀ q₁ c₁ C₁ W₁ b₀ d₀ N₀ i₀ b₁ d₁ N₁ i₁ p₀ p₁ e κ₀ κ₁ B₀ B₁ G₀ G₁,
      (∃ J O P D v T V, system ω κ ξ X R G J O P D v T V ∧
        shortLimit D v T V q₀ C₀ W₀ ∧ wellFounded C₀ W₀) ∧
      (∃ J O P D v T V, system ω κ η X R H J O P D v T V ∧
        shortLimit D v T V q₁ C₁ W₁ ∧ wellFounded C₁ W₁) ∧
      realize ω X q₀ b₀ c₀ C₀ W₀ d₀ N₀ i₀ ∧
      realize ω X q₁ b₁ c₁ C₁ W₁ d₁ N₁ i₁ ∧
      critical X i₀ κ κ₀ ∧ critical X i₁ κ κ₁ ∧
      M.IsSetInjectionFromTo I p₀ N₀ Y ∧ M.IsSetInjectionFromTo I p₁ N₁ Y ∧
      (∀ z, (∃ x, edge x z p₀) ↔ ∃ A u, M.mem A C₀ ∧ edge u A q₀ ∧ evaluate j u z) ∧
      (∀ z, (∃ x, edge x z p₁) ↔ ∃ A u, M.mem A C₁ ∧ edge u A q₁ ∧ evaluate j u z) ∧
      M.IsSetInjectionFromTo I e N₀ N₁ ∧
      (∀ x y, edge x y e ↔ ∃ z, edge x z p₀ ∧ edge y z p₁) ∧
      (∀ x x' y y', edge x y e → edge x' y' e → (M.mem x x' ↔ M.mem y y')) ∧
      (∀ x y z, edge x y i₀ → (edge y z e ↔ edge x z i₁)) ∧
      edge ξ B₀ i₀ ∧ edge ξ B₁ i₁ ∧ edge B₀ B₁ e ∧ edge G G₀ i₀ ∧ edge H G₁ i₁ ∧
      ∀ n (p : query n), generated n p → ∀ (ρ η₀ η₁ : YesMetaZFC.SetTheory.Env M n),
        (∀ a, edge (ρ.bound a) (η₀.bound a) i₀) →
        (∀ a, edge (η₀.bound a) (η₁.bound a) e) →
        (p (fun D g ζ => atom ω κ₀ B₀ N₀ G₀ D g ζ) η₀ ↔
          p (fun D g ζ => atom ω κ₁ B₁ N₁ G₁ D g ζ) η₁) := by
  intro M Z
  dsimp only
  intro E α X Y ω κ K R j k ξ η F G H q c C W r δ₀ δ₁ v₀ v₁ U₀ U₁ T₀ T₁
    oa level src ξη ηα family window₀ window₁ cut₀ cut₁ left right
  obtain ⟨q₀, c₀, C₀, W₀, q₁, c₁, C₁, W₁, b₀, d₀, N₀, i₀, b₁, d₁, N₁, i₁,
    p₀, p₁, e, κ₀, κ₁, B₀, B₁, G₀, G₁, short₀, short₁, realize₀, realize₁,
    crit₀, crit₁, inj₀, inj₁, range₀, range₁, inj, edges, mem, commute, bound₀, bound₁,
    boundEdge, graph₀, graph₁, transport⟩ :=
    @YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_isc_bounded_formulas_l M Z
      E α X Y ω κ K R j k ξ η F G H q c C W r δ₀ δ₁ v₀ v₁ U₀ U₁ T₀ T₁
      oa level src ξη ηα family window₀ window₁ cut₀ cut₁ left right
  refine ⟨q₀, c₀, C₀, W₀, q₁, c₁, C₁, W₁, b₀, d₀, N₀, i₀, b₁, d₁, N₁, i₁,
    p₀, p₁, e, κ₀, κ₁, B₀, B₁, G₀, G₁, short₀, short₁, realize₀, realize₁,
    crit₀, crit₁, inj₀, inj₁, range₀, range₁, inj, edges, mem, commute, bound₀, bound₁,
    boundEdge, graph₀, graph₁, ?_⟩
  intro n p generated ρ η₀ η₁ images linked
  obtain ⟨formula, rfl⟩ := generated
    (fun m f => ∃ g : YesMetaZFC.SetTheory.InnerModel.MomegaIscBounded m,
      f = fun A σ => YesMetaZFC.SetTheory.InnerModel.MomegaIscBounded.sat A g σ)
    (fun _ ψ bounded closed => ⟨.pure ψ bounded closed, rfl⟩)
    (fun _ D g ζ => ⟨.active D g ζ, rfl⟩)
    (by
      rintro _ _ ⟨f, rfl⟩
      exact ⟨.neg f, rfl⟩)
    (by
      rintro _ _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
      exact ⟨.conj f g, rfl⟩)
    (by
      rintro _ _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
      exact ⟨.disj f g, rfl⟩)
    (by
      rintro _ s _ ⟨f, rfl⟩
      exact ⟨.all s f, rfl⟩)
    (by
      rintro _ s _ ⟨f, rfl⟩
      exact ⟨.some s f, rfl⟩)
  exact transport n formula ρ η₀ η₁ images linked
