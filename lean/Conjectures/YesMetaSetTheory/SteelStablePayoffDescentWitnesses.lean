import Conjectures.YesMetaSetTheory.SteelLrealRootedHistoryPayoff.WeakRootedHistoryLRealPayoff
import Conjectures.YesMetaSetTheory.DistributiveLrAdAbsoluteness.DistributiveRealModel

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.InnerModel.Relative
open YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.Descriptive
open YesMetaZFC.Model.Forcing.Internal

/-- The analytic losing payoff for the common quotient of two stabilized tails
    carries actual descent reals in both fixed-seed real models. -/
theorem Conjectures.YesMetaSetTheory.SteelStablePayoffDescentWitnesses :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {P R z : M.Domain} {G : M.Domain → Prop}
  (O : YesMetaZFC.Model.Forcing.Internal.Cond_order_d M P R z) (Z : M.Models YesMetaZFC.SetTheory.ZF)
  (generic : YesMetaZFC.Model.Forcing.Internal.Generic_d M P R z G) {ω B S p H F n k : M.Domain},
  let E := YesMetaZFC.Model.Forcing.Internal.extension_l M Z P R z G
  let ZE := YesMetaZFC.Model.Forcing.Internal.preserves_zf_l O Z generic
  let L := YesMetaZFC.SetTheory.InnerModel.Relative.lr_model_l Z
  let LE := YesMetaZFC.SetTheory.InnerModel.Relative.lr_model_l ZE
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let IL := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.Relative.lr_model_zf_l Z))
  let IE := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.Relative.lr_model_zf_l ZE))
  let entry := fun (x y A : M.Domain) => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y A
  let row := fun (i c d f : M.Domain) => YesMetaZFC.SetTheory.LargeCardinal.It_weak_round_entry_d H i c d f
  let field := fun (J lo hi r i : M.Domain) => YesMetaZFC.SetTheory.LargeCardinal.Wlp_field_d I ω J lo hi r i
  let edge := fun (J hi r i h : M.Domain) => YesMetaZFC.SetTheory.LargeCardinal.Wlp_edge_d I ω J hi r i h
  YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d Z ω B S →
  YesMetaZFC.Model.Forcing.Internal.Distributive_d (M := M) P R z ω → G p →
  YesMetaZFC.SetTheory.LargeCardinal.It_weak_stable_history_d I ω n H →
  M.mem k ω → (n = k ∨ M.mem n k) → M.IsSetFunction I F →
  (∀ i c d f X Y, M.mem i ω → (n = i ∨ M.mem n i) → row i c d f →
    YesMetaZFC.SetTheory.Internal.Smdl_d I c X Y →
    ∃ b, entry i b F ∧ YesMetaZFC.SetTheory.Descriptive.Rc_read_d I ω b X) →
  ∃ (e : M.Domain → E.Domain) (j : L.Domain → LE.Domain)
    (w b V J lo hi U r Aneg : L.Domain)
    (D Q Tmaps J₀ A p₀ T R₀ q C S₀ D₁ J₁ A₁ p₁ T₁ R₁ q₁ number : M.Domain),
    (∀ x t, YesMetaZFC.Model.Forcing.Internal.Check_d M p x t → YesMetaZFC.Model.Forcing.Internal.Qval_d M P R z G t (e x)) ∧
    YesMetaZFC.SetTheory.InnerModel.Relative.Lr_seed_d ZE (e ω) (e B) (e S) ∧
    (∀ x, (j x).val = e x.val) ∧ w.val = ω ∧ b.val = B ∧
    (j w).val = e ω ∧ (j b).val = e B ∧
    YesMetaZFC.SetTheory.Descriptive.Baire_d IL w b ∧
    YesMetaZFC.SetTheory.Descriptive.Baire_d IE (j w) (j b) ∧
    YesMetaZFC.SetTheory.Fseq_space_d IL w w V ∧
    YesMetaZFC.SetTheory.Fseq_space_d IE (j w) (j w) (j V) ∧
    YesMetaZFC.SetTheory.Descriptive.Npair_d IL w J ∧
    YesMetaZFC.SetTheory.Descriptive.Npair_d IE (j w) (j J) ∧
    YesMetaZFC.SetTheory.Descriptive.Coan_d IL w V b J U ∧
    YesMetaZFC.SetTheory.Descriptive.Coan_d IE (j w) (j V) (j b) (j J) (j U) ∧
    L.mem r b ∧ LE.mem (j r) (j b) ∧
    YesMetaZFC.SetTheory.Descriptive.An_d IL w V b J Aneg ∧
    YesMetaZFC.SetTheory.Descriptive.An_d IE (j w) (j V) (j b) (j J) (j Aneg) ∧
    YesMetaZFC.SetTheory.Descriptive.Cm_d (M := L) b U Aneg ∧ YesMetaZFC.SetTheory.Descriptive.Cm_d (M := LE) (j b) (j U) (j Aneg) ∧
    (∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i)) ∧
    (∀ i c, entry i c Q ↔ M.mem i D ∧ ∃ d f, row i c d f) ∧
    (∀ i h f, YesMetaZFC.SetTheory.LargeCardinal.It_map_d Tmaps i h f ↔
      M.mem i D ∧ M.mem h D ∧ M.SuccessorOf h i ∧ ∃ c d, row i c d f) ∧
    YesMetaZFC.SetTheory.LargeCardinal.It_tag_d D Q A p₀ R₀ ∧
    YesMetaZFC.SetTheory.Internal.Di_system_d D J₀ A p₀ T R₀ ∧ YesMetaZFC.SetTheory.Internal.Di_limit_d A p₀ T R₀ q C S₀ ∧
    (∀ i, M.mem i D₁ ↔ M.mem i ω ∧ (k = i ∨ M.mem k i)) ∧
    YesMetaZFC.SetTheory.Internal.Di_system_d D₁ J₁ A₁ p₁ T₁ R₁ ∧ YesMetaZFC.SetTheory.Internal.Di_limit_d A₁ p₁ T₁ R₁ q₁ C S₀ ∧
    M.IsSetInjectionFromTo I number C ω ∧
    (∀ i, (field J.val lo.val hi.val r.val i ↔ ∃ a c, entry a c q ∧ entry c i number) ∧
      (field J.val lo.val hi.val r.val i ↔ ∃ a c, entry a c q₁ ∧ entry c i number)) ∧
    (∀ a a' c c' i h, entry c i number → entry c' h number →
      (entry a c q → entry a' c' q →
        (edge J.val hi.val r.val i h ↔ YesMetaZFC.SetTheory.Internal.Di_rel_d p₀ T R₀ a a')) ∧
      (entry a c q₁ → entry a' c' q₁ →
        (edge J.val hi.val r.val i h ↔ YesMetaZFC.SetTheory.Internal.Di_rel_d p₁ T₁ R₁ a a'))) ∧
    (∀ y : E.Domain, E.mem y (e B) →
      ∃ x : L.Domain, L.mem x b ∧ (j x).val = y ∧
        (∀ t : L.Domain, (j t).val = y → t = x) ∧ (E.mem y (e U.val) ↔ L.mem x U)) ∧
    (YesMetaZFC.SetTheory.Wf_rel_d C S₀ ↔ LE.mem (j r) (j U)) ∧
    (¬ YesMetaZFC.SetTheory.Wf_rel_d C S₀ ↔ L.mem r Aneg) ∧
    (¬ YesMetaZFC.SetTheory.Wf_rel_d C S₀ ↔ LE.mem (j r) (j Aneg)) ∧
    (¬ YesMetaZFC.SetTheory.Wf_rel_d C S₀ ↔
      ∃ f : L.Domain, L.mem f b ∧ YesMetaZFC.SetTheory.LargeCardinal.Wlp_descent_d IL w J lo hi r f) ∧
    (∀ x : L.Domain, L.mem x Aneg ↔
      L.mem x b ∧ ∃ f : L.Domain, L.mem f b ∧
        YesMetaZFC.SetTheory.LargeCardinal.Wlp_descent_d IL w J lo hi x f) ∧
    (∀ y : LE.Domain, LE.mem y (j Aneg) ↔
      LE.mem y (j b) ∧ ∃ g : LE.Domain, LE.mem g (j b) ∧
        YesMetaZFC.SetTheory.LargeCardinal.Wlp_descent_d IE (j w) (j J) (j lo) (j hi) y g) ∧
    (∀ x f : L.Domain,
      (L.mem f b ∧ YesMetaZFC.SetTheory.LargeCardinal.Wlp_descent_d IL w J lo hi x f) ↔
      LE.mem (j f) (j b) ∧
        YesMetaZFC.SetTheory.LargeCardinal.Wlp_descent_d IE (j w) (j J) (j lo) (j hi) (j x) (j f)) ∧
    ∀ (x : L.Domain) (g : LE.Domain), LE.mem g (j b) →
      YesMetaZFC.SetTheory.LargeCardinal.Wlp_descent_d IE (j w) (j J) (j lo) (j hi) (j x) g →
      ∃ f : L.Domain, L.mem f b ∧ YesMetaZFC.SetTheory.LargeCardinal.Wlp_descent_d IL w J lo hi x f ∧
        j f = g ∧ ∀ t : L.Domain, j t = g → t = f := by
  intro M P R z G O Z generic ω B S p H F n k
  dsimp only
  intro seed dist hp play hk later reals rooted
  let ZE := preserves_zf_l O Z generic
  let L := lr_model_l Z
  let LE := lr_model_l ZE
  let ZL := lr_model_zf_l Z
  let ZLE := lr_model_zf_l ZE
  let K := ZF.modelsKP Z
  let KL := ZF.modelsKP ZL
  let IL := kp_pair_l KL
  let IE := kp_pair_l (ZF.modelsKP ZLE)
  obtain ⟨w, b, V, J, lo, hi, U, ew, eb, space, finite, pairing, coanalytic, pair, hlo, hhi, distinct, payoff⟩ :=
    lr_wlp_native_coanalytic_l Z seed
  obtain ⟨_, D, Q, Tmaps, J₀, A, p₀, T, R₀, q, C, S₀, D₁, J₁, A₁, p₁, T₁, R₁, q₁,
    number, r₀, _, _, tail, stages, maps, tags, system, limit, _, laterTail, laterSystem,
    laterLimit, numbered, real, field, edges, accepts⟩ :=
    it_weak_rooted_history_real_payoff_l Z seed.1 pair hlo hhi distinct play hk later reals rooted payoff
  obtain ⟨r, rb, hr⟩ := (Pmax.lr_inclusion_full_l Z b r₀).mp (eb.symm ▸ real)
  subst r₀
  have wfGround : Wf_rel_d C S₀ ↔ L.mem r U := by
    change Wf_rel_d C S₀ ↔ M.mem r.val U.val
    exact accepts
  let incl : L.Domain → M.Domain := Subtype.val
  have inclInjective : Function.Injective incl := fun _ _ h => Subtype.ext h
  have inclFull : ∀ a y, M.mem y (incl a) ↔ ∃ x, L.mem x a ∧ incl x = y :=
    Pmax.lr_inclusion_full_l Z
  have winsImage (x : L.Domain) : Wlp_wins_d IL w b J lo hi x ↔
      Wlp_wins_d (kp_pair_l K) ω B J.val lo.val hi.val x.val := by
    have image := wlp_wins_image_l KL K incl inclInjective inclFull
      (ω := w) (B := b) (J := J) (z := lo) (o := hi) (p := x)
    change Wlp_wins_d IL w b J lo hi x ↔
      Wlp_wins_d (kp_pair_l K) w.val b.val J.val lo.val hi.val x.val at image
    simpa only [ew, eb] using image
  have payoffRead (x : L.Domain) :
      L.mem x U ↔ L.mem x b ∧ Wlp_wins_d IL w b J lo hi x := by
    have spaceRead : M.mem x.val B ↔ L.mem x b := by
      change M.mem x.val B ↔ M.mem x.val b.val
      rw [eb]
    exact (payoff x.val).trans (and_congr spaceRead (winsImage x).symm)
  have loses (x : L.Domain) (hx : L.mem x b) : (¬ L.mem x U) ↔
      ∃ f : L.Domain, L.mem f b ∧ Wlp_descent_d IL w J lo hi x f := by
    have acceptsByCode : L.mem x U ↔ Wlp_wins_d IL w b J lo hi x :=
      (payoffRead x).trans ⟨And.right, fun wins => ⟨hx, wins⟩⟩
    refine (not_congr acceptsByCode).trans ⟨?_, ?_⟩
    · intro fails
      exact Classical.byContradiction fun absent =>
        fails (fun f hf desc => absent ⟨f, hf, desc⟩)
    · rintro ⟨f, hf, desc⟩ wins
      exact wins f hf desc
  have losingWitness : (¬ Wf_rel_d C S₀) ↔
      ∃ f : L.Domain, L.mem f b ∧ Wlp_descent_d IL w J lo hi r f :=
    (not_congr wfGround).trans (loses r rb)
  obtain ⟨Aneg, analytic, complement⟩ := coanalytic
  have inside : L.MemberSubset Aneg b := by
    obtain ⟨_, _, reads⟩ := analytic
    intro x hx
    exact ((aden_mem_l IL reads x).mp hx).1
  have negative : Cm_d (M := L) b U Aneg := cm_symm_l inside complement
  have negativeRead : (¬ Wf_rel_d C S₀) ↔ L.mem r Aneg :=
    (not_congr wfGround).trans ((negative r).trans ⟨And.right, fun no => ⟨rb, no⟩⟩).symm
  have negativeCode (x : L.Domain) : L.mem x Aneg ↔
      L.mem x b ∧ ∃ f : L.Domain, L.mem f b ∧ Wlp_descent_d IL w J lo hi x f :=
    (negative x).trans (and_congr_right (loses x))
  obtain ⟨e, checks, seedE, _, _, j, values, inj, onto, member, truth⟩ :=
    distributive_lr_model_image_l O Z generic seed dist hp
  have ewE : (j w).val = e ω := (values w).trans (congrArg e ew)
  have ebE : (j b).val = e B := (values b).trans (congrArg e eb)
  let ρ : Env L 5 := ⟨fun i => [w, V, b, J, Aneg].get i, fun _ => w⟩
  let σ := image_env_l j ρ
  have spaceE : Baire_d IE (j w) (j b) :=
    (baire_sat_l IE ZLE.1 σ (.bound 0) (.bound 2)).mp
      ((truth (baire_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 2)) ρ).mp
        ((baire_sat_l IL ZL.1 ρ (.bound 0) (.bound 2)).mpr space))
  have finiteE : Fseq_space_d IE (j w) (j w) (j V) :=
    (fseq_space_sat_l IE ZLE.1 σ (.bound 0) (.bound 0) (.bound 1)).mp
      ((truth (fseq_space_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 0) (.bound 1)) ρ).mp
        ((fseq_space_sat_l IL ZL.1 ρ (.bound 0) (.bound 0) (.bound 1)).mpr finite))
  have pairingE : Npair_d IE (j w) (j J) :=
    (npair_sat_l IE ZLE.1 σ (.bound 0) (.bound 3)).mp
      ((truth (npair_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 3)) ρ).mp
        ((npair_sat_l IL ZL.1 ρ (.bound 0) (.bound 3)).mpr pairing))
  have analyticE : An_d IE (j w) (j V) (j b) (j J) (j Aneg) :=
    (an_sat_l IE ZLE.1 σ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
      ((truth (an_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ρ).mp
        ((an_sat_l IL ZL.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr analytic))
  have negativeE : Cm_d (M := LE) (j b) (j U) (j Aneg) := by
    intro g
    obtain ⟨f, rfl⟩ := onto g
    exact (member f Aneg).symm.trans
      ((negative f).trans (and_congr (member f b) (not_congr (member f U))))
  have coanalyticE : Coan_d IE (j w) (j V) (j b) (j J) (j U) := by
    refine ⟨j Aneg, analyticE, cm_symm_l ?_ negativeE⟩
    intro g hg
    obtain ⟨x, rfl⟩ := onto g
    have hx := (member x U).mpr hg
    exact (member x b).mp ((payoffRead x).mp hx).1
  have pullReal (y : (extension_l M Z P R z G).Domain)
      (hy : (extension_l M Z P R z G).mem y (e B)) :
      ∃ x : L.Domain, L.mem x b ∧ (j x).val = y ∧
        (∀ t : L.Domain, (j t).val = y → t = x) ∧
          ((extension_l M Z P R z G).mem y (e U.val) ↔ L.mem x U) := by
    obtain ⟨v, vb, vy⟩ := (Pmax.lr_inclusion_full_l ZE (j b) y).mp (ebE.symm ▸ hy)
    obtain ⟨x, rfl⟩ := onto v
    refine ⟨x, (member x b).mpr vb, vy, fun t same => inj (Subtype.ext (same.trans vy.symm)), ?_⟩
    rw [← vy, ← values U]
    exact (member x U).symm
  have descent (x f : L.Domain) : Wlp_descent_d IL w J lo hi x f ↔
      Wlp_descent_d IE (j w) (j J) (j lo) (j hi) (j x) (j f) := by
    let ρ : Env L 6 := ⟨fun i => [w, J, lo, hi, x, f].get i, fun _ => w⟩
    let σ := image_env_l j ρ
    have source := wlp_descent_sat_l IL ZL.1 ρ
      (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    have target := wlp_descent_sat_l IE ZLE.1 σ
      (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    have move := truth (wlp_descent_m (.bound 0) (.bound 1)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5)) ρ
    exact source.symm.trans (move.trans target)
  have witnessImage (x f : L.Domain) :
      (L.mem f b ∧ Wlp_descent_d IL w J lo hi x f) ↔
        LE.mem (j f) (j b) ∧ Wlp_descent_d IE (j w) (j J) (j lo) (j hi) (j x) (j f) :=
    and_congr (member f b) (descent x f)
  have negativeCodeE (y : LE.Domain) : LE.mem y (j Aneg) ↔
      LE.mem y (j b) ∧ ∃ g : LE.Domain, LE.mem g (j b) ∧
        Wlp_descent_d IE (j w) (j J) (j lo) (j hi) y g := by
    obtain ⟨x, rfl⟩ := onto y
    refine (member x Aneg).symm.trans ((negativeCode x).trans (and_congr (member x b) ?_))
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨j f, (witnessImage x f).mp hf⟩
    · rintro ⟨g, hg⟩
      obtain ⟨f, rfl⟩ := onto g
      exact ⟨f, (witnessImage x f).mpr hg⟩
  refine ⟨e, j, w, b, V, J, lo, hi, U, r, Aneg, D, Q, Tmaps, J₀, A, p₀, T, R₀,
    q, C, S₀, D₁, J₁, A₁, p₁, T₁, R₁, q₁, number, checks, seedE, values, ew, eb, ewE, ebE,
    space, spaceE, finite, finiteE, pairing, pairingE, ⟨Aneg, analytic, complement⟩, coanalyticE,
    rb, (member r b).mp rb, analytic, analyticE, negative, negativeE, tail, stages, maps, tags,
    system, limit, laterTail, laterSystem, laterLimit, numbered, field, edges, pullReal,
    wfGround.trans (member r U),
    negativeRead, negativeRead.trans (member r Aneg), losingWitness, negativeCode, negativeCodeE,
    witnessImage, ?_⟩
  intro x g hg hdesc
  obtain ⟨f, rfl⟩ := onto g
  obtain ⟨hf, desc⟩ := (witnessImage x f).mpr ⟨hg, hdesc⟩
  exact ⟨f, hf, desc, rfl, fun t ht => inj ht⟩
