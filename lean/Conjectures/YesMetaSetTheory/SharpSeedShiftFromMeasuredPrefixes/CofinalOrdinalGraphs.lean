import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.InitialComparison
import Conjectures.YesMetaSetTheory.SharpLrealCofinalTargetSelfEmbedding.CofinalTarget
import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.RealClassShift

/-! # 固定传递种子的序数图与层图相容性 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u v w
variable {M : Structure.{u}} (Z : M.Models ZF)

private theorem sharp_seed_rud_image_l {S C X β k : M.Domain}
    (d : SharpSeedLayerMap_d Z S C X β k)
    {f : Rd_sym} {a b c x y z v₀ : M.Domain}
    (ax : Rd_entry_d a x k) (by₀ : Rd_entry_d b y k) (cz : Rd_entry_d c z k)
    (val : Rd_fun_d f a b c v₀) :
    ∃ v₁, Rd_entry_d v₀ v₁ k ∧ Rd_fun_d f x y z v₁ := by
  let A := rt_model_l C d.source_nonempty
  let B := rt_model_l X d.target_nonempty
  let a₀ : A.Domain := ⟨a, d.graph.input_mem_of_pairMember ax⟩
  let b₀ : A.Domain := ⟨b, d.graph.input_mem_of_pairMember by₀⟩
  let c₀ : A.Domain := ⟨c, d.graph.input_mem_of_pairMember cz⟩
  let a₁ : B.Domain := ⟨x, d.graph.output_mem_of_pairMember ax⟩
  let b₁ : B.Domain := ⟨y, d.graph.output_mem_of_pairMember by₀⟩
  let c₁ : B.Domain := ⟨z, d.graph.output_mem_of_pairMember cz⟩
  have closed := rt_rd_closed_l d.source_transitive d.source_nonempty (ZF.modelsKP d.source_zf) (ZF.modelsKP Z)
  have vC := closed f a b c a₀.property b₀.property c₀.property v₀ val
  obtain ⟨v₁, vX, vv⟩ := d.graph.2.2 v₀ vC
  let ρ : Env A 4 :=
    ⟨Fin.cases ⟨v₀, vC⟩ (Fin.cases a₀ (Fin.cases b₀ (fun _ => c₀))), fun _ => a₀⟩
  let τ : Env B 4 :=
    ⟨Fin.cases ⟨v₁, vX⟩ (Fin.cases a₁ (Fin.cases b₁ (fun _ => c₁))), fun _ => a₁⟩
  let φ := (jc_rud_s f).code.erase
  have source : Formula.satisfies ρ φ ↔ Rd_fun_d f a b c v₀ := by
    refine (rt_model_delta_l d.source_transitive d.source_nonempty (jc_rud_s f).delta0 ρ).trans ?_
    simp only [schema_read, jc_rud_s]
    exact rd_graph_sat_l (ZF.modelsKP Z) (image_env_l Subtype.val ρ) f (.bound 1) (.bound 2) (.bound 3) .newest
  have target : Formula.satisfies τ φ ↔ Rd_fun_d f x y z v₁ := by
    refine (rt_model_delta_l d.target_transitive d.target_nonempty (jc_rud_s f).delta0 τ).trans ?_
    simp only [schema_read, jc_rud_s]
    exact rd_graph_sat_l (ZF.modelsKP Z) (image_env_l Subtype.val τ) f (.bound 1) (.bound 2) (.bound 3) .newest
  have truth := d.elementary φ (jc_rud_s f).code.closed ρ τ
    (Fin.cases vv (Fin.cases ax (Fin.cases by₀ (fun _ => cz))))
  exact ⟨v₁, vv, target.mp (truth.mp (source.mpr val))⟩

private theorem sharp_seed_nested_graph_coherence_l {S C D X Y β γ k l : M.Domain}
    (left : SharpSeedLayerMap_d Z S C X β k) (right : SharpSeedLayerMap_d Z S D Y γ l)
    (sub : M.MemberSubset C D)
    (ordinals : ∀ a x y, M.IsOrdinal a → Rd_entry_d a x k → Rd_entry_d a y l → x = y) :
    ∀ a x y, Rd_entry_d a x k → Rd_entry_d a y l → x = y := by
  let K := ZF.models_kpi_l Z
  obtain ⟨α, oa, cut, level, levels⟩ :=
    er_relative_levels_l Z left.source_transitive left.target_transitive left.source_zf left.target_zf
      left.graph left.elementary left.seed left.height left.cut left.level
  obtain ⟨_, _, _, _, levels'⟩ :=
    er_relative_levels_l Z right.source_transitive right.target_transitive right.source_zf right.target_zf
      right.graph right.elementary right.seed right.height right.cut right.level
  obtainₛ Q, sep := ⟪a ∈ C | ∃ x ∈ X, rd_entry0_sat_l(a, x, k) ∧ rd_entry0_sat_l(a, x, l)⟫ via₀ (ZF.modelsKP Z)
  have read a : M.mem a Q ↔ M.mem a C ∧ ∃ x, Rd_entry_d a x k ∧ Rd_entry_d a x l :=
    (sep a).trans (and_congr_right fun _ =>
      ⟨fun ⟨x, _, ax, ax'⟩ => ⟨x, ax, ax'⟩,
        fun ⟨x, ax, ax'⟩ => ⟨x, left.graph.output_mem_of_pairMember ax, ax, ax'⟩⟩)
  have rud : Rd_closed_d Q := by
    intro f a b c ha hb hc v₀ val
    obtain ⟨_, x, ax, ax'⟩ := (read a).mp ha
    obtain ⟨_, y, by₀, by'⟩ := (read b).mp hb
    obtain ⟨_, z, cz, cz'⟩ := (read c).mp hc
    obtain ⟨u₀, vu, uVal⟩ := sharp_seed_rud_image_l Z left ax by₀ cz val
    obtain ⟨v₁, vv, vVal⟩ := sharp_seed_rud_image_l Z right ax' by' cz' val
    have eq : u₀ = v₁ := rd_fun_unique_l Z.1 uVal vVal
    exact (read v₀).mpr ⟨left.graph.input_mem_of_pairMember vu, u₀, vu, eq.symm ▸ vv⟩
  have seeds : M.MemberSubset S Q := fun a ha =>
    (read a).mpr ⟨left.graph.input_mem_of_pairMember (left.seed_members a ha), a,
      left.seed_members a ha, right.seed_members a ha⟩
  have lowerLayer {a P : M.Domain} (aα : M.mem a α) (lev : Ja_value_d S a P) : M.mem P Q := by
    have ao := oa.mem aα
    have aC := ((cut a).mp aα).1
    obtain ⟨x, _, ax⟩ := left.graph.2.2 a aC
    obtain ⟨y, _, ay⟩ := right.graph.2.2 a (sub a aC)
    have eq : x = y := ordinals a x y ao ax ay
    subst y
    obtain ⟨_, P₀, V₀, p₀, v₀, edge₀⟩ := levels a x ao ax
    obtain ⟨_, P₁, V₁, p₁, v₁, edge₁⟩ := levels' a x ao ay
    have eq₀ : P₀ = P := ja_value_unique_l S K p₀ lev
    have eq₁ : P₁ = P := ja_value_unique_l S K p₁ lev
    have targetEq : V₁ = V₀ := ja_value_unique_l S K v₁ v₀
    exact (read P).mpr ⟨ja_mem_l S K aα lev level, V₀,
      by simpa only [eq₀] using edge₀, by simpa only [eq₁, targetEq] using edge₁⟩
  have extend {a P : M.Domain} (aα : M.MemberSubset a α) (lev : Ja_value_d S a P)
      (lower : ∀ b, M.mem b a → ∀ W, Ja_value_d S b W → M.MemberSubset W Q) :
      M.MemberSubset P Q := by
    intro t ht
    rcases (ja_equation_l S K lev t).mp ht with hS | ⟨b, ba, W, w, T, step, hT⟩
    · exact seeds t hS
    · obtain ⟨U, next, closure⟩ := step
      have basis : M.MemberSubset U Q := fun z hz => ((next z).mp hz).elim
        (lower b ba W w z)
        (fun eq => (Z.1.eq_of_same_members z W eq).symm ▸ lowerLayer (aα b ba) w)
      exact (rd_closure_spec_l K closure).2.2 Q rud basis t hT
  obtainₛ Bad, bad := ⟪b ∈ α | ∃ P, ja_value_sat_l(S, b, P) ∧ (∃ t ∈ P, t ∉ Q)⟫
  have noBad : ∀ b, ¬ M.mem b Bad := by
    intro a ha
    obtain ⟨b, hb, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨a, ha⟩
    obtain ⟨bα, P, lev, t, ht, no⟩ := (bad b).mp hb
    have lower c (cb : M.mem c b) W (w : Ja_value_d S c W) z (hz : M.mem z W) : M.mem z Q := by
      apply Classical.byContradiction
      intro h
      exact least c ((bad c).mpr ⟨oa.transitive b bα c cb, W, w, z, hz, h⟩) cb
    exact no (extend (oa.transitive b bα) lev lower t ht)
  have lower a (aα : M.mem a α) P (lev : Ja_value_d S a P) z (hz : M.mem z P) : M.mem z Q := by
    apply Classical.byContradiction
    intro h
    exact noBad a ((bad a).mpr ⟨aα, P, lev, z, hz, h⟩)
  intro a x y ax ay
  obtain ⟨_, z, az, az'⟩ :=
    (read a).mp (extend (fun _ h => h) level lower a (left.graph.input_mem_of_pairMember ax))
  exact (left.graph.1.2 a x z ax az).trans (right.graph.1.2 a z y az' ay)

/-- 两个固定种子的相对层图，只需比较共同输入的序数，便可比较全部共同输入。 -/
theorem sharp_seed_ordinal_graph_coherence_l {S C D X Y β γ k l : M.Domain}
    (left : SharpSeedLayerMap_d Z S C X β k) (right : SharpSeedLayerMap_d Z S D Y γ l)
    (ordinals : ∀ a x y, M.IsOrdinal a → Rd_entry_d a x k → Rd_entry_d a y l → x = y) :
    ∀ a x y, Rd_entry_d a x k → Rd_entry_d a y l → x = y := by
  let K := ZF.models_kpi_l Z
  obtain ⟨α, oa, _, aC, _⟩ :=
    er_relative_levels_l Z left.source_transitive left.target_transitive left.source_zf left.target_zf
      left.graph left.elementary left.seed left.height left.cut left.level
  obtain ⟨δ, od, _, dD, _⟩ :=
    er_relative_levels_l Z right.source_transitive right.target_transitive right.source_zf right.target_zf
      right.graph right.elementary right.seed right.height right.cut right.level
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa od with eq | lt | gt
  · have same : C = D := ja_value_unique_l S K (eq ▸ aC) dD
    exact sharp_seed_nested_graph_coherence_l Z left right (fun _ h => same ▸ h) ordinals
  · exact sharp_seed_nested_graph_coherence_l Z left right
      (ja_mono_l S K (od.transitive α lt) aC dD) ordinals
  · have rev := sharp_seed_nested_graph_coherence_l Z right left
      (ja_mono_l S K (oa.transitive δ gt) dD aC)
      (fun a y x ao ay ax => (ordinals a x y ao ax ay).symm)
    exact fun a x y ax ay => (rev a y x ay ax).symm

/-- 局部序数读法相容时，实际层图在整个固定种子的 L(X) 上组装成初等移位。 -/
theorem sharp_lx_class_shift_of_ordinal_graphs_l {ω S : M.Domain}
    (hw : M.IsOmega ω) (ts : M.TransitiveSet S)
    {ι : Type v} (C X β g : ι → M.Domain)
    (stage : ∀ i, SharpSeedLayerMap_d Z S (C i) (X i) (β i) (g i))
    (ordinals : ∀ i j a b c, M.IsOrdinal a → Rd_entry_d a b (g i) → Rd_entry_d a c (g j) → b = c)
    (domainCofinal : ∀ a, M.IsOrdinal a → ∃ i, M.mem a (C i))
    (moved : ∃ i a b, M.IsOrdinal a ∧ Rd_entry_d a b (g i) ∧ b ≠ a) :
    let L := la_model_l S (ZF.models_kpi_l Z)
    ∃ j : L.Domain → L.Domain, Pe_d j ∧
      (∀ x y : L.Domain, j x = y ↔ ∃ i, Rd_entry_d x.val y.val (g i)) ∧
      (∀ x : L.Domain, x.val = S ∨ M.mem x.val S → j x = x) ∧
      ∃ a, M.IsOrdinal a.val ∧ j a ≠ a :=
  sharp_lx_class_shift_l Z hw ts C X β g stage
    (fun i j => sharp_seed_ordinal_graph_coherence_l Z (stage i) (stage j) (ordinals i j))
    domainCofinal moved

/-- 经过成员满且序数共尾的回嵌，移位的实际局部图仍决定整个目标 L(X) 的自嵌入。 -/
theorem sharp_lx_cofinal_ordinal_graph_shift_l {N : Structure.{w}} (W : N.Models ZF)
    {ω T : N.Domain} {S : M.Domain} (hw : N.IsOmega ω) (tr : N.TransitiveSet T)
    (back : N.Domain → M.Domain) (injective : Function.Injective back)
    (full : ∀ a y, M.mem y (back a) ↔ ∃ t, N.mem t a ∧ back t = y)
    (cofinal : ∀ a, M.IsOrdinal a → ∃ t, M.mem a (back t)) (seed : back T = S)
    {ι : Type v} (C X β g : ι → N.Domain)
    (stage : ∀ i, SharpSeedLayerMap_d W T (C i) (X i) (β i) (g i))
    (ordinals : ∀ i j a b c, N.IsOrdinal a → Rd_entry_d a b (g i) → Rd_entry_d a c (g j) → b = c)
    (domainCofinal : ∀ a, N.IsOrdinal a → ∃ i, N.mem a (C i))
    (moved : ∃ i a b, N.IsOrdinal a ∧ Rd_entry_d a b (g i) ∧ b ≠ a) :
    let U := la_model_l T (ZF.models_kpi_l W)
    let L := la_model_l S (ZF.models_kpi_l Z)
    ∃ j : L.Domain → L.Domain, Pe_d j ∧
      (∀ x y : L.Domain, j x = y ↔ ∃ (i : ι) (a b : U.Domain),
        back a.val = x.val ∧ back b.val = y.val ∧ Rd_entry_d a.val b.val (g i)) ∧
      (∀ x : L.Domain, x.val = S ∨ M.mem x.val S → j x = x) ∧
      ∃ a, M.IsOrdinal a.val ∧ j a ≠ a := by
  dsimp only
  let U := la_model_l T (ZF.models_kpi_l W)
  let L := la_model_l S (ZF.models_kpi_l Z)
  obtain ⟨j, ej, graph, fixed, movement⟩ :=
    sharp_lx_class_shift_of_ordinal_graphs_l W hw tr C X β g stage ordinals domainCofinal moved
  obtain ⟨k, ek, onto, read⟩ := sharp_lx_cofinal_inclusion_l Z W back injective full cofinal seed
  have ki : Function.Injective k := by
    intro a b eq
    have values := congrArg (fun x : L.Domain => x.val) eq
    exact Subtype.ext (injective ((read a).symm.trans (values.trans (read b))))
  let lift (x : L.Domain) : U.Domain := Classical.choose (onto x)
  have back_lift (x : L.Domain) : k (lift x) = x := Classical.choose_spec (onto x)
  have lift_back (a : U.Domain) : lift (k a) = a := ki (back_lift (k a))
  have liftElem : Pe_d lift := by
    intro n φ closed ρ
    exact ((ek φ closed (image_env_l lift ρ)).trans
      (Formula.closed_env_l φ closed (funext fun i => back_lift (ρ.bound i)))).symm
  let shift (x : L.Domain) : L.Domain := k (j (lift x))
  refine ⟨shift, ?_, ?_, ?_, ?_⟩
  · intro n φ closed ρ
    exact (liftElem φ closed ρ).trans ((ej φ closed (image_env_l lift ρ)).trans
      (ek φ closed (image_env_l j (image_env_l lift ρ))))
  · intro x y
    constructor
    · intro eq
      obtain ⟨i, edge⟩ := (graph (lift x) (j (lift x))).mp rfl
      exact ⟨i, lift x, j (lift x),
        (read (lift x)).symm.trans (congrArg (fun z : L.Domain => z.val) (back_lift x)),
        (read (j (lift x))).symm.trans (congrArg (fun z : L.Domain => z.val) eq), edge⟩
    · rintro ⟨i, a, b, ax, by₀, edge⟩
      have hx : k a = x := Subtype.ext ((read a).trans ax)
      have hy : k b = y := Subtype.ext ((read b).trans by₀)
      have ha : lift x = a := ki ((back_lift x).trans hx.symm)
      exact (congrArg k ((congrArg j ha).trans ((graph a b).mpr ⟨i, edge⟩))).trans hy
  · intro x hx
    have val : back (lift x).val = x.val :=
      (read (lift x)).symm.trans (congrArg (fun a : L.Domain => a.val) (back_lift x))
    have seedArg : (lift x).val = T ∨ N.mem (lift x).val T := by
      rcases hx with eq | hx
      · exact Or.inl (injective (val.trans (eq.trans seed.symm)))
      · have inside : M.mem (back (lift x).val) (back T) := by
          simpa only [val, seed] using hx
        exact Or.inr ((KP.kp_mem_image_l back injective full).mp inside)
    exact (congrArg k (fixed (lift x) seedArg)).trans (back_lift x)
  · obtain ⟨a, oa, ha⟩ := movement
    have imageOrd : M.IsOrdinal (back a.val) :=
      (KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) back injective full).mp oa
    refine ⟨k a, (read a).symm ▸ imageOrd, ?_⟩
    intro eq
    have h : j (lift (k a)) = a := ki eq
    exact ha ((congrArg j (lift_back a)).symm.trans h)

/-- 比较各层图在共同输入序数上的取值，即可在整个 L(ℝ) 上固定原种子和原实数。 -/
theorem sharp_lr_class_shift_of_ordinal_graphs_l {ω B S : M.Domain}
    (seed : Lr_seed_d Z ω B S)
    {ι : Type v} (C X β g : ι → M.Domain)
    (stage : ∀ i, SharpSeedLayerMap_d Z S (C i) (X i) (β i) (g i))
    (ordinals : ∀ i j a b c, M.IsOrdinal a → Rd_entry_d a b (g i) → Rd_entry_d a c (g j) → b = c)
    (domainCofinal : ∀ a, M.IsOrdinal a → ∃ i, M.mem a (C i))
    (moved : ∃ i a b, M.IsOrdinal a ∧ Rd_entry_d a b (g i) ∧ b ≠ a) :
    let R := lr_model_l Z
    ∃ j : R.Domain → R.Domain, Pe_d j ∧
      (∀ x y : R.Domain, j x = y ↔ ∃ i, Rd_entry_d x.val y.val (g i)) ∧
      (∀ x : R.Domain, x.val = S ∨ M.mem x.val S → j x = x) ∧
      (∀ x : R.Domain, M.mem x.val B → j x = x) ∧
      ∃ a, M.IsOrdinal a.val ∧ j a ≠ a :=
  sharp_lr_class_shift_l Z seed C X β g stage
    (fun i j => sharp_seed_ordinal_graph_coherence_l Z (stage i) (stage j) (ordinals i j))
    domainCofinal moved

end YesMetaZFC.SetTheory.InnerModel.Relative
