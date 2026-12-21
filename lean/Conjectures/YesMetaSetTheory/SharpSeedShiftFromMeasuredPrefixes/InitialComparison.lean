import Conjectures.YesMetaSetTheory.SharpSeedShiftFromMeasuredPrefixes.ClassShift
import YesMetaZFC.SetTheory.InnerModel.Condensation.Collapse
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTransitiveKP

/-! # 相对 Jensen 层的初段比较 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {S C X Y β k : M.Domain}

private theorem seed_layer_member_l (d : SharpSeedLayerMap_d Z S C X β k)
    {a b x y : M.Domain} (ax : Rd_entry_d a x k) (by₀ : Rd_entry_d b y k) :
    M.mem a b ↔ M.mem x y := by
  let A := rt_model_l C d.source_nonempty
  let B := rt_model_l X d.target_nonempty
  let a₀ : A.Domain := ⟨a, d.graph.input_mem_of_pairMember ax⟩
  let b₀ : A.Domain := ⟨b, d.graph.input_mem_of_pairMember by₀⟩
  let x₀ : B.Domain := ⟨x, d.graph.output_mem_of_pairMember ax⟩
  let y₀ : B.Domain := ⟨y, d.graph.output_mem_of_pairMember by₀⟩
  let ρ : Env A 2 := ⟨Fin.cases a₀ (fun _ => b₀), fun _ => a₀⟩
  let τ : Env B 2 := ⟨Fin.cases x₀ (fun _ => y₀), fun _ => x₀⟩
  let φ : Formula 1 2 := .mem .newest (.bound 1)
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((d.elementary φ ⟨rfl, rfl⟩ ρ τ (Fin.cases ax (fun _ => by₀))).trans
      (Formula.satisfies_mem_iff τ .newest (.bound 1)))

private theorem seed_layer_fixed_rud_l (d : SharpSeedLayerMap_d Z S C X β k)
    {Q : M.Domain} (fixed : ∀ x, M.mem x Q ↔ M.mem x C ∧ Rd_entry_d x x k) :
    Rd_closed_d Q := by
  intro f a b c ha hb hc v val
  obtain ⟨aC, aa⟩ := (fixed a).mp ha
  obtain ⟨bC, bb⟩ := (fixed b).mp hb
  obtain ⟨cC, cc⟩ := (fixed c).mp hc
  have closed := rt_rd_closed_l d.source_transitive d.source_nonempty (ZF.modelsKP d.source_zf) (ZF.modelsKP Z)
  have vC := closed f a b c aC bC cC v val
  obtain ⟨w, wX, vw⟩ := d.graph.2.2 v vC
  let A := rt_model_l C d.source_nonempty
  let B := rt_model_l X d.target_nonempty
  let a₀ : A.Domain := ⟨a, aC⟩
  let b₀ : A.Domain := ⟨b, bC⟩
  let c₀ : A.Domain := ⟨c, cC⟩
  let a₁ : B.Domain := ⟨a, d.graph.output_mem_of_pairMember aa⟩
  let b₁ : B.Domain := ⟨b, d.graph.output_mem_of_pairMember bb⟩
  let c₁ : B.Domain := ⟨c, d.graph.output_mem_of_pairMember cc⟩
  let ρ : Env A 4 := ⟨Fin.cases ⟨v, vC⟩ (Fin.cases a₀ (Fin.cases b₀ (fun _ => c₀))), fun _ => a₀⟩
  let τ : Env B 4 := ⟨Fin.cases ⟨w, wX⟩ (Fin.cases a₁ (Fin.cases b₁ (fun _ => c₁))), fun _ => a₁⟩
  let φ := (jc_rud_s f).code.erase
  have source : Formula.satisfies ρ φ ↔ Rd_fun_d f a b c v := by
    refine (rt_model_delta_l d.source_transitive d.source_nonempty (jc_rud_s f).delta0 ρ).trans ?_
    simp only [schema_read, jc_rud_s]
    exact rd_graph_sat_l (ZF.modelsKP Z) (image_env_l Subtype.val ρ) f (.bound 1) (.bound 2) (.bound 3) .newest
  have target : Formula.satisfies τ φ ↔ Rd_fun_d f a b c w := by
    refine (rt_model_delta_l d.target_transitive d.target_nonempty (jc_rud_s f).delta0 τ).trans ?_
    simp only [schema_read, jc_rud_s]
    exact rd_graph_sat_l (ZF.modelsKP Z) (image_env_l Subtype.val τ) f (.bound 1) (.bound 2) (.bound 3) .newest
  have truth := d.elementary φ (jc_rud_s f).code.closed ρ τ
    (Fin.cases vw (Fin.cases aa (Fin.cases bb (fun _ => cc))))
  have eq := rd_fun_unique_l Z.1 val (target.mp (truth.mp (source.mpr val)))
  exact (fixed v).mpr ⟨vC, eq.symm ▸ vw⟩

/-- 若相对层比较图的序数像向下封闭，则比较图逐点等于包含。 -/
theorem SharpSeedLayerMap_d.fixed_of_ordinal_initial_l (d : SharpSeedLayerMap_d Z S C X β k)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C X)
    (initial : ∀ a b x, Rd_entry_d a b k → M.IsOrdinal b → M.mem x b → ∃ y, Rd_entry_d y x k) :
    ∀ x, M.mem x C → Rd_entry_d x x k := by
  let K := ZF.models_kpi_l Z
  obtain ⟨α, oα, cutα, layer, levels⟩ :=
    er_relative_levels_l Z d.source_transitive d.target_transitive d.source_zf d.target_zf
      d.graph d.elementary d.seed d.height d.cut d.level
  obtainₛ V, vr := ⟪ranₛ(k)⟫
  obtainₛ O, ord := ⟪x ∈ V | Ord(x)⟫ via₀ (ZF.modelsKP Z)
  have trO : M.TransitiveSet O := by
    intro b hb x xb
    obtain ⟨bV, ob⟩ := (ord b).mp hb
    obtain ⟨a, ab⟩ := (vr b).mp bV
    exact (ord x).mpr ⟨(vr x).mpr (initial a b x ab ob xb), ob.mem xb⟩
  have fixedOrd := (mem_embedding_fixed_l Z d.source_transitive inj
    (fun _ _ _ _ ax by₀ => seed_layer_member_l Z d ax by₀) trO
    (fun x hx => (vr x).mp ((ord x).mp hx).1)).2
  have ordinal {a : M.Domain} (ac : M.mem a C) (oa : M.IsOrdinal a) : Rd_entry_d a a k := by
    obtain ⟨b, _, ab⟩ := d.graph.2.2 a ac
    have ob := (er_ordinal_l Z d.source_transitive d.target_transitive d.graph d.elementary ab).mp oa
    have bb := fixedOrd b ((ord b).mpr ⟨(vr b).mpr ⟨a, ab⟩, ob⟩)
    obtain rfl := inj.2 a b b ab bb
    exact ab
  obtainₛ Q, fixed := ⟪x ∈ C | rd_entry0_sat_l(x, x, k)⟫ via₀ (ZF.modelsKP Z)
  have rud := seed_layer_fixed_rud_l Z d fixed
  have fixedSeed : M.MemberSubset S Q := fun x xs =>
    (fixed x).mpr ⟨d.graph.input_mem_of_pairMember (d.seed_members x xs), d.seed_members x xs⟩
  have fixedLayer {a P : M.Domain} (aa : M.mem a α) (lev : Ja_value_d S a P) : M.mem P Q := by
    have oa := oα.mem aa
    have ax := ordinal ((cutα a).mp aa).1 oa
    obtain ⟨P₀, P₁, hP₀, hP₁, edge⟩ := (levels a a oa ax).2
    have p₀ : P₀ = P := ja_value_unique_l S K hP₀ lev
    have p₁ : P₁ = P := ja_value_unique_l S K hP₁ lev
    refine (fixed P).mpr ⟨ja_mem_l S K aa lev layer, ?_⟩
    simpa only [p₀, p₁] using edge
  have extend {a P : M.Domain} (sub : M.MemberSubset a α) (lev : Ja_value_d S a P)
      (lower : ∀ b, M.mem b a → ∀ V, Ja_value_d S b V → M.MemberSubset V Q) :
      M.MemberSubset P Q := by
    intro x hx
    rcases (ja_equation_l S K lev x).mp hx with xs | ⟨b, ba, W, w, T, step, xt⟩
    · exact fixedSeed x xs
    · obtain ⟨U, next, closure⟩ := step
      have seeds : M.MemberSubset U Q := fun t ht => ((next t).mp ht).elim
        (lower b ba W w t) (fun eq => (Z.1.eq_of_same_members t W eq).symm ▸ fixedLayer (sub b ba) w)
      exact (rd_closure_spec_l K closure).2.2 Q rud seeds x xt
  obtainₛ Bad, read := ⟪b ∈ α | ∃ P, ja_value_sat_l(S, b, P) ∧ (∃ t ∈ P, t ∉ Q)⟫
  have noBad : ∀ b, ¬ M.mem b Bad := by
    intro a ha
    obtain ⟨b, hb, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨a, ha⟩
    obtain ⟨bα, P, lev, t, ht, no⟩ := (read b).mp hb
    have lower c (cb : M.mem c b) W (w : Ja_value_d S c W) x (xW : M.mem x W) : M.mem x Q := by
      apply Classical.byContradiction
      intro xQ
      exact least c ((read c).mpr ⟨oα.transitive b bα c cb, W, w, x, xW, xQ⟩) cb
    exact no (extend (oα.transitive b bα) lev lower t ht)
  have lower a (aα : M.mem a α) P (lev : Ja_value_d S a P) x (hx : M.mem x P) : M.mem x Q := by
    apply Classical.byContradiction
    intro no
    exact noBad a ((read a).mpr ⟨aα, P, lev, x, hx, no⟩)
  exact fun x hx => ((fixed x).mp (extend (fun _ h => h) layer lower x hx)).2

/-- 沿嵌套的实际取值域比较两次坍塌。若短取值域的序数是长取值域的初段，
    两张逆坍塌图在短传递层逐点一致。 -/
theorem sharp_seed_initial_comparison_l {γ l : M.Domain}
    (small : SharpSeedLayerMap_d Z S C Y γ k) (large : SharpSeedLayerMap_d Z S X Y γ l)
    (kf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C Y) (lf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) l X Y)
    (nested : ∀ x, (∃ a, Rd_entry_d a x k) → ∃ b, Rd_entry_d b x l)
    (initial : ∀ x y, M.IsOrdinal x → M.mem y x →
      (∃ a, Rd_entry_d a x k) → (∃ b, Rd_entry_d b y l) → ∃ c, Rd_entry_d c y k) :
    ∀ a x, Rd_entry_d a x k → Rd_entry_d a x l := by
  obtainₛ V, vr := ⟪ranₛ(l)⟫
  have lV : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) l X V := ⟨⟨⟨lf.1.1, lf.1.2.1, fun b hb =>
    (lf.1.2.2 b hb).imp fun y hy => ⟨(vr y).mpr ⟨b, hy.2⟩, hy.2⟩⟩, lf.2⟩,
    fun x hx => ((vr x).mp hx).imp fun b bx => ⟨lf.1.input_mem_of_pairMember bx, bx⟩⟩
  obtainₛ l₀, reverse, rev := ⟪invₛ(l)⟫ via lV
  have kV : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) k C V := ⟨kf.1.1, kf.1.2.1, fun a ha =>
    (kf.1.2.2 a ha).imp fun x hx => ⟨(vr x).mpr (nested x ⟨a, hx.2⟩), hx.2⟩⟩
  obtainₛ i, fi, read := ⟪l₀ ∘ k⟫ via kV, reverse.1.1
  have entry a b : Rd_entry_d a b i ↔ ∃ x, Rd_entry_d a x k ∧ Rd_entry_d b x l :=
    (read a b).trans ⟨fun ⟨_, x, ax, xb⟩ => ⟨x, ax, (rev x b).mp xb⟩,
      fun ⟨x, ax, bx⟩ => ⟨kf.1.input_mem_of_pairMember ax, x, ax, (rev x b).mpr bx⟩⟩
  have inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) i C X := by
    refine ⟨fi, ?_⟩
    intro a b w aw bw
    obtain ⟨x, ax, wx⟩ := (entry a w).mp aw
    obtain ⟨y, by₀, wy⟩ := (entry b w).mp bw
    exact kf.2 a b y (lf.1.1.2 w x y wx wy ▸ ax) by₀
  let A := rt_model_l C small.source_nonempty
  let B := rt_model_l X large.source_nonempty
  let T := rt_model_l Y small.target_nonempty
  have elementary {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ : Env A n) (τ : Env B n)
      (pairs : ∀ j, Rd_entry_d (ρ.bound j).val (τ.bound j).val i) :
      Formula.satisfies ρ φ ↔ Formula.satisfies τ φ := by
    obtain_dep ⟨v, hv⟩ := wt_collect_l (fun j : Fin n => (entry _ _).mp (pairs j))
    let η : Env T n := ⟨fun j => ⟨v j, kf.1.output_mem_of_pairMember (hv j).1⟩,
      fun _ => ⟨S, kf.1.output_mem_of_pairMember small.seed⟩⟩
    exact (small.elementary φ closed ρ η (fun j => (hv j).1)).trans
      (large.elementary φ closed τ η (fun j => (hv j).2)).symm
  obtain ⟨α, oα, cut, level, _⟩ :=
    er_relative_levels_l Z large.source_transitive large.target_transitive large.source_zf large.target_zf
      large.graph large.elementary large.seed large.height large.cut large.level
  have d : SharpSeedLayerMap_d Z S C X α i :=
    ⟨small.source_transitive, large.source_transitive, small.source_nonempty, large.source_nonempty,
      small.source_zf, large.source_zf, fi, elementary, (entry S S).mpr ⟨S, small.seed, large.seed⟩,
      fun x hx => (entry x x).mpr ⟨x, small.seed_members x hx, large.seed_members x hx⟩, oα, cut, level⟩
  have pull a b t (ab : Rd_entry_d a b i) (ob : M.IsOrdinal b) (tb : M.mem t b) :
      ∃ c, Rd_entry_d c t i := by
    obtain ⟨x, ax, bx⟩ := (entry a b).mp ab
    obtain ⟨y, _, ty⟩ := lf.1.2.2 t (large.source_transitive b (lf.1.input_mem_of_pairMember bx) t tb)
    have ox := (er_ordinal_l Z large.source_transitive large.target_transitive large.graph large.elementary bx).mp ob
    have yx := (seed_layer_member_l Z large ty bx).mp tb
    obtain ⟨c, cy⟩ := initial x y ox yx ⟨a, ax⟩ ⟨t, ty⟩
    exact ⟨c, (entry c t).mpr ⟨y, cy, ty⟩⟩
  intro a x ax
  have aa := d.fixed_of_ordinal_initial_l Z inj pull a (kf.1.input_mem_of_pairMember ax)
  obtain ⟨y, ay, ay'⟩ := (entry a a).mp aa
  exact kf.1.1.2 a y x ay ax ▸ ay'

end YesMetaZFC.SetTheory.InnerModel.Relative
