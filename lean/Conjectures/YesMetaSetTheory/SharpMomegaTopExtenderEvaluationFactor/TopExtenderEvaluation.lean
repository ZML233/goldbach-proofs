import Conjectures.YesMetaSetTheory.SharpMomegaTopExtenderEvaluationFactor.TopExtender

/-! # Steel §3.2 顶扩张子对源内代表的种子求值

在 Jensen 源层分离原子真值集，并将坐标拉回方程搬到目标层。
这些方程用于在同一张顶扩张子图的超幂上定义求值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_eval_embedding_graph_l {ω X P Y Q j}
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
  obtain_dep ⟨_, _, _, _, _, _, e⟩ := emb
  exact e.1.1

private theoremₛ momega_eval_seed_l {ω B P Q β X Y j κ k L K R n a D}
    (ob : M.IsOrdinal β) (target : Ja_value_d B β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k) (bound : M.MemberSubset L k)
    (hn : M.mem n ω) (space : Ep_space_d κ n D) (ha : Fn0_d n L a) :
    ∃ D', Rd_entry_d D D' j ∧ M.mem a D' := by
  let kP := ZF.modelsKP Z
  have hw := sourceCode.omega
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) target
  have jfun := momega_eval_embedding_graph_l Z emb
  have ωκ := ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb sourceCode.transitive ty crit
  have jn := crit.fixed n (crit.ordinal.transitive ω ωκ n hn)
  obtain_dep ⟨D', _, jD⟩ := jfun.2.2 D (sourceCode.space_mem_l Z hn space)
  obtain_dep ⟨H, hHY, hH⟩ := ja_finite_space_l Z hw ob target
    (jfun.output_mem_of_pairMember crit.image) hn
  have haY := ty H hHY a ((hH a).mpr (fn0_function_l kP (ha.mono_target_l bound)))
  exact ⟨D', jD, es_seed_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb sourceCode.transitive ty jn crit.image jD space bound haY ha⟩

/-- 任意源内代表在其有限支撑处有唯一的目标求值。 -/
theoremₛ sharp4MOmega_seed_evaluation_l {ω B P Q β X Y j κ k L K R n a D f}
    (ob : M.IsOrdinal β) (target : Ja_value_d B β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k) (bound : M.MemberSubset L k)
    (hn : M.mem n ω) (space : Ep_space_d κ n D) (ha : Fn0_d n L a)
    (hfX : M.mem f X) (hf : Fn0_d D X f) :
    ∃ y, M.mem y Y ∧ Ee_value_d j a f y ∧ ∀ z, Ee_value_d j a f z → z = y := by
  obtain_dep ⟨D', jD, haD'⟩ := momega_eval_seed_l Z ob target sourceCode emb crit bound hn space ha
  exact ed_evaluation_l Z sourceCode.omega emb sourceCode.transitive
    (ja_value_trans_l (ZF.models_kpi_l Z) target) jD haD' (sourceCode.function_l Z hfX hf)

/-- 用源层内的有界真值集读取原子，测度恰取自派生图 F 的这一行。 -/
theoremₛ sharp4MOmega_top_evaluation_atoms_l
    {ω A B P Q α β X Y j κ k L K R S F n a D U f g y z}
    (oa : M.IsOrdinal α) (ob : M.IsOrdinal β) (source : Ja_value_d A α X) (target : Ja_value_d B β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k) (bound : M.MemberSubset L k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F) (family : Em_source_d ω κ L X F)
    (hn : M.mem n ω) (space : Ep_space_d κ n D) (ha : Fn0_d n L a)
    (row : Rd_entry_d a U F) (hfX : M.mem f X) (hf : Fn0_d D X f)
    (hgX : M.mem g X) (hg : Fn0_d D X g) (ey : Ee_value_d j a f y) (ez : Ee_value_d j a g z) :
    (Rp_eq_d X U f g ↔ y = z) ∧ (Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R f g ↔ M.mem y z) := by
  let kP := ZF.modelsKP Z
  have hw := sourceCode.omega
  have tx := sourceCode.transitive
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) target
  have jfun := momega_eval_embedding_graph_l Z emb
  obtain_dep ⟨_, model⟩ := sourceCode.code
  obtain_dep ⟨D', jD, haD'⟩ := momega_eval_seed_l Z ob target sourceCode emb crit bound hn space ha
  obtain_dep ⟨_, C, hCX, hFC⟩ := sourceCode.function_l Z hfX hf
  obtain_dep ⟨_, E, hEX, hGE⟩ := sourceCode.function_l Z hgX hg
  obtain_dep ⟨C', _, jC⟩ := jfun.2.2 C hCX
  obtain_dep ⟨E', _, jE⟩ := jfun.2.2 E hEX
  obtain_dep ⟨f', jf, hay⟩ := ey
  obtain_dep ⟨g', jg, haz⟩ := ez
  have ff := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty jD jC jf).mp hFC
  have gg := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty jD jE jg).mp hGE
  have ultra := family.at_l Z.1 row ha space
  have atom (b : Bool) :
      (∃ T, M.mem T U ∧ ∀ s, M.mem s T → Rp_atom_d (kp_pair_l (ZF.modelsKP Z)) b X R f g s) ↔
        (if b then y = z else M.mem y z) := by
    let φ : Delta0UnarySchema 4 := {
      code := closedₛ[by cases b <;> simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]]
        Formula.existsMem (.bound 4) (Formula.existsMem (.bound 4)
          (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 4))
            (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
              (if b then Formula.extensionalEq (.bound 1) .newest else .mem (.bound 1) .newest))))
      delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (by cases b; exact .mem _ _; exact .atom _ _ _)))) }
    let ρ : Env M 4 := (((⟨fun _ => C, fun _ => C⟩ : Env M 1).push E).push f).push g
    let η : Env M 4 := (((⟨fun _ => C', fun _ => C'⟩ : Env M 1).push E').push f').push g'
    have read (σ : Env M 4) s : φ.toUnarySchema.denote σ s ↔
        ∃ x, M.mem x (σ.bound 3) ∧ ∃ t, M.mem t (σ.bound 2) ∧
          Rd_entry_d s x (σ.bound 1) ∧ Rd_entry_d s t (σ.bound 0) ∧ (if b then x = t else M.mem x t) := by
      cases b <;> simp only [φ, Bool.false_eq_true, ↓reduceIte, schema_eval, Formula.satisfies_existsMem_iff,
        Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1, Formula.satisfies_mem_iff,
        Formula.satisfies_extensionalEq_iff_eq Z.1] <;> rfl
    have sourceRead s : φ.toUnarySchema.denote ρ s ↔ Rp_atom_d (kp_pair_l (ZF.modelsKP Z)) b X R f g s := by
      rw [read]
      constructor
      · rintro ⟨x, hx, t, ht, fx, gt, rel⟩
        refine_pack ⟨x, tx C hCX x hx, t, tx E hEX t ht, fx, gt, ?_⟩
        cases b
        · exact (model.2 x t).mpr ⟨tx C hCX x hx, tx E hEX t ht, rel⟩
        · exact rel
      · rintro ⟨x, _, t, _, fx, gt, rel⟩
        refine_pack ⟨x, (hFC.bound_l fx).2, t, (hGE.bound_l gt).2, fx, gt, ?_⟩
        cases b
        · exact ((model.2 x t).mp rel).2.2
        · exact rel
    have targetRead : φ.toUnarySchema.denote η a ↔ (if b then y = z else M.mem y z) := (read η a).trans
      ⟨fun ⟨x, _, t, _, fx, gt, rel⟩ =>
        (fn0_function_l kP ff).1.2 a x y fx hay ▸ (fn0_function_l kP gg).1.2 a t z gt haz ▸ rel,
        fun rel => ⟨y, (ff.bound_l hay).2, z, (gg.bound_l haz).2, hay, haz, rel⟩⟩
    obtain_dep ⟨T, hTX, truth, large⟩ := sharp4MOmega_top_measure_delta_l Z hw oa ob source target emb crit
      bound derived hn ha row φ ρ η (Fin.cases jg (Fin.cases jf (Fin.cases jE (fun _ => jC))))
    constructor
    · rintro ⟨W, hWU, hW⟩
      have subset : M.MemberSubset T D := fun s hs => (space s).mpr ((truth s).mp hs).1
      have lift : M.MemberSubset W T := fun s hs =>
        (truth s).mpr ⟨(space s).mp (ultra.base.bounds W hWU s hs), (sourceRead s).mpr (hW s hs)⟩
      exact targetRead.mp (large.mp (ultra.upward W T hWU hTX subset lift))
    · intro ht
      exact ⟨T, large.mpr (targetRead.mpr ht), fun s hs => (sourceRead s).mp ((truth s).mp hs).2⟩
  exact ⟨(rp_atom_eq_l (kp_pair_l (ZF.modelsKP Z)) (R := R)).symm.trans (atom true), atom false⟩

private theoremₛ momega_eval_coordinates_fixed_l {ω X P Y Q j κ k K R m n r}
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (ty : M.TransitiveSet Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (hm : M.mem m ω) (hn : M.mem n ω) (hr : Fn0_d m n r) :
    Rd_entry_d m m j ∧ Rd_entry_d n n j ∧ Rd_entry_d r r j := by
  let kP := ZF.modelsKP Z
  have hw := sourceCode.omega
  have tx := sourceCode.transitive
  have jfun := momega_eval_embedding_graph_l Z emb
  have ωκ := ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty crit
  have mκ := crit.ordinal.transitive ω ωκ m hm
  have nκ := crit.ordinal.transitive ω ωκ n hn
  have jm := crit.fixed m mκ
  have jn := crit.fixed n nκ
  have rK := ((sourceCode.finite_l kP) r).mpr ⟨m, hm,
    fn0_function_l kP (hr.mono_target_l (fun i hi => crit.ordinal.transitive n nκ i hi))⟩
  obtain_dep ⟨r', _, jr⟩ := jfun.2.2 r (tx K sourceCode.finite.mem_l r rK)
  have hr' := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty jm jn jr).mp hr
  have eq := hr.ext_l Z.1 hr' (fun i hi => by
    obtain_dep ⟨x, hx, edge⟩ := hr.2.1 i hi
    have ji := crit.fixed i (crit.ordinal.transitive m mκ i hi)
    have jx := crit.fixed x (crit.ordinal.transitive n nκ x hx)
    exact ⟨x, edge, (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty ji jx jr).mp edge⟩)
  exact ⟨jm, jn, eq.symm ▸ jr⟩

/-- 坐标拉回的有界方程直接经移位传到目标种子。 -/
theoremₛ sharp4MOmega_top_evaluation_pull_l {ω B P Q β X Y j κ k L K R m n r a b f g y z}
    (ob : M.IsOrdinal β) (target : Ja_value_d B β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k) (bound : M.MemberSubset L k)
    (hm : M.mem m ω) (hn : M.mem n ω) (hr : Fn0_d m n r)
    (hb : Fn0_d n L b) (ha : Cp0_d m n L r b a)
    (hfX : M.mem f X) (hgX : M.mem g X) (pull : Ep_pull_d κ X m n r f g)
    (ey : Ee_value_d j a f y) (ez : Ee_value_d j b g z) : y = z := by
  have hw := sourceCode.omega
  have tx := sourceCode.transitive
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) target
  have jfun := momega_eval_embedding_graph_l Z emb
  obtain_dep ⟨jm, jn, jr⟩ := momega_eval_coordinates_fixed_l Z sourceCode ty emb crit hm hn hr
  obtain_dep ⟨D, hD, ff⟩ := pull.1
  obtain_dep ⟨E, hE, gg⟩ := pull.2.1
  obtain_dep ⟨D', jD, haD'⟩ := momega_eval_seed_l Z ob target sourceCode emb crit bound hm hD ha.1
  obtain_dep ⟨E', jE, hbE'⟩ := momega_eval_seed_l Z ob target sourceCode emb crit bound hn hE hb
  obtain_dep ⟨_, C, hCX, fc⟩ := sourceCode.function_l Z hfX ff
  obtain_dep ⟨C', _, jC⟩ := jfun.2.2 C hCX
  obtain_dep ⟨f', jf, hay⟩ := ey
  obtain_dep ⟨g', jg, hbz⟩ := ez
  have ff' := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty jD jC jf).mp fc
  let φ : Formula 1 9 := Formula.forallMem (.bound 3) (Formula.forallMem (.bound 5)
    (.imp (cp0_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 1) .newest)
      (Formula.forallMem (.bound 4)
        (.iff (rd_entry0_m (.bound 1) .newest (.bound 4)) (rd_entry0_m (.bound 2) .newest (.bound 3))))))
  have tr := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb tx ty φ
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (.forallMem _ (.forallMem _ (.imp (cp0_delta_l ..)
      (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))
    ⟨Fin.cases g (Fin.cases f (Fin.cases C (Fin.cases E (Fin.cases D (Fin.cases r
      (Fin.cases κ (Fin.cases n (fun _ => m)))))))), fun _ => m⟩
    ⟨Fin.cases g' (Fin.cases f' (Fin.cases C' (Fin.cases E' (Fin.cases D' (Fin.cases r
      (Fin.cases k (Fin.cases n (fun _ => m)))))))), fun _ => m⟩
    (Fin.cases jg (Fin.cases jf (Fin.cases jC (Fin.cases jE (Fin.cases jD (Fin.cases jr
      (Fin.cases crit.image (Fin.cases jn (fun _ => jm)))))))))
  simp only [schema_read, φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_iff_iff, cp0_sat_l Z.1, rd_entry0_sat_l Z.1] at tr
  have point := tr.mp (fun s hs t _ comp x _ => (pull.2.2 s t ((hE s).mp hs) comp x).symm)
  have hby := (point b hbE' a haD' (cp0_mono_l bound ha) y (ff'.bound_l hay).2).mp hay
  obtain_dep ⟨v, _, _, unique⟩ := ed_evaluation_l Z hw emb tx ty jE hbE' (sourceCode.function_l Z hgX gg)
  exact (unique y ⟨g', jg, hby⟩).trans (unique z ⟨g', jg, hbz⟩).symm

end YesMetaZFC.SetTheory.InnerModel
