import YesMetaZFC.SetTheory.LargeCardinal.Iteration.TreeSyntax

/-! # 传递反射层的实际迭代树核心

从同一树核心公式读回操作函数、后继和极限覆盖。局部公式中的见证经传递性
成为背景中的同一批图和坐标。活动边保留原关系目标，读回不需要目标良基。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} {L : M.Domain}
  (hL : M.TransitiveSet L) (nl : Nonempty {x // M.mem x L})
include hL

section
variable (hE : Extensional M)
include hE

private theoremₛ rt_tree_entry_formula_l {n} (ρ : Env (rt_model_l L nl) n) (a b f : Term n) :
    Formula.satisfies ρ (rd_entry0_m a b f) ↔
      Rd_entry_d (a.eval ρ).val (b.eval ρ).val (f.eval ρ).val :=
  (rd_entry0_sat_l (rt_model_ext_l hE hL nl) ρ a b f).trans (rt_entry_l hL nl hE ..)

private theoremₛ rt_tree_pair_formula_l {n} (ρ : Env (rt_model_l L nl) n) (p a b : Term n) :
    Formula.satisfies ρ (kpair0_m p a b) ↔
      KPair_d M (p.eval ρ).val (a.eval ρ).val (b.eval ρ).val := by
  simpa only [eval_image_env_l (M := (rt_model_l L nl)) (N := M) Subtype.val] using
    (rt_model_delta_l hL nl (kpair0_delta_l p a b) ρ).trans (kpair0_sat_l hE ..)

private theoremₛ rt_tree_map_formula_l {n} (ρ : Env (rt_model_l L nl) n) (G i j f : Term n) :
    Formula.satisfies ρ (it_map_m G i j f) ↔
      It_map_d (G.eval ρ).val (i.eval ρ).val (j.eval ρ).val (f.eval ρ).val := by
  have pair (r : (rt_model_l L nl).Domain) : KPair_d (rt_model_l L nl) r (i.eval ρ) (j.eval ρ) ↔
      KPair_d M r.val (i.eval ρ).val (j.eval ρ).val := by
    let η : Env (rt_model_l L nl) 3 := ⟨Fin.cases r (Fin.cases (i.eval ρ) (fun _ => j.eval ρ)), fun _ => r⟩
    exact (kpair0_sat_l (rt_model_ext_l hE hL nl) η .newest (.bound 1) (.bound 2)).symm.trans
      (rt_tree_pair_formula_l hL nl hE η .newest (.bound 1) (.bound 2))
  rw [it_map_sat_l (rt_model_ext_l hE hL nl)]
  constructor
  · rintro ⟨r, kp, hf⟩
    exact ⟨r.val, (pair r).mp kp, (rt_entry_l hL nl hE ..).mp hf⟩
  · rintro ⟨r, kp, hf⟩
    let x : (rt_model_l L nl).Domain := ⟨r, (rd_entry_transitive_l hL (G.eval ρ).property hf).1⟩
    exact ⟨x, (pair x).mpr kp, (rt_entry_l hL nl hE ..).mpr hf⟩

private theoremₛ rt_tree_pred_formula_l {n} (ρ : Env (rt_model_l L nl) n) (T k j : Term n)
    (h : Formula.satisfies ρ (it_pred_m T k j)) :
    It_pred_d (T.eval ρ).val (k.eval ρ).val (j.eval ρ).val := by
  have pred := (it_pred_sat_l (rt_model_ext_l hE hL nl) ρ T k j).mp h
  refine ⟨pred.1, fun i => ⟨?_, ?_⟩⟩
  · intro hi
    let x : (rt_model_l L nl).Domain := ⟨i, (rd_entry_transitive_l hL (T.eval ρ).property hi).1⟩
    rcases (pred.2 x).mp ((rt_entry_l hL nl hE ..).mpr hi) with eq | entry
    · exact Or.inl (congrArg Subtype.val eq)
    · exact Or.inr ((rt_entry_l hL nl hE ..).mp entry)
  · rintro (rfl | hi)
    · exact (rt_entry_l hL nl hE ..).mp ((pred.2 (j.eval ρ)).mpr (Or.inl rfl))
    · let x : (rt_model_l L nl).Domain := ⟨i, (rd_entry_transitive_l hL (T.eval ρ).property hi).1⟩
      exact (rt_entry_l hL nl hE ..).mp
        ((pred.2 x).mpr (Or.inr ((rt_entry_l hL nl hE ..).mpr hi)))

end

variable (Z : M.Models ZF)

/-- 从原反射公式读回根、原操作图的函数性与定义域，以及每个实际极限
    模型中的全部元素由原入腿覆盖。 -/
theoremₛ rt_tree_core_fields_l {n} (ρ : Env (rt_model_l L nl) n) (ω c α T Q G E : Term n)
    (hw : M.IsOmega (ω.eval ρ).val)
    (sat : Formula.satisfies ρ (it_tree_core_m ω c α T Q G E)) :
    (∀ z, (∀ x, ¬ M.mem x z) → Rd_entry_d z (c.eval ρ).val (Q.eval ρ).val) ∧
    M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) (E.eval ρ).val ∧
    (∀ i, (∃ p, Rd_entry_d i p (E.eval ρ).val) ↔
      ∃ j, M.mem j (α.eval ρ).val ∧ M.SuccessorOf j i) ∧
    (∀ δ, M.mem δ (α.eval ρ).val → M.IsLimitOrdinal δ →
      It_limit_d (T.eval ρ).val (Q.eval ρ).val (G.eval ρ).val δ) := by
  simp only [it_tree_core_m, Formula.satisfies_conj_iff] at sat
  obtain ⟨_, _, roots, funs, domain, _, limits⟩ := sat
  refine ⟨?_, (rt_function_formula_l hL nl Z.1 (KP.exists_pair (ZF.modelsKP Z)) ρ E).mp funs, ?_, ?_⟩
  · simp only [Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_isEmpty_iff, rt_tree_entry_formula_l hL nl Z.1,
      Definitional.Term.eval_weaken, Definitional.Term.eval_newest] at roots
    intro z hz
    obtain_dep ⟨o, empty, ho⟩ := hw.1.1
    have eq := Z.1.eq_of_same_members o z fun x => iff_of_false (empty x) (hz x)
    exact roots ⟨z, hL _ (ω.eval ρ).property _ (eq ▸ ho)⟩ (fun x => hz x.val)
  · simp only [Formula.satisfies_forall_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_iff_iff, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      KP.succ0_sat_l (rt_model_ext_l Z.1 hL nl), rt_successor_l hL nl Z.1, rt_tree_entry_formula_l hL nl Z.1,
      Definitional.Term.eval_weaken, Definitional.Term.eval_newest] at domain
    intro i
    constructor
    · rintro ⟨p, ip⟩
      have own := rd_entry_transitive_l hL (E.eval ρ).property ip
      obtain ⟨j, hj, succ⟩ := (domain ⟨i, own.1⟩).mp ⟨⟨p, own.2⟩, ip⟩
      exact ⟨j.val, hj, succ⟩
    · rintro ⟨j, hj, succ⟩
      have hjL := hL _ (α.eval ρ).property _ hj
      have hiL := hL j hjL i succ.predecessor_mem
      obtain ⟨p, hp⟩ := (domain ⟨i, hiL⟩).mpr ⟨⟨j, hjL⟩, hj, succ⟩
      exact ⟨p.val, hp⟩
  · simp only [Formula.satisfies_forall_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_exists_iff, Formula.satisfies_imp_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_isLimitOrdinal_iff, rt_limit_l hL nl (ZF.modelsKP Z),
      rt_tree_entry_formula_l hL nl Z.1, rt_tree_pair_formula_l hL nl Z.1,
      rt_tree_map_formula_l hL nl Z.1, Definitional.Term.eval_weaken,
      Definitional.Term.eval_newest] at limits
    intro δ hδ lim a X R da pair y hy
    have hδL := hL _ (α.eval ρ).property _ hδ
    have ha := (rd_entry_transitive_l hL (Q.eval ρ).property da).2
    have parts := pair.mem_l M hL ha
    obtain ⟨i, hi, leg, f, map, x, xy⟩ := limits
      ⟨δ, hδL⟩ hδ lim ⟨a, ha⟩ ⟨X, parts.1⟩ ⟨R, parts.2⟩ da pair ⟨y, hL X parts.1 y hy⟩ hy
    exact ⟨i.val, hi, leg, f.val, map, x.val, xy⟩

/-- 将已经沿外层初等图回拉的同一模型列和边列升级为实际树核心。
    原活动子公式的读回可使用所属行、前驱行、末端行和操作行的实际图证书。 -/
theoremₛ rt_tree_core_reflect_read_l {n} (ρ : Env (rt_model_l L nl) n) (ω c α T Q G E : Term n)
    (hw : M.IsOmega (ω.eval ρ).val)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) (ω.eval ρ).val (α.eval ρ).val (T.eval ρ).val (Q.eval ρ).val (G.eval ρ).val)
    (sat : Formula.satisfies ρ (it_tree_core_m ω c α T Q G E))
    (readActive : ∀ {d} (η : Env (rt_model_l L nl) d) (w a b m f p : Term d),
      Formula.satisfies η (it_active_m w a b m f p) → ∀ i k j,
      (w.eval η).val = (ω.eval ρ).val →
      M.mem j (α.eval ρ).val → M.SuccessorOf j i → It_pred_d (T.eval ρ).val k j →
      Rd_entry_d i (a.eval η).val (Q.eval ρ).val →
      Rd_entry_d k (b.eval η).val (Q.eval ρ).val →
      Rd_entry_d j (m.eval η).val (Q.eval ρ).val →
      It_map_d (G.eval ρ).val k j (f.eval η).val →
      Rd_entry_d i (p.eval η).val (E.eval ρ).val →
      It_active_d Z (w.eval η).val (a.eval η).val (b.eval η).val (m.eval η).val
        (f.eval η).val (p.eval η).val) :
    It_tree_core_d Z (ω.eval ρ).val (c.eval ρ).val (α.eval ρ).val
      (T.eval ρ).val (Q.eval ρ).val (G.eval ρ).val (E.eval ρ).val := by
  obtain ⟨roots, funs, domain, limits⟩ := rt_tree_core_fields_l hL nl Z ρ ω c α T Q G E hw sat
  simp only [it_tree_core_m, Formula.satisfies_conj_iff] at sat
  obtain ⟨_, _, _, _, _, steps, _⟩ := sat
  simp only [Formula.satisfies_forall_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_conj_iff, Formula.satisfies_disj_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_isEmpty_iff, Formula.satisfies_extensionalEq_iff_eq (rt_model_ext_l Z.1 hL nl),
    KP.succ0_sat_l (rt_model_ext_l Z.1 hL nl), rt_successor_l hL nl Z.1,
    rt_tree_entry_formula_l hL nl Z.1, rt_tree_map_formula_l hL nl Z.1,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest] at steps
  refine ⟨hw, diagram, roots, funs, domain, ?_, limits⟩
  intro i j hj succ
  have hjL := hL _ (α.eval ρ).property _ hj
  have hiL := hL j hjL i succ.predecessor_mem
  obtain ⟨k, a, b, m, f, p, pred, ia, kb, jm, edge, ip, mode⟩ :=
    steps ⟨i, hiL⟩ ⟨j, hjL⟩ hj succ
  let η : Env (rt_model_l L nl) (n + 8) :=
    ((((((((ρ.push ⟨i, hiL⟩).push ⟨j, hjL⟩).push k).push a).push b).push m).push f).push p)
  have actualPred : It_pred_d (T.eval ρ).val k.val j := by
    let liftedTree : Term (n + 8) :=
      T.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken
    have treeValue : (liftedTree.eval η).val = (T.eval ρ).val := by
      cases T <;> rfl
    have reflected := rt_tree_pred_formula_l hL nl Z.1 η liftedTree _ _ pred
    change It_pred_d (liftedTree.eval η).val k.val j at reflected
    rw [treeValue] at reflected
    exact reflected
  refine ⟨k.val, a.val, b.val, m.val, f.val, p.val, actualPred, ia, kb, jm, edge, ip, ?_⟩
  rcases mode with ⟨padding, ki, ma, identity⟩ | active
  · refine Or.inl ⟨fun x hx => padding ⟨x, hL _ p.property _ hx⟩ hx,
      congrArg Subtype.val ki, congrArg Subtype.val ma, ?_⟩
    intro x y xy
    have owned := rd_entry_transitive_l hL f.property xy
    exact congrArg Subtype.val (identity ⟨x, owned.1⟩ ⟨y, owned.2⟩ xy)
  · let w : Term (n + 8) := ω.weaken.weaken.weaken.weaken.weaken.weaken.weaken.weaken
    have sameOmega : (w.eval η).val = (ω.eval ρ).val := by
      cases ω <;> rfl
    have localActive : Formula.satisfies η (it_active_m w (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) :=
      active
    have edgeActive : It_active_d Z (w.eval η).val a.val b.val m.val f.val p.val :=
      readActive η w (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
        localActive i k.val j sameOmega hj succ actualPred ia kb jm edge ip
    exact Or.inr (sameOmega ▸ edgeActive)

end YesMetaZFC.SetTheory.LargeCardinal
