import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullFormula
import YesMetaZFC.Model.SetTheory.EM.Realization
import YesMetaZFC.Model.SetTheory.EM.StandardDecode
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 以内部公式取值图实现有限参数的定义闭包 -/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
variable {ω c C R B d A T S D f : M.Domain}
variable {hn : Nonempty {x // M.mem x C}}

/-- 有限参数唯一值的标准公式编译到既有内部函数图。 -/
theoremₛ sharp_flat_of_definable_l (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP z)) c C R)
    (flat : Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c C d B A T S D f) (x : ((rt_model_l C hn)).Domain)
    (definable : SharpDefinableFrom_d (fun y : ((rt_model_l C hn)).Domain => M.mem y.val B) x) :
    ∃ t, M.PairMember (kp_pair_l (ZF.modelsKP z)) t x.val f := by
  let k := ZF.modelsKP z
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) source.1.2.1
  let base : L.Domain := ⟨d, flat.point⟩
  obtain_dep ⟨n, p, φ, support, unique⟩ := definable
  let ρ : Env ((rt_model_l C hn)) n := ⟨p, fun _ => x⟩
  let ψ : Formula 1 (n+1) := pred_m φ (fun j => .bound j.castSucc) (.bound (Fin.last n))
  let body := source_core_l ψ
  have closed : body.FreeClosed :=
    source_core_closed_l ψ (pred_m_freeClosed φ _ _ (fun _ => rfl) rfl)
  obtain_dep ⟨a, i, code⟩ := st_code_exists_l (kp_pair_l (ZF.modelsKP z)) z hw body closed
  obtain_dep ⟨s, seq⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP z)) k (fun j => (p j).val)
  obtain_dep ⟨b, nb⟩ := num_exists_l k n
  have params : M.mem s S :=
    (flat.params s).mpr ⟨b, num_mem_l z.1 hw nb, seq.function_l (kp_pair_l (ZF.modelsKP z)) k nb support⟩
  obtain_dep ⟨l, label⟩ := (kp_pair_l (ZF.modelsKP z)).total a i
  obtain_dep ⟨t, task⟩ := (kp_pair_l (ZF.modelsKP z)).total l s
  have reads (y : ((rt_model_l C hn)).Domain) : St_pred_d (N := L) body ρ.free p y ↔ φ.denote ρ y := by
    let η : Env ((rt_model_l C hn)) (n+1) := St_env_m ρ.free p y
    let τ : Env L (n+1) := ⟨η.bound, η.free⟩
    refine (source_core_sat_l ψ τ).trans ((smem_formula_l (kp_pair_l (ZF.modelsKP z)) source hn ψ η).symm.trans ?_)
    refine (pred_sat_l ((rt_model_l C hn)) φ η _ _).trans ?_
    have last : (.bound (Fin.last n) : Term (n+1)).eval η = y :=
      Fin.lastCases_last (motive := fun _ => ((rt_model_l C hn)).Domain) (last := y) (cast := p)
    rw [last]
    apply sharp_schema_env_l
    funext j
    exact Fin.lastCases_castSucc (motive := fun _ => ((rt_model_l C hn)).Domain) (last := y) (cast := p) j
  have uniq : St_unique_d (N := L) body ρ.free p x :=
    ⟨(reads x).mpr ((unique x).mpr rfl), fun y hy => (unique y).mp ((reads y).mp hy)⟩
  have pad : (St_pad_m base p : Fin n → L.Domain) = p := st_pad_self_l base p
  have value : Wsk_unique_d (kp_pair_l (ZF.modelsKP z)) ω c C d a i s x.val :=
    (code.unique_l (kp_pair_l (ZF.modelsKP z)) z hw source.1 base x p ρ.free seq).mpr (pad.symm ▸ uniq)
  obtain_dep ⟨len, prog, root, _, form, _, index, _⟩ := code
  have labelMem := (flat.labels l).mpr ⟨a, (flat.codes a).mpr ⟨len, prog, root, form⟩,
    i, num_mem_l z.1 hw index, label⟩
  exact ⟨t, (flat.values t x.val).mpr ⟨(flat.domain t).mpr ⟨l, labelMem, s, params, task⟩,
    a, i, l, s, label, task, Or.inl value⟩⟩

/-- 固定内部程序、有限参数图和值位，读出一个以支点为附加参数的原语言图式。 -/
private theoremₛ sharp_read_witness_l (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP z)) c C R)
    (tr : M.TransitiveSet C) (base : ((rt_model_l C hn)).Domain) {a i n s m P r : M.Domain} {k l : Nat}
    (names : Sformula_d (kp_pair_l (ZF.modelsKP z)) ω a m P r) (hi : M.mem i ω)
    (nn : Num_d k n) (nr : Num_d l r) (p : Fin k → ((rt_model_l C hn)).Domain)
    (seq : Wt_seq_d (kp_pair_l (ZF.modelsKP z)) (fun j => (p j).val) s) :
    ∃ φ : UnarySchema (k+1), ∀ y : ((rt_model_l C hn)).Domain,
      φ.denote ((⟨p, fun _ => base⟩ : Env ((rt_model_l C hn)) k).push base) y ↔
        Ssk_wit_d (kp_pair_l (ZF.modelsKP z)) ω c C base.val a i s y.val := by
  classical
  let K := ZF.modelsKP z
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP z)) (R := R) source.1.2.1
  let v (j : M.Domain) : Term (k+2) :=
    if j = i then .newest else if hj : M.mem j n then
      .bound (Classical.choose ((wt_num_members_l z.1 nn j).mp hj)).succ.succ else .bound 1
  have closed j : (v j).freeSupport = [] := by
    by_cases e : j = i <;> by_cases b : M.mem j n <;> simp [v, e, b]
  obtain_dep ⟨ψ, hc, read⟩ := ssat_standard_l (kp_pair_l (ZF.modelsKP z)) z names.2.1 names.2.2 nr v closed
  obtain_dep ⟨E, H, _, hE, hH, _, _, _, _⟩ := smdl_table_l (kp_pair_l (ZF.modelsKP z)) z source.1 names
  have decode := read source.1 (smem_ext_l (kp_pair_l (ZF.modelsKP z)) source.1 source.2 tr z.1) hE hH
  let ρ : Env ((rt_model_l C hn)) k := ⟨p, fun _ => base⟩
  let φ : UnarySchema (k+1) := { code := closedₛ[pure_raise_closed_l ψ hc] pure_raise_m ψ }
  let ps := seq.function_l (kp_pair_l (ZF.modelsKP z)) K nn (fun j => (p j).property)
  have nω := num_mem_l z.1 hw nn
  obtain_dep ⟨g, gFill, gFun⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP z)) z (ω := ω) ps base.property
  refine ⟨φ, fun y => ?_⟩
  let η := (ρ.push base).push y
  let τ : Env L (k+2) := ⟨η.bound, η.free⟩
  obtain_dep ⟨h, update, hFun⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP z)) z gFun hi y.property
  have newest : (.newest : Term (k+2)).eval τ = y := rfl
  have previous : (.bound 1 : Term (k+2)).eval τ = base := rfl
  have eval (j : M.Domain) (hj : M.mem j ω) : M.PairMember (kp_pair_l (ZF.modelsKP z)) j ((v j).eval τ).val h := by
    by_cases e : j = i
    · simpa only [v, ite_eq_left e, newest] using
        (update.2 j y.val).mpr (Or.inl ⟨e, rfl⟩)
    · refine (update.2 j _).mpr (Or.inr ⟨e, (gFill.2 j _).mpr ⟨hj, ?_⟩⟩)
      by_cases inside : M.mem j n
      · let q := Classical.choose ((wt_num_members_l z.1 nn j).mp inside)
        have eq : (v j).eval τ = p q := by
          simp only [v, ite_eq_right e, dite_eq_left inside]
          exact rfl
        exact Or.inl ⟨inside, (seq.entries j _).mpr
          ⟨q, Classical.choose_spec ((wt_num_members_l z.1 nn j).mp inside), (congrArg Subtype.val eq).symm⟩⟩
      · exact Or.inr ⟨inside, by
          simp only [v, ite_eq_right e, dite_eq_right inside, previous]⟩
  refine (UnarySchema.read_open (pure_raise_m ψ) (pure_raise_closed_l ψ hc) _ y).trans
    ((smem_formula_l (kp_pair_l (ZF.modelsKP z)) source hn _ η).trans ?_)
  change Formula.satisfies τ (pure_raise_m ψ) ↔ _
  exact (pure_raise_sat_l ψ τ).trans ((decode τ h ((hE h).mpr hFun) eval).symm.trans
    ((satisfies_decode_l (kp_pair_l (ZF.modelsKP z)) z.1 source.1 names hE).symm.trans
      (ssk_wit_decode_l (kp_pair_l (ZF.modelsKP z)) z.1 nω ps gFill update).symm))

/-- 在标准 ω 的背景中，内部平坦项只有标准的有限实参数和标准根行。 -/
theoremₛ sharp_definable_of_flat_l (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP z)) c C R) (tr : M.TransitiveSet C) (base : ((rt_model_l C hn)).Domain)
    (empty : ∀ y, ¬ M.mem y base.val) (flat : Et_flat_d (kp_pair_l (ZF.modelsKP z)) ω c C base.val B A T S D f)
    (x : ((rt_model_l C hn)).Domain) {t : M.Domain} (entry : M.PairMember (kp_pair_l (ZF.modelsKP z)) t x.val f) :
    SharpDefinableFrom_d (fun y : ((rt_model_l C hn)).Domain => M.mem y.val B) x := by
  obtain_dep ⟨tD, a, i, l, s, label, ts, value⟩ := (flat.values t x.val).mp entry
  obtain_dep ⟨l', lT, s', sS, ts'⟩ := (flat.domain t).mp tD
  obtain ⟨hl, hs⟩ := (kp_pair_l (ZF.modelsKP z)).injective ts ts'
  subst l'
  subst s'
  obtain_dep ⟨a', aA, i', iω, label'⟩ := (flat.labels l).mp lT
  obtain ⟨ha, hi⟩ := (kp_pair_l (ZF.modelsKP z)).injective label label'
  subst a'
  subst i'
  obtain_dep ⟨n, nω, sB⟩ := (flat.params s).mp sS
  obtain_dep ⟨k, nn⟩ := standard n nω
  obtain_dep ⟨m, P, r, form⟩ := (flat.codes a).mp aA
  obtain_dep ⟨l₀, nr⟩ := standard r (hw.transitive (ZF.modelsKP z) m form.2.1.1 r form.2.2)
  obtain_dep ⟨q, seq₀, seed⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP z)) (ZF.modelsKP z) nn sB
  let p : Fin k → ((rt_model_l C hn)).Domain := fun j => ⟨q j, flat.subset _ (seed j)⟩
  let ρ : Env ((rt_model_l C hn)) k := ⟨p, fun _ => base⟩
  rcases value with good | ⟨_, eq⟩
  · obtain_dep ⟨φ, read⟩ := sharp_read_witness_l z hw source tr base form iω nn nr p seq₀
    obtain_dep ⟨ψ, erase⟩ := sharp_bind_point_l φ sharp_empty_schema_m ρ base
      (sharp_empty_schema_l z.1 tr hn base empty ⟨Fin.elim0, ρ.free⟩)
    refine ⟨k, p, ψ, seed, fun y => (sharp_schema_env_l ψ (ρ := ⟨p, fun _ => x⟩) (η := ρ) rfl y).trans
      ((erase y).trans ((read y).trans ⟨?_, ?_⟩))⟩
    · exact fun hy => Subtype.ext (good.2.2 y.val y.property hy)
    · exact fun e => e.symm ▸ good.2.1
  · have same : x = base := Subtype.ext eq
    refine ⟨0, Fin.elim0, sharp_empty_schema_m, (fun j => Fin.elim0 j), fun y => ?_⟩
    exact (sharp_empty_schema_l z.1 tr hn base empty _ y).trans
      ⟨fun h => h.trans same.symm, fun h => h.trans same⟩

end YesMetaZFC.SetTheory.InnerModel
