import YesMetaZFC.Model.SetTheory.ReducedPower.SourceProjection
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasure
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasurePush
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceComposition

/-! # 同一坐标投影的正规性

沿原坐标双射复合回归函数。扩张子正规性给出追加坐标 β 的实际分量，
该分量的第二坐标在 β 的主分量上恒定。协调律把原纤维送回单坐标测度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对原扩张子的临界点分量，推前正规性来自同一原测度图的协调律。 -/
theoremₛ js_phalanx_project_normal_l {ω K P R κ L F n z a D V f U : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K P R) (loc : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω P R κ L F)
    (powers : ∀ m B, M.mem m ω → M.mem B P → Ep_space_d κ m B → ∃ S, M.mem S P ∧ Source_d P B S)
    (hn : M.mem n ω) (hz : M.mem z n) (fa : Fn0_d n L a) (az : Rd_entry_d z κ a)
    (space : Ep_space_d κ n D) (haV : Rd_entry_d a V F) (hf : M.mem f P) (coord : Ep_coord_d κ D z f)
    (hκ : M.mem κ P) (hU : M.mem U P) (push : Ed_push_d D κ V f U) :
    Nm_normal_d (M := rt_model_l P ⟨⟨κ, hκ⟩⟩) ⟨κ, hκ⟩ ⟨U, hU⟩ := by
  let nx : Nonempty {x // M.mem x P} := ⟨⟨κ, hκ⟩⟩
  let N := rt_model_l P nx
  let ht := owner.transitive
  let κ' : N.Domain := ⟨κ, hκ⟩
  let algebra := owner.algebra_l (ZF.modelsKP Z)
  obtain_dep ⟨c, code⟩ := owner.code
  have hD := owner.space_mem_l Z hn space
  let source := owner.read_source_l Z
  have family := loc.measures_l Z owner.omega source owner.code owner.theory powers
  have coherent := loc.coherent_l Z source owner.code
  have normal := loc.normal_l Z source owner.code
  intro A r hA hr regressive
  have rr := (rt_fn_l ht nx Z.1 κ' κ' r).mp hr
  obtain_dep ⟨A₀, hA₀, ap⟩ := sc_pull_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega ht code owner.theory hD hf A.property
  have Aκ := ((push A.val).mp hA).1
  have aV := (push.member_l Z.1 Aκ ap).mp hA
  obtain_dep ⟨g, hg, compose⟩ := sc_compose_l Z owner.omega ht code owner.theory hD hκ hf r.property
    coord.1 (rr.mono_target_l (ht κ hκ))
  have comp := compose.retarget_l rr
  obtain_dep ⟨m, b, W, β, H, hm, succ, fb, ab, bβ, βκ, hbW, hHW, point⟩ :=
    normal n a V D g z κ A₀ hn fa haV space hg.1 comp.1 az aV (fun s hs x y sx zy => by
      obtain_dep ⟨sD, y', yA, sf⟩ := (ap s).mp hs
      have yEq := (fn0_function_l (ZF.modelsKP Z) ((space s).mp sD)).1.2 z y' y ((coord.2 s y').mp sf).2 zy
      subst y'
      let y' : N.Domain := ⟨y, ht A.val A.property y yA⟩
      let x' : N.Domain := ⟨x, ht κ hκ x (comp.1.bound_l sx).2⟩
      exact regressive y' x' yA ((rt_entry_l ht nx Z.1 y' x' r).mpr ((comp.value_l coord.1 rr sf).mp sx)))
  have βL := (fb.bound_l bβ).2
  have hβ := ht κ hκ β βκ
  let β' : N.Domain := ⟨β, hβ⟩
  let η : Env M 2 := ⟨Fin.cases β (fun _ => r.val), fun _ => κ⟩
  let ψ : UnarySchema 2 := { code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2) }
  have read x : ψ.denote η x ↔ Rd_entry_d x β r.val := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨A₁, hA₁, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega ht code owner.theory ψ
    (by simp only [schema_read, ψ]; exact rd_entry0_delta_l ..) η (Fin.cases hβ (fun _ => r.property)) A.property
  have fiber x : M.mem x A₁ ↔ M.mem x A.val ∧ Rd_entry_d x β r.val :=
    (spec x).trans (and_congr_right fun _ => read x)
  obtain_dep ⟨C, hC, cp⟩ := sc_pull_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega ht code owner.theory hD hf hA₁
  obtain_dep ⟨E, hE, es⟩ := owner.space_l Z hm
  have uw := family.at_l Z.1 hbW fb es
  obtain_dep ⟨q, fq0, qspec⟩ := fn0_identity_l (ZF.modelsKP Z) n
  have fq := fq0.mono_target_l (fun i hi => (succ i).mpr (Or.inl hi))
  have first {B d e : M.Domain} (fd : Fn0_d n B d) (sub : M.MemberSubset d e) : Cp0_d n m B q e d := by
    refine ⟨fd, fun i hi => ?_⟩
    obtain_dep ⟨x, hx, value⟩ := fd.2.1 i hi
    have extend : Rd_entry_d i x e := value.elim fun s hs => ⟨s, hs.1, sub s hs.2⟩
    exact ⟨i, (succ i).mpr (Or.inl hi), x, hx, (qspec i i).mpr ⟨hi, rfl⟩, extend, value⟩
  obtain_dep ⟨C', pullC, lawC⟩ := coherent n m q b a V W C hn hm hC fq fb
    (first fa ab) hbW haV (fun s hs => (space s).mp ((cp s).mp hs).1)
  obtain_dep ⟨p, hp, _, projection⟩ := owner.projection_l Z hn hm fq space es
  obtain_dep ⟨C₀, hC₀, pull₀⟩ := sc_pull_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega ht code owner.theory hE hp hC
  have same : C₀ = C' := Z.1.eq_of_same_members C₀ C' fun s => (pull₀ s).trans
    ((and_congr_right fun hs => exists_congr fun t => and_congr_right fun _ =>
      (projection s t).trans (and_iff_right hs)).trans
      ((and_congr (es s) Iff.rfl).trans (pullC s).symm))
  obtainₛ aβ, faβ, aβval := ⟪n ↦ β⟫ using (kp_pair_l (ZF.modelsKP Z)) via βL
  have fβ := fn0_of_function_l (ZF.modelsKP Z) faβ
  obtain_dep ⟨Vβ, rowβ⟩ := family.total n aβ hn fβ
  obtain_dep ⟨_, _, _, hF, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  have aβP := (rd_entry_transitive_l ht hF rowβ).1
  obtain_dep ⟨J, hJ, jpair⟩ := algebra.pair aβ aβ aβP aβP
  have jsingle s : M.mem s J ↔ s = aβ := (jpair s).trans ⟨fun h => h.elim id id, Or.inl⟩
  have smallβ : Fn0_d n κ aβ := fβ.retarget_l (fun i x edge => ((aβval i x).mp edge).2.symm ▸ βκ)
  have jV := (loc.principal_l Z owner hn smallβ rowβ hJ).mpr
    ⟨fun s hs => ((jsingle s).mp hs).symm ▸ smallβ, (jsingle aβ).mpr rfl⟩
  obtainₛ t, ft, tval := ⟪n ↦ n⟫ using (kp_pair_l (ZF.modelsKP Z)) via succ.predecessor_mem
  have ft' := fn0_of_function_l (ZF.modelsKP Z) ft
  have last : Cp0_d n m L t b aβ := ⟨fβ, fun i hi =>
    ⟨n, succ.predecessor_mem, β, βL, (tval i n).mpr ⟨hi, rfl⟩, bβ, (aβval i β).mpr ⟨hi, rfl⟩⟩⟩
  obtain_dep ⟨J', pullJ, lawJ⟩ := coherent n m t b aβ Vβ W J hn hm hJ ft' fb last hbW rowβ
    (fun s hs => ((jsingle s).mp hs).symm ▸ smallβ)
  obtain_dep ⟨B, hBW, bh, bj⟩ := uw.base.meet H J' hHW (lawJ.mpr jV)
  have cV : M.mem C V := lawC.mp (uw.upward B C' hBW (same ▸ hC₀)
    (fun s hs => (es s).mpr ((pullC s).mp hs).1) (fun s hs => by
      have sf := (es s).mp (uw.base.bounds B hBW s hs)
      obtain_dep ⟨a', ha', sa', x, _, gx, sx⟩ := point s (bh s hs)
      obtain_dep ⟨_, aβ', hβ', cpt⟩ := (pullJ s).mp (bj s hs)
      have sameβ := (jsingle aβ').mp hβ'
      subst aβ'
      have sβ := (cpt.value_l ft' sf ((tval z n).mpr ⟨hz, rfl⟩)).mp ((aβval z β).mpr ⟨hz, rfl⟩)
      have xβ := (fn0_function_l (ZF.modelsKP Z) sf).1.2 n x β sx sβ
      obtain_dep ⟨hd, y, hy, fy⟩ := (ap a').mp ha'
      have ry := (comp.value_l coord.1 rr fy).mp (xβ ▸ gx)
      have aC := (cp a').mpr ⟨hd, y, (fiber y).mpr ⟨hy, ry⟩, fy⟩
      exact (pullC s).mpr ⟨sf, a', aC, first ((space a').mp hd) sa'⟩))
  exact ⟨β', ⟨A₁, hA₁⟩, βκ, (push.member_l Z.1 (fun x hx => Aκ x ((fiber x).mp hx).1) cp).mpr cV,
    fun x => (fiber x.val).trans (and_congr_right fun _ => (rt_entry_l ht nx Z.1 x β' r).symm)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
