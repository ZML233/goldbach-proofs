import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Projection

/-! # 弱迭代分支的规范关系嵌入 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)


/-- 分支商投影的去标号图是原分量到商的关系嵌入。 -/
theoremₛ it_branch_limit_leg_l {α Cb L Q G A p H R q C S i c X W}
    (family : Fn0_d α W Q) (system : It_system_d Cb L Q G A p H R)
    (limit : Di_limit_d A p H R q C S) (hi : M.mem i Cb) (ic : Rd_entry_d i c Q)
    {V : M.Domain} (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X V) :
    ∃ f, It_project_d q i f ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X C ∧
      ∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f →
        (Rd_entry_d x y V ↔ Rd_entry_d u v S) := by
  have tagged {a x : M.Domain} (pair : KPair_d M a i x) (hx : M.mem x X) : M.mem a A :=
    (system.tags.nodes a).mpr ⟨i, x, hi, pair, c, X, V, ic, model.1, hx⟩
  have inSource {a x : M.Domain} (pair : KPair_d M a i x) (ha : M.mem a A) : M.mem x X :=
    (ep_at_read_l family ic model.1).mp (system.tags.at_l ha pair)
  obtainₛ f, fn, read := ⟪x ∈ X ↦ u ∈ C | ∃ a, KPair_d(a, i, x) ∧ Rd_entry_d(a, u, q)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x hx
    obtain ⟨a, pair⟩ := ((kp_pair_l (ZF.modelsKP Z))).total i x
    obtain ⟨u, _, au⟩ := limit.projection.2.1 a (tagged pair hx)
    exact ⟨u, a, pair, au⟩
  case unique =>
    rintro x _ u v ⟨a, pair, au⟩ ⟨b, pair', bv⟩
    have eq := ((kp_pair_l (ZF.modelsKP Z))).unique pair pair'
    exact (fn0_function_l (ZF.modelsKP Z) limit.projection).1.2 b u v (eq ▸ au) bv
  case bound =>
    rintro _ _ _ ⟨a, _, au⟩
    exact (limit.projection.bound_l au).2
  have project : It_project_d q i f := by
    refine ⟨fn.1.1, fun x u => (read x u).trans ⟨And.right, ?_⟩⟩
    rintro ⟨a, pair, au⟩
    exact ⟨inSource pair (limit.projection.bound_l au).1, a, pair, au⟩
  refine ⟨f, project, ⟨fn, ?_⟩, ?_⟩
  · intro x y u xu yu
    obtain ⟨a, ap, au⟩ := (project.2 x u).mp xu
    obtain ⟨b, bp, bu⟩ := (project.2 y u).mp yu
    have ai := (system.tags.index a i x ap).mpr (limit.projection.bound_l au).1
    have bi := (system.tags.index b i y bp).mpr (limit.projection.bound_l bu).1
    have eq := (system.system.eq_at_l ai bi).mp ((limit.kernel a b u u au bu).mp rfl)
    exact (kpair_injective_l M (eq ▸ ap) bp).2
  · intro x y u v xu yv
    obtain ⟨a, ap, au⟩ := (project.2 x u).mp xu
    obtain ⟨b, bp, bv⟩ := (project.2 y v).mp yv
    have ha := (limit.projection.bound_l au).1
    have hb := (limit.projection.bound_l bv).1
    have ai := (system.tags.index a i x ap).mpr ha
    have bi := (system.tags.index b i y bp).mpr hb
    have hrel : Rd_entry_d u v S ↔ Rd_entry_d x y V :=
      (limit.relation a b u v au bv).trans
        ((system.system.rel_at_l ai bi (system.system.identity a ha) (system.system.identity b hb)).trans
          ((system.tags.relation_l ap bp).trans
            ((and_iff_right ha).trans ((and_iff_right hb).trans (ep_rel_read_l family ic model.1)))))
    exact hrel.symm

/-- 所有枝腿由同一商投影收集。沿原树箭头继续走与直接取商给出同一个值。 -/
theoremₛ it_branch_rel_legs_l {α T Q G B L A p H R q C S}
    (diagram : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α T Q G) (inside : M.MemberSubset B α)
    (system : It_system_d B L Q G A p H R) (limit : Di_limit_d A p H R q C S) :
    ∃ P, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B P ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_project_d q i f) ∧
      (∀ i f c X V, Rd_entry_d i f P → Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X V →
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X C ∧
        ∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f →
          (Rd_entry_d x y V ↔ Rd_entry_d u v S)) ∧
      (∀ i j f u v x y z, It_map_d G i j f → Rd_entry_d i u P → Rd_entry_d j v P →
        Rd_entry_d x y f → Rd_entry_d y z v → Rd_entry_d x z u) ∧
      ∀ y, M.mem y C → ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f := by
  obtain ⟨W, family⟩ := it_model_family_l (ZF.modelsKP Z) diagram.model_function diagram.model_domain
  have leg i (hi : M.mem i B) : ∃ f, It_project_d q i f := by
    obtain ⟨c, ic⟩ := (diagram.model_domain i).mp (inside i hi)
    obtain ⟨X, V, model⟩ := diagram.models i c ic
    obtain ⟨f, project, _, _⟩ := it_branch_limit_leg_l Z family system limit hi ic model
    exact ⟨f, project⟩
  obtain ⟨P, fn, dom, read⟩ := it_projects_l Z leg
  refine ⟨P, fn, dom, read, ?_, ?_, ?_⟩
  · intro i f c X V hf ic model
    obtain ⟨g, project, injective, atomic⟩ :=
      it_branch_limit_leg_l Z family system limit ((read i f).mp hf).1 ic model
    exact project.unique_l Z.1 ((read i f).mp hf).2 ▸ ⟨injective, atomic⟩
  · intro i j f u v x y z hf hu hv xy yz
    obtain ⟨hi, projectI⟩ := (read i u).mp hu
    obtain ⟨hj, projectJ⟩ := (read j v).mp hv
    obtain ⟨b, bp, bz⟩ := (projectJ.2 y z).mp yz
    obtain ⟨c, ic⟩ := (diagram.model_domain i).mp (inside i hi)
    obtain ⟨d, jd⟩ := (diagram.model_domain j).mp (inside j hj)
    obtain ⟨X, V, mx⟩ := diagram.models i c ic
    obtain ⟨Y, U, my⟩ := diagram.models j d jd
    have injective := (diagram.relation i j f c X V d Y U hf ic jd mx my).1
    obtain ⟨a, ap⟩ := ((kp_pair_l (ZF.modelsKP Z))).total i x
    have ha := (system.tags.nodes a).mpr
      ⟨i, x, hi, ap, c, X, V, ic, mx.1, injective.1.input_mem_of_pairMember xy⟩
    have ab := (system.arrows a b i j x y ap bp).mpr
      ⟨ha, (limit.projection.bound_l bz).1, f, hf, xy⟩
    obtain ⟨w, _, aw⟩ := limit.projection.2.1 a ha
    have wz := Di_limit_d.commute_l system.system limit ab aw bz
    exact (projectI.2 x z).mpr ⟨a, ap, wz ▸ aw⟩
  · intro y hy
    obtain ⟨a, ay⟩ := (limit.range y).mp hy
    obtain ⟨i, x, hi, pair, _⟩ := (system.tags.nodes a).mp (limit.projection.bound_l ay).1
    obtain ⟨f, hf⟩ := (dom i).mp hi
    exact ⟨i, f, x, hf, (((read i f).mp hf).2.2 x y).mpr ⟨a, pair, ay⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
