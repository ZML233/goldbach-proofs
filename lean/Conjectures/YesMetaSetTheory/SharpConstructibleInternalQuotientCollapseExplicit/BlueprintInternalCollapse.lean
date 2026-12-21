import Conjectures.YesMetaSetTheory.SharpJensenSkolemWitnesses.BlueprintLocalTruth
import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.QuotientRelation
import YesMetaZFC.Model.SetTheory.ProjectCorrespondence
import YesMetaZFC.SetTheory.Collapse.RelationBounded
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 实际 EM 商及其传递坍塌 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- 两侧均覆盖的项行读法给出一个实际等价类商。成员秩只需先在
    项行关系上成立。保留从代表元逐边读取商关系的证书。 -/
theoremₛ Bl_model_m.internal_collapse_relation_l
    {Γ : Type u} {atom : Bool → Γ → Γ → Prop} (Q : Bl_model_m atom)
    (ext : Extensional Q.model) {F E R : M.Domain}
    (row : {a // M.mem a F} → Γ → Prop)
    (decode : ∀ a, ∃ s, row a s) (encode : ∀ s, ∃ a, row a s)
    (eq_bound : ∀ a b, Rd_entry_d a b E → M.mem a F ∧ M.mem b F)
    (read_eq : ∀ {a b s t}, row a s → row b t →
      (Rd_entry_d a.val b.val E ↔ atom false s t))
    (read_mem : ∀ {a b s t}, row a s → row b t →
      (Rd_entry_d a.val b.val R ↔ atom true s t))
    (wf : Wf_rel_d F R) :
    ∃ q C S U f g, Qt_equiv_d F E ∧ Qt_map_d F E q C ∧ Qt_relation_d R q S ∧
      Wc_iso_d C S U f ∧ Fn0_d F U g ∧
      (∀ a x, Rd_entry_d a x g ↔ ∃ b, Rd_entry_d a b q ∧ Rd_entry_d b x f) ∧
      ∃ nu : Nonempty {x // M.mem x U},
      ∃ j : Q.model.Domain → (rt_model_l U nu).Domain,
        (Function.Injective j ∧ Function.Surjective j) ∧
        (∀ x y, Q.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y)) ∧
        ∀ a s, row a s → Rd_entry_d a.val (j (Q.term s)).val g := by
  classical
  let chart (a : {a // M.mem a F}) (x : Q.model.Domain) :=
    ∃ s, row a s ∧ Q.term s = x
  have total (a : {a // M.mem a F}) : ∃ x, chart a x := by
    obtain ⟨s, hs⟩ := decode a
    exact ⟨Q.term s, s, hs, rfl⟩
  have onto (x : Q.model.Domain) : ∃ a, chart a x := by
    obtain ⟨s, rfl⟩ := Q.onto x
    exact (encode s).imp fun a ha => ⟨s, ha, rfl⟩
  have eq_iff {a b : {a // M.mem a F}} {x y} (ha : chart a x) (hb : chart b y) :
      Rd_entry_d a.val b.val E ↔ x = y := by
    obtain ⟨s, hs, rfl⟩ := ha
    obtain ⟨t, ht, rfl⟩ := hb
    exact (read_eq hs ht).trans (Q.eq_iff s t).symm
  have mem_iff {a b : {a // M.mem a F}} {x y} (ha : chart a x) (hb : chart b y) :
      Rd_entry_d a.val b.val R ↔ Q.model.mem x y := by
    obtain ⟨s, hs, rfl⟩ := ha
    obtain ⟨t, ht, rfl⟩ := hb
    exact (read_mem hs ht).trans (Q.mem_iff s t).symm
  have equiv : Qt_equiv_d F E := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨x, hx⟩ := total ⟨a, ha⟩
      exact (eq_iff hx hx).mpr rfl
    · intro a b ab
      obtain ⟨ha, hb⟩ := eq_bound a b ab
      obtain ⟨x, hx⟩ := total ⟨a, ha⟩
      obtain ⟨y, hy⟩ := total ⟨b, hb⟩
      exact (eq_iff hy hx).mpr ((eq_iff hx hy).mp ab).symm
    · intro a b c ab bc
      obtain ⟨ha, hb⟩ := eq_bound a b ab
      have hc := (eq_bound b c bc).2
      obtain ⟨x, hx⟩ := total ⟨a, ha⟩
      obtain ⟨y, hy⟩ := total ⟨b, hb⟩
      obtain ⟨z, hz⟩ := total ⟨c, hc⟩
      exact (eq_iff hx hz).mpr (((eq_iff hx hy).mp ab).trans ((eq_iff hy hz).mp bc))
  obtain_dep ⟨q, C, quot⟩ := qt_map_exists_l Z F E
  obtain_dep ⟨S, rel⟩ := qt_relation_exists_l Z (R := R) quot.function
  have edges a b c d (ac : Rd_entry_d a c q) (bd : Rd_entry_d b d q) :
      Rd_entry_d c d S ↔ Rd_entry_d a b R := by
    constructor
    · intro cd
      obtain_dep ⟨a', b', a'c, b'd, a'b'⟩ := (rel.entries c d).mp cd
      obtain ⟨x, hx⟩ := total ⟨a, (quot.function.bound_l ac).1⟩
      obtain ⟨y, hy⟩ := total ⟨b, (quot.function.bound_l bd).1⟩
      obtain ⟨x', hx'⟩ := total ⟨a', (quot.function.bound_l a'c).1⟩
      obtain ⟨y', hy'⟩ := total ⟨b', (quot.function.bound_l b'd).1⟩
      have ex := (eq_iff hx hx').mp ((quot.kernel_l Z.1 equiv ac a'c).mp rfl)
      have ey := (eq_iff hy hy').mp ((quot.kernel_l Z.1 equiv bd b'd).mp rfl)
      exact (mem_iff hx hy).mpr (ex.symm ▸ ey.symm ▸ (mem_iff hx' hy').mp a'b')
    · intro ab
      exact (rel.entries c d).mpr ⟨a, b, ac, bd, ab⟩
  have quotWf := (wf_quotient_l Z quot.function (fun c hc => (quot.range c).mp hc) edges).mpr wf
  obtain ⟨x⟩ := Q.model.nonempty
  obtain ⟨a, ax⟩ := onto x
  obtain_dep ⟨c, hc, ac⟩ := quot.function.2.1 a.val a.property
  let N : Structure.{u} := ⟨{c // M.mem c C}, ⟨⟨c, hc⟩⟩, fun a b => Rd_entry_d a.val b.val S⟩
  let J (x : Q.model.Domain) (c : N.Domain) :=
    ∃ a : {a // M.mem a F}, chart a x ∧ Rd_entry_d a.val c.val q
  have left (x : Q.model.Domain) : ∃ c, J x c := by
    obtain ⟨a, ax⟩ := onto x
    obtain_dep ⟨c, hc, ac⟩ := quot.function.2.1 a.val a.property
    exact ⟨⟨c, hc⟩, a, ax, ac⟩
  have right (c : N.Domain) : ∃ x, J x c := by
    obtain_dep ⟨a, ac⟩ := (quot.range c.val).mp c.property
    let a₀ : {a // M.mem a F} := ⟨a, (quot.function.bound_l ac).1⟩
    exact (total a₀).imp fun x ax => ⟨a₀, ax, ac⟩
  have single {x : Q.model.Domain} {c d : N.Domain} (xc : J x c) (xd : J x d) : c = d := by
    obtain ⟨a, ax, ac⟩ := xc
    obtain ⟨b, bx, bd⟩ := xd
    exact Subtype.ext ((quot.kernel_l Z.1 equiv ac bd).mpr ((eq_iff ax bx).mpr rfl))
  have mem {x y : Q.model.Domain} {c d : N.Domain} (xc : J x c) (yd : J y d) :
      Q.model.mem x y ↔ N.mem c d := by
    obtain ⟨a, ax, ac⟩ := xc
    obtain ⟨b, by₀, bd⟩ := yd
    exact (mem_iff ax by₀).symm.trans (edges a.val b.val c.val d.val ac bd).symm
  have extN := pc_extensional_l J left right (fun {_ _ _ _} => mem) (fun {_ _ _} => single) ext
  have extS : Wc_ext_d C S := by
    intro c hc d hd same
    exact congrArg Subtype.val (extN.eq_of_same_members (⟨c, hc⟩ : N.Domain) ⟨d, hd⟩
      (fun e => same e.val e.property))
  obtain_dep ⟨U, f, iso⟩ := wc_iso_exists_l (ZF.modelsKP Z) (ZF.separates_l Z) quotWf extS
  obtainₛ g, gf, gr := ⟪f ∘ q⟫ via (fn0_function_l (ZF.modelsKP Z) quot.function), (fn0_function_l (ZF.modelsKP Z) iso.function)
  have graph a x : Rd_entry_d a x g ↔ ∃ c, Rd_entry_d a c q ∧ Rd_entry_d c x f :=
    (gr a x).trans ⟨fun ⟨_, c, ac, cx⟩ => ⟨c, ac, cx⟩,
      fun ⟨c, ac, cx⟩ => ⟨(quot.function.bound_l ac).1, c, ac, cx⟩⟩
  obtain_dep ⟨u, hu, _⟩ := iso.function.2.1 c hc
  let nu : Nonempty {x // M.mem x U} := ⟨⟨u, hu⟩⟩
  let target := rt_model_l U nu
  have values (c : N.Domain) : ∃ u : target.Domain, Rd_entry_d c.val u.val f :=
    (iso.function.2.1 c.val c.property).elim fun u h => ⟨⟨u, h.1⟩, h.2⟩
  let k (c : N.Domain) := Classical.choose (values c)
  have reads (c : N.Domain) := Classical.choose_spec (values c)
  let j (x : Q.model.Domain) := k (Classical.choose (left x))
  have corr (x : Q.model.Domain) := Classical.choose_spec (left x)
  have compare (x y : Q.model.Domain) :
      Q.model.mem x y ↔ target.mem (j x) (j y) :=
    (mem (corr x) (corr y)).trans
      (iso.member _ (Classical.choose (left x)).property _ (Classical.choose (left y)).property
        _ (j x).property _ (j y).property (reads _) (reads _))
  refine ⟨q, C, S, U, f, g, equiv, quot, rel, iso, fn0_of_function_l (ZF.modelsKP Z) gf,
    graph, nu, j, ⟨?_, ?_⟩, compare, ?_⟩
  · intro x y same
    exact ext.eq_of_same_members x y fun z =>
      (compare z x).trans (same.symm ▸ (compare z y).symm)
  · intro u
    obtain_dep ⟨c, hc, cu⟩ := iso.onto u.val u.property
    let d : N.Domain := ⟨c, hc⟩
    obtain ⟨x, xd⟩ := right d
    have h : Classical.choose (left x) = d := single (corr x) xd
    have entry : Rd_entry_d c (j x).val f :=
      Eq.mp (congrArg (fun a => Rd_entry_d a (j x).val f) (congrArg Subtype.val h)) (reads _)
    exact ⟨x, Subtype.ext ((fn0_function_l (ZF.modelsKP Z) iso.function).1.2 c _ _ entry cu)⟩
  · intro a s hs
    obtain_dep ⟨c, hc, ac⟩ := quot.function.2.1 a.val a.property
    let d : N.Domain := ⟨c, hc⟩
    have sd : J (Q.term s) d := ⟨a, ⟨s, hs, rfl⟩, ac⟩
    have h : Classical.choose (left (Q.term s)) = d := single (corr _) sd
    have entry : Rd_entry_d c (j (Q.term s)).val f :=
      Eq.mp (congrArg (fun a => Rd_entry_d a (j (Q.term s)).val f) (congrArg Subtype.val h)) (reads _)
    exact (graph _ _).mpr ⟨c, ac, entry⟩

include Z in
/-- 两侧均覆盖的项行读法给出一个实际等价类商。成员秩只需先在
    项行关系上成立。商的 Mostowski 图仍读取同一个宿主蓝图商。 -/
theoremₛ Bl_model_m.internal_collapse_l
    {Γ : Type u} {atom : Bool → Γ → Γ → Prop} (Q : Bl_model_m atom)
    (ext : Extensional Q.model) {F E R : M.Domain}
    (row : {a // M.mem a F} → Γ → Prop)
    (decode : ∀ a, ∃ s, row a s) (encode : ∀ s, ∃ a, row a s)
    (eq_bound : ∀ a b, Rd_entry_d a b E → M.mem a F ∧ M.mem b F)
    (read_eq : ∀ {a b s t}, row a s → row b t →
      (Rd_entry_d a.val b.val E ↔ atom false s t))
    (read_mem : ∀ {a b s t}, row a s → row b t →
      (Rd_entry_d a.val b.val R ↔ atom true s t))
    (wf : Wf_rel_d F R) :
    ∃ q C S U f g, Qt_map_d F E q C ∧ Wc_iso_d C S U f ∧ Fn0_d F U g ∧
      (∀ a x, Rd_entry_d a x g ↔ ∃ b, Rd_entry_d a b q ∧ Rd_entry_d b x f) ∧
      ∃ nu : Nonempty {x // M.mem x U},
      ∃ j : Q.model.Domain → (rt_model_l U nu).Domain,
        (Function.Injective j ∧ Function.Surjective j) ∧
        (∀ x y, Q.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y)) ∧
        ∀ a s, row a s → Rd_entry_d a.val (j (Q.term s)).val g := by
  obtain_dep ⟨q, C, S, U, f, g, _, quot, _, iso, fn, graph, rest⟩ :=
    Q.internal_collapse_relation_l Z ext row decode encode eq_bound read_eq read_mem wf
  exact ⟨q, C, S, U, f, g, quot, iso, fn, graph, rest⟩

end YesMetaZFC.SetTheory.Internal
