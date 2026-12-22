import Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors.CofinalCollapse

/-! # 从序数截口到实际 Jensen 层的相容性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

section Micro
variable {U V : M.Domain}
  {nu : Nonempty {x // M.mem x U}} {nv : Nonempty {x // M.mem x V}}
variable (trU : M.TransitiveSet U) (trV : M.TransitiveSet V)
  (e : ((rt_model_l U nu)).Domain → ((rt_model_l V nv)).Domain) (ee : Pe_d e)

include trU trV ee

private theorem sharp_jensen_delta_image_l {n : Nat} {φ : Formula 1 n}
    (hc : φ.FreeClosed) (hd : φ.IsDelta0) (ρ : Env (rt_model_l U nu) n) :
    Formula.satisfies (image_env_l (M := (rt_model_l U nu)) (N := M) Subtype.val ρ) φ ↔
      Formula.satisfies (image_env_l (M := (rt_model_l V nv)) (N := M) Subtype.val (image_env_l e ρ)) φ :=
  (rt_model_delta_l trU nu hd ρ).symm.trans
    ((ee φ hc ρ).trans (rt_model_delta_l trV nv hd (image_env_l e ρ)))

include Z in
private theoremₛ sharp_jensen_pair_image_l {p x y : ((rt_model_l U nu)).Domain}
    (h : KPair_d M p.val x.val y.val) : KPair_d M (e p).val (e x).val (e y).val := by
  let ρ : Env (rt_model_l U nu) 3 := ⟨Fin.cases p (Fin.cases x (fun _ => y)), fun _ => p⟩
  let φ : Formula 1 3 := kpair0_m .newest (.bound 1) (.bound 2)
  have closed : φ.FreeClosed := kpair0_m_freeClosed _ _ _ rfl rfl rfl
  have delta : φ.IsDelta0 := kpair0_delta_l ..
  have src : Formula.satisfies (image_env_l (M := (rt_model_l U nu)) (N := M) Subtype.val ρ) φ :=
    (kpair0_sat_l Z.1 _ .newest (.bound 1) (.bound 2)).mpr h
  have dst := (sharp_jensen_delta_image_l trU trV e ee closed delta ρ).mp src
  exact (kpair0_sat_l Z.1 _ .newest (.bound 1) (.bound 2)).mp dst

include Z in
private theoremₛ sharp_jensen_micro_image_l (clU : Rd_closed_d U)
    {a R : M.Domain} (oa : M.IsOrdinal a) (D : ((rt_model_l U nu)).Domain) (h : Js_value_d a D.val R) :
    ∃ ha : M.mem a U, ∃ S, Js_value_d (e ⟨a, ha⟩).val (e D).val S := by
  obtain_dep ⟨p, state, pair⟩ := h
  let η := js_env_l a
  obtain_dep ⟨T, hT, ttr, hp, matrix⟩ := js_state_in_l (ZF.models_kpi_l Z) clU trU η oa state pair D.property
  obtain_dep ⟨A, _, cert, haA, _⟩ := (rc_matrix_sat_l Z.1 rw_op_s η a p T).mp matrix
  have ha := trU T hT a (cert.trans A cert.domain a haA)
  let aU : ((rt_model_l U nu)).Domain := ⟨a, ha⟩
  let pU : ((rt_model_l U nu)).Domain := ⟨p, trU T hT p hp⟩
  let rU : ((rt_model_l U nu)).Domain := ⟨R, trU T hT R (po_pair_bound_l ttr hp pair).2⟩
  let tU : ((rt_model_l U nu)).Domain := ⟨T, hT⟩
  let ρ : Env (rt_model_l U nu) 3 := ⟨Fin.cases aU (Fin.cases pU (fun _ => tU)), fun _ => aU⟩
  let φ : Formula 1 3 := js_wit_m .newest (.bound 1) (.bound 2)
  have closed : φ.FreeClosed := js_wit_m_freeClosed _ _ _ rfl rfl rfl
  have delta : φ.IsDelta0 := js_wit_delta_l ..
  have src : Formula.satisfies (image_env_l (M := (rt_model_l U nu)) (N := M) Subtype.val ρ) φ :=
    (js_wit_sat_l η _ .newest (.bound 1) (.bound 2)).mpr matrix
  have dst := (sharp_jensen_delta_image_l trU trV e ee closed delta ρ).mp src
  let θ := js_env_l (e aU).val
  have matrix' : (rc_value_s rw_op_s).matrix.toUnarySchema.denote
      ((θ.push (e aU).val).push (e pU).val) (e tU).val :=
    (js_wit_sat_l θ _ .newest (.bound 1) (.bound 2)).mp dst
  have state' : Js_state_d (e aU).val (e pU).val :=
    (js_state_env_l θ _ _).mp ((S1_binary.sat_l _ θ _ _).mpr ⟨(e tU).val, matrix'⟩)
  exact ⟨ha, (e rU).val, (e pU).val, state',
    sharp_jensen_pair_image_l Z trU trV e ee (p := pU) (x := D) (y := rU) pair⟩

include Z in
private theoremₛ sharp_jensen_rud_fixed_l (k : Rd_sym) (a b c x : ((rt_model_l U nu)).Domain)
    (ha : (e a).val = a.val) (hb : (e b).val = b.val) (hc : (e c).val = c.val)
    (h : Rd_fun_d k a.val b.val c.val x.val) : (e x).val = x.val := by
  let ρ : Env (rt_model_l U nu) 4 := ⟨Fin.cases a (Fin.cases b (Fin.cases c (fun _ => x))), fun _ => a⟩
  let φ := rd_graph_m k (.newest : Term 4) (.bound 1) (.bound 2) (.bound 3)
  have closed : φ.FreeClosed := rd_graph_closed_l k _ _ _ _ rfl rfl rfl rfl
  have delta : φ.IsDelta0 := rd_graph_delta_l ..
  have src : Formula.satisfies (image_env_l (M := (rt_model_l U nu)) (N := M) Subtype.val ρ) φ :=
    (rd_graph_sat_l (ZF.modelsKP Z) _ k .newest (.bound 1) (.bound 2) (.bound 3)).mpr h
  have dst := (sharp_jensen_delta_image_l trU trV e ee closed delta ρ).mp src
  have value : Rd_fun_d k (e a).val (e b).val (e c).val (e x).val :=
    (rd_graph_sat_l (ZF.modelsKP Z) _ k .newest (.bound 1) (.bound 2) (.bound 3)).mp dst
  rw [ha, hb, hc] at value
  exact rd_fun_unique_l Z.1 value h

include Z in
/-- 传递载体间的初等嵌入固定一个序数截口时，逐点固定其微层索引落在截口内的可见微层。
    后继步同时使用微层载体的唯一性和有限 rud 运算的绝对性。 -/
theoremₛ sharp_jensen_fixed_micro_l (wf : WellFounded M.mem) (clU : Rd_closed_d U)
    {d : M.Domain} (td : M.TransitiveSet d)
    (fixed : ∀ a : ((rt_model_l U nu)).Domain, M.mem a.val d → (e a).val = a.val) :
    ∀ {a D R : M.Domain}, M.mem a d → M.IsOrdinal a → Js_value_d a D R →
      M.mem D U → ∀ x : ((rt_model_l U nu)).Domain, M.mem x.val D → (e x).val = x.val := by
  intro a
  induction a using wf.induction with
  | h a ih =>
    intro D R ad oa hD dU x hx
    rcases js_ordinal_cases_l Z.1 oa with empty | ⟨b, ba, succ⟩ | lim
    · exact (((js_zero_l (ZF.models_kpi_l Z) empty hD).1 x.val) hx).elim
    · have ob := oa.mem ba
      have bd := td a ad b ba
      obtain_dep ⟨B, S, hB⟩ := js_value_exists_l (ZF.models_kpi_l Z) b
      have bU := trU D dU B (js_value_mem_l (ZF.models_kpi_l Z) oa ba hB hD)
      let w : ((rt_model_l U nu)).Domain := ⟨B, bU⟩
      obtain_dep ⟨hb, S', hB'⟩ := sharp_jensen_micro_image_l Z trU trV e ee clU ob w hB
      have fixedB : (e w).val = B := by
        have idb : (e ⟨b, hb⟩).val = b := fixed ⟨b, hb⟩ bd
        rw [idb] at hB'
        exact (js_value_unique_l (ZF.models_kpi_l Z) hB' hB).1
      have old (y : ((rt_model_l U nu)).Domain) (hy : M.mem y.val B) : (e y).val = y.val :=
        ih b ba bd ob hB bU y hy
      have well := (js_coherence_l (ZF.models_kpi_l Z) ob hB).2.1
      obtain_dep ⟨A, adjoining, step⟩ :=
        (rw_successor_correct_l (ZF.modelsKP Z) well (js_successor_l (ZF.models_kpi_l Z) ob succ hB hD)).1
      have fixedA (y : ((rt_model_l U nu)).Domain) (hy : M.mem y.val A) : (e y).val = y.val := by
        rcases (adjoining y.val).mp hy with inB | equal
        · exact old y inB
        · have eq : y = w := Subtype.ext (Z.1.eq_of_same_members y.val B equal)
          rw [eq]
          exact fixedB
      have lift (y : M.Domain) (hy : M.mem y A) : M.mem y U :=
        ((adjoining y).mp hy).elim (trU B bU y)
          (fun eq => (Z.1.eq_of_same_members y B eq).symm ▸ bU)
      rcases (step x.val).mp hx with hxA | ⟨k, s, t, v, hs, ht, hv, h⟩
      · exact fixedA x hxA
      · let sU : ((rt_model_l U nu)).Domain := ⟨s, lift s hs⟩
        let tU : ((rt_model_l U nu)).Domain := ⟨t, lift t ht⟩
        let vU : ((rt_model_l U nu)).Domain := ⟨v, lift v hv⟩
        exact sharp_jensen_rud_fixed_l Z trU trV e ee k sU tU vU x
          (fixedA sU hs) (fixedA tU ht) (fixedA vU hv) h
    · obtain_dep ⟨b, ba, B, S, hB, hxB⟩ := (js_limit_l (ZF.models_kpi_l Z) lim hD x.val).mp hx
      have bU := trU D dU B (js_value_mem_l (ZF.models_kpi_l Z) oa ba hB hD)
      exact ih b ba (td a ad b ba) (oa.mem ba) hB bU x hxB

include Z in
/-- 较短 Jensen 层的每个元素都由某个可见微层覆盖。只需固定该层中的实际序数。 -/
theoremₛ sharp_jensen_fixed_of_ordinals_l (wf : WellFounded M.mem)
    {b : M.Domain} (hU : J_d b U)
    (fixed : ∀ a : ((rt_model_l U nu)).Domain, M.IsOrdinal a.val → (e a).val = a.val) :
    ∀ x : ((rt_model_l U nu)).Domain, (e x).val = x.val := by
  have clU := jh_value_closed_l (ZF.models_kpi_l Z) hU.1 hU.2
  intro x
  obtain_dep ⟨a, D, R, oa, hD, dU, hx⟩ :=
    js_rep_access_l (ZF.models_kpi_l Z) clU (jh_order_rep_l (ZF.models_kpi_l Z) hU.1 hU.2) x.val x.property
  obtain_dep ⟨d, od, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
  exact sharp_jensen_fixed_micro_l Z trU trV e ee wf clU od.transitive
    (fun a ha => fixed a (od.mem ha)) next.predecessor_mem oa hD dU x hx

end Micro

section Quotients
variable {ω B T α β Δ U V : M.Domain}
  (qA : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))
  (qB : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B β T Δ))
  {nu : Nonempty {x // M.mem x U}} {nv : Nonempty {x // M.mem x V}}
variable (cA : qA.model.Domain → ((rt_model_l U nu)).Domain) (cB : qB.model.Domain → ((rt_model_l V nv)).Domain)
  (sub : M.MemberSubset α β)

/-- 同一蓝图的初段改名在实际 Jensen 坍塌中就是集合包含。序数上的固定性来自
    长侧对短侧极限生成元的支撑回归。微层局部性将其推广到短侧的每个元素。 -/
theoremₛ sharp_em_jensen_prefix_inclusion_l (wf : WellFounded M.mem)
    (ordA : M.IsOrdinal α) {a b : M.Domain} (hU : J_d a U) (hV : J_d b V)
    (injA : Function.Injective cA) (ontoA : Function.Surjective cA)
    (ontoB : Function.Surjective cB)
    (memA : ∀ x y, qA.model.mem x y ↔ M.mem (cA x).val (cA y).val)
    (memB : ∀ x y, qB.model.mem x y ↔ M.mem (cB x).val (cB y).val)
    (f : qA.model.Domain → qB.model.Domain) (fe : Pe_d f)
    (incl : ∀ t, f (qA.term t) = qB.term (bl_rename_m Z (fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) t))
    (cofinal : ∀ x, M.mem x U → M.IsOrdinal x → ∃ i : (fun a : M.Domain => {x // M.mem x a}) α,
      M.IsLimitOrdinal i.val ∧ M.mem x (cA ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) i)).val)
    (ord : ∀ i : (fun a : M.Domain => {x // M.mem x a}) β, M.IsOrdinal (cB ((fun i : (fun a : M.Domain => {x // M.mem x a}) β => qB.term (.gen (.inr i))) i)).val)
    (shorten : ∀ (i : (fun a : M.Domain => {x // M.mem x a}) β), M.IsLimitOrdinal i.val → ∀ s : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B β T,
      qB.model.mem (qB.term s) ((fun i : (fun a : M.Domain => {x // M.mem x a}) β => qB.term (.gen (.inr i))) i) → ∃ t : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B β T,
        Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) i.val t ∧ qB.term t = qB.term s) :
    ∀ x, (cB (f x)).val = (cA x).val := by
  have trU := jh_value_transitive_l (ZF.models_kpi_l Z) hU.2
  have trV := jh_value_transitive_l (ZF.models_kpi_l Z) hV.2
  let back (x : ((rt_model_l U nu)).Domain) := Classical.choose (ontoA x)
  have right (x : ((rt_model_l U nu)).Domain) : cA (back x) = x := Classical.choose_spec (ontoA x)
  have left (z : qA.model.Domain) : back (cA z) = z := injA (right (cA z))
  let e (x : ((rt_model_l U nu)).Domain) := cB (f (back x))
  have elem : Pe_d e := by
    intro n φ closed ρ
    let ρA := image_env_l back ρ
    have src := (formula_image_l cA ontoA memA φ ρA).trans
      (Formula.closed_env_l φ closed (ρ := image_env_l cA ρA) (η := ρ)
        (funext fun i => right (ρ.bound i)))
    exact src.symm.trans ((fe φ closed ρA).trans (formula_image_l cB ontoB memB φ _))
  have capture (i : (fun a : M.Domain => {x // M.mem x a}) α) (lim : M.IsLimitOrdinal i.val) (x : M.Domain)
      (hx : M.mem x (cB ((fun i : (fun a : M.Domain => {x // M.mem x a}) β => qB.term (.gen (.inr i))) ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) i))).val) :
      ∃ t : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B β T, Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) α t ∧ (cB (qB.term t)).val = x := by
    let d := cB ((fun i : (fun a : M.Domain => {x // M.mem x a}) β => qB.term (.gen (.inr i))) ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) i))
    let y : ((rt_model_l V nv)).Domain := ⟨x, trV d.val d.property x hx⟩
    obtain ⟨z, hz⟩ := ontoB y
    obtain ⟨s, rfl⟩ := qB.onto z
    have value : (cB (qB.term s)).val = x := congrArg Subtype.val hz
    have below : qB.model.mem (qB.term s) ((fun i : (fun a : M.Domain => {x // M.mem x a}) β => qB.term (.gen (.inr i))) ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) i)) :=
      (memB _ _).mpr (by rw [value]; exact hx)
    obtain ⟨t, support, equal⟩ := shorten ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) i) lim s below
    exact ⟨t, fun j hj => ordA.transitive i.val i.property j.val (support j hj),
      (congrArg (fun z => (cB z).val) equal).trans value⟩
  have fixed (x : ((rt_model_l U nu)).Domain) (ox : M.IsOrdinal x.val) : (e x).val = x.val := by
    obtain ⟨i, lim, bound⟩ := cofinal x.val x.property ox
    obtain ⟨_, agree⟩ := sharp_em_prefix_fixed_cut_l Z qA qB cA cB sub wf trU ontoA
      memA memB f fe incl i (ord ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) i)).transitive (capture i lim)
    have xLower : qA.model.mem (back x) ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) i) := by
      apply (memA _ _).mpr
      rw [right x]
      exact bound
    exact (agree (back x) xLower).trans (congrArg Subtype.val (right x))
  intro x
  have agree := sharp_jensen_fixed_of_ordinals_l Z trU trV e elem wf hU fixed (cA x)
  change (cB (f (back (cA x)))).val = (cA x).val at agree
  rwa [left x] at agree

/-- 两个实际 Jensen 坍塌上的后继移位在短层全体元素上读取相同的值。 -/
theoremₛ sharp_em_jensen_successor_agreement_l
    (sA : (fun a : M.Domain => {x // M.mem x a}) α → (fun a : M.Domain => {x // M.mem x a}) α) (sB : (fun a : M.Domain => {x // M.mem x a}) β → (fun a : M.Domain => {x // M.mem x a}) β)
    (nextA : ∀ i, M.SuccessorOf (sA i).val i.val)
    (nextB : ∀ i, M.SuccessorOf (sB i).val i.val)
    (f : qA.model.Domain → qB.model.Domain)
    (jA : qA.model.Domain → qA.model.Domain) (jB : qB.model.Domain → qB.model.Domain)
    (incl : ∀ t, f (qA.term t) = qB.term (bl_rename_m Z (fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) t))
    (shiftA : ∀ t, jA (qA.term t) = qA.term (bl_rename_m Z sA t))
    (shiftB : ∀ t, jB (qB.term t) = qB.term (bl_rename_m Z sB t))
    (fixed : ∀ x, (cB (f x)).val = (cA x).val) :
    ∀ x, (cB (jB (f x))).val = (cA (jA x)).val := by
  intro x
  have square := bl_successor_square_l Z qA qB sub sA sB nextA nextB f jA jB incl shiftA shiftB x
  exact (congrArg (fun y => (cB y).val) square).symm.trans (fixed (jA x))

end Quotients
end YesMetaZFC.SetTheory.InnerModel
