import Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors.BlueprintSuccessorRows
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.BlueprintLongSetCollapse

/-! # 真实 EM 坍塌中的集合后继图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {ω α B T K c X H o p B₀ A W F Δ U g : M.Domain}

private set_predicate Bl_successor_value_d / bl_successor_value_m (F g o p x y) in M :=
  ⟪∃ a ∈ F, ∃ b ∈ F, Bl_successor_row_d(o, p, a, b) ∧
    Rd_entry_d(a, x, g) ∧ Rd_entry_d(b, y, g)⟫

section Decode
variable {R C S D : M.Domain}
  (hw : M.IsOmega ω) (standard : Omega_std_d ω)
  (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X) (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
  (BX : M.MemberSubset B X) (HX : M.MemberSubset H X)
  (base : ∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B)
  (alphabet : Ep_alphabet_d α B₀ A o p)
  (words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω A W) (terms : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) F T W)
  (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))
  {nu : Nonempty {x // M.mem x U}} (j : qM.model.Domain → (rt_model_l U nu).Domain)
  (s : (({i : M.Domain // M.mem i α})) → (({i : M.Domain // M.mem i α}))) (next : ∀ i, M.SuccessorOf (s i).val i.val)
  (shift : qM.model.Domain → qM.model.Domain)
  (action : ∀ t, shift (qM.term t) = qM.term (bl_rename_m Z s t))
  (read : ∀ a l w t, M.mem a F → KPair_d M a l w →
    Bl_row_read_d Z ω c X B α T K H o p l w t → Rd_entry_d a (j (qM.term t)).val g)

include terms in
private theoremₛ sharp_em_row_components_l {a l w : M.Domain}
    (ha : M.mem a F) (pair : KPair_d M a l w) : M.mem l T ∧ M.mem w W := by
  obtain_dep ⟨l', hl, w', hw', row⟩ := (terms a).mp ha
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M row pair
  exact ⟨hl, hw'⟩

include weak alphabet words next action read in
private theoremₛ sharp_em_successor_rows_value_l {a b l w v : M.Domain}
    (ha : M.mem a F) (hb : M.mem b F) (al : KPair_d M a l w) (bl : KPair_d M b l v)
    (wW : M.mem w W) (move : Bl_successor_word_d o p w v) {t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)}
    (row : Bl_row_read_d Z ω c X B α T K H o p l w t) :
    Rd_entry_d a (j (qM.term t)).val g ∧ Rd_entry_d b (j (shift (qM.term t))).val g := by
  obtain_dep ⟨n, _, word⟩ := (words w).mp wW
  have changed := row.successor_l Z alphabet word weak.graph.1 s next move
  exact ⟨read a l w t ha al row, (action t).symm ▸ read b l v _ hb bl changed⟩

include hw standard src tr weak BX HX base alphabet words terms next action read in
/-- 任意实际行及其逐槽后继，在同一个坍塌取值图上由原项商的后继移位读取。 -/
theoremₛ sharp_em_successor_row_read_l {a b : M.Domain}
    (ha : M.mem a F) (hb : M.mem b F) (move : Bl_successor_row_d o p a b) :
    ∃ t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T), Rd_entry_d a (j (qM.term t)).val g ∧ Rd_entry_d b (j (shift (qM.term t))).val g := by
  obtain_dep ⟨l, w, v, al, bl, changed⟩ := move
  obtain ⟨lT, wW⟩ := sharp_em_row_components_l Z terms ha al
  obtain_dep ⟨t, row⟩ := bl_row_decode_l Z hw src tr weak BX HX alphabet
    (fun x hx => (base x).mp hx) standard words lT wW
  exact ⟨t, sharp_em_successor_rows_value_l Z weak alphabet words qM j s next shift action read
    ha hb al bl wW changed row⟩

include hw standard src tr weak BX HX base alphabet words terms next action read in
/-- 对象模型中的图由实际项行的同标签后继关系和原取值图定义。 -/
theoremₛ sharp_em_internal_successor_graph_l (oa : M.IsOrdinal α)
    (injective : Function.Injective j) (onto : Function.Surjective j) (values : Fn0_d F U g) :
    ∃ G, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G U U ∧
      ∀ x : qM.model.Domain, Rd_entry_d (j x).val (j (shift x)).val G := by
  let gf := fn0_function_l (ZF.modelsKP Z) values
  have forward {x y : M.Domain} (hit : Bl_successor_value_d F g o p x y) :
      ∃ u : qM.model.Domain, (j u).val = x ∧ (j (shift u)).val = y := by
    obtain_dep ⟨a, ha, b, hb, move, ax, by₀⟩ := hit
    obtain_dep ⟨t, atA, atB⟩ := sharp_em_successor_row_read_l Z hw standard src tr weak BX HX base
      alphabet words terms qM j s next shift action read ha hb move
    exact ⟨qM.term t, gf.1.2 a _ _ atA ax, gf.1.2 b _ _ atB by₀⟩
  have backward (u : qM.model.Domain) : Bl_successor_value_d F g o p (j u).val (j (shift u)).val := by
    obtain ⟨t, rfl⟩ := qM.onto u
    obtain_dep ⟨a, l, w, ha, al, code⟩ := bl_code_l Z hw oa weak alphabet
      ((base B).mpr (Or.inr rfl)) (fun x hx => (base x).mpr (Or.inl hx)) words terms t
    obtain ⟨lT, wW⟩ := sharp_em_row_components_l Z terms ha al
    obtain_dep ⟨v, vW, move⟩ := bl_successor_word_exists_l Z alphabet words s next wW
    obtain_dep ⟨b, bl⟩ := (kp_pair_l (ZF.modelsKP Z)).total l v
    have hb := (terms b).mpr ⟨l, lT, v, vW, bl⟩
    have row := code.row_read_l Z hw alphabet.distinct src tr weak BX HX
    obtain ⟨atA, atB⟩ := sharp_em_successor_rows_value_l Z weak alphabet words
      qM j s next shift action read ha hb al bl wW move row
    exact ⟨a, ha, b, hb, ⟨l, w, v, al, bl, move⟩, atA, atB⟩
  obtainₛ G, Gf, entry := ⟪x ∈ U ↦ y ∈ U | Bl_successor_value_d(F, g, o, p, x, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x hx
    obtain ⟨u, hu⟩ := onto ⟨x, hx⟩
    have same : (j u).val = x := congrArg Subtype.val hu
    exact ⟨(j (shift u)).val, same ▸ backward u⟩
  case unique =>
    intro x _ y y' hy hy'
    obtain ⟨u, ux, uy⟩ := forward hy
    obtain ⟨v, vx, vy⟩ := forward hy'
    have eq : u = v := injective (Subtype.ext (ux.trans vx.symm))
    subst v
    exact uy.symm.trans vy
  case bound =>
    intro x y _ hy
    obtain ⟨u, _, uy⟩ := forward hy
    exact uy ▸ (j (shift u)).property
  exact ⟨G, Gf, fun x => (entry _ _).mpr ⟨(j x).property, backward x⟩⟩

end Decode
end YesMetaZFC.SetTheory.InnerModel
