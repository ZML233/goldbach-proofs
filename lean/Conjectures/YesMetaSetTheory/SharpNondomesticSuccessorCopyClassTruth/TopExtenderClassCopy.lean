import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderClassUnion
import Conjectures.YesMetaSetTheory.SharpNondomesticSuccessorCopyClassTruth.TopExtenderSuccessorCopy

/-! # 同一类并中的临界参数真值 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable {ω c₀ : M.Domain} (h : Nd_top_prefix_family_d Z ω c₀)

/-- The copied successor map moves the original critical point, fixes the
earlier cut, and restricts elementarily to the two actual successor cuts. -/
theoremₛ Nd_top_prefix_family_d.successor_cut_copy_l
    (i k i₁ k₁ : {i : M.Domain // M.IsOrdinal i}) (ik : i.val = k.val ∨ M.mem i.val k.val)
    (si : M.SuccessorOf i₁.val i.val) (sk : M.SuccessorOf k₁.val k.val) :
    ∃ (t : M.Domain) (move : (h.cut_model_l Z i₁).Domain → (h.cut_model_l Z k₁).Domain),
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω (h.stage i₁).code (h.stage k₁).code (h.stage i₁).carrier (h.stage k₁).carrier t ∧
      (∀ x, Rd_entry_d x.val (move x).val t) ∧
      Pe_d (M := h.cut_model_l Z i₁) (N := h.cut_model_l Z k₁) move ∧
      Rd_entry_d (h.stage i).critical (h.stage k).critical t ∧
      (∀ x, M.mem x (h.cut Z i) → Rd_entry_d x x t) ∧
      M.mem (h.stage i).critical (h.cut Z i₁) := by
  have common : ∃ b : {i : M.Domain // M.IsOrdinal i}, (i₁.val = b.val ∨ M.mem i₁.val b.val) ∧
      (k₁.val = b.val ∨ M.mem k₁.val b.val) := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) i₁.property k₁.property with eq | lt | gt
    · exact ⟨k₁, Or.inl eq, Or.inl rfl⟩
    · exact ⟨k₁, Or.inr lt, Or.inl rfl⟩
    · exact ⟨i₁, Or.inl rfl, Or.inr gt⟩
  obtain ⟨b, ib, kb⟩ := common
  obtain_dep ⟨α, _, Q, G, _, C, _, _, _, _, hb, lim, old, _, _, _, stages, edges⟩ := h.boundedPrefix b
  have hi₁ : M.mem i₁.val α := ib.elim (fun eq => eq.symm ▸ hb) (lim.1.transitive b.val hb i₁.val)
  have hk₁ : M.mem k₁.val α := kb.elim (fun eq => eq.symm ▸ hb) (lim.1.transitive b.val hb k₁.val)
  have hi := lim.1.transitive i₁.val hi₁ i.val si.predecessor_mem
  have hk := lim.1.transitive k₁.val hk₁ k.val sk.predecessor_mem
  obtain ⟨ic, ia, _⟩ := stages i hi
  obtain ⟨kd, km, _⟩ := stages k hk
  obtain ⟨ic₁, ia₁, _⟩ := stages i₁ hi₁
  obtain ⟨kd₁, km₁, _⟩ := stages k₁ hk₁
  obtain_dep ⟨σ, hs, _, _, sub, _, row, _, _⟩ := h.edge_cut_l Z i k ik
  obtain_dep ⟨f, hf, _, rise, _, _, leftRows, _, _⟩ := h.edge_cut_l Z i i₁ (Or.inr si.predecessor_mem)
  obtain_dep ⟨g, hg, _, _, _, _, rightRows, _, _⟩ := h.edge_cut_l Z k k₁ (Or.inr sk.predecessor_mem)
  have σrow := (edges i.val k.val σ hk).mpr hs
  have frow := (edges i.val i₁.val f hi₁).mpr hf
  have grow := (edges k.val k₁.val g hk₁).mpr hg
  let left := h.stage i₁
  let right := h.stage k₁
  obtain_dep ⟨t, map, critical, commute⟩ := old.successor_copy_l Z lim si sk σrow frow grow ia km ic kd ic₁ kd₁
    (h.stage i).model (h.stage k).model left.model right.model
  have higher := commute _ _ _ _ (old.critical_image Z σrow ia km)
    (old.critical_image Z frow ia ia₁) (old.critical_image Z grow km km₁)
  have hw := old.tree.omega
  have tx := left.source.transitive
  have ty := right.source.transitive
  have cut₁ := h.cut_rank_l Z i₁
  have cut₂ := h.cut_rank_l Z k₁
  obtain_dep ⟨V, rank, image⟩ := cut₁.image_l Z hw tx ty left.model right.model map higher
  have same := rank.hierarchy.unique_l Z ty rank.member cut₂.member cut₂.hierarchy
  have cuts : Rd_entry_d (h.cut Z i₁) (h.cut Z k₁) t := same ▸ image
  have output (x : (h.cut_model_l Z i₁).Domain) :
      ∃ y : (h.cut_model_l Z k₁).Domain, Rd_entry_d x.val y.val t := by
    obtain_dep ⟨y, _, xy⟩ := map.1.1.2.2 x.val (tx (h.cut Z i₁) cut₁.member x.val x.property)
    have hy := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw left.model right.model xy cuts).mp x.property
    exact ⟨⟨y, hy⟩, xy⟩
  let move (x : (h.cut_model_l Z i₁).Domain) : (h.cut_model_l Z k₁).Domain := Classical.choose (output x)
  have graph (x : (h.cut_model_l Z i₁).Domain) : Rd_entry_d x.val (move x).val t := Classical.choose_spec (output x)
  refine ⟨t, move, map, graph, ?_, critical, ?_, ?_⟩
  · intro n φ closed ρ
    let η := image_env_l move ρ
    let ξ : Env M (n+1) := ⟨Fin.cases (h.cut Z i₁) (fun j => (ρ.bound j).val), fun _ => h.cut Z i₁⟩
    let ζ : Env M (n+1) := ⟨Fin.cases (h.cut Z k₁) (fun j => (η.bound j).val), fun _ => h.cut Z k₁⟩
    let args (j : Fin n) : Term (n+1) := .bound j.succ
    have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tx ty left.model right.model map (lr_rel_m φ .newest args)
      (lr_rel_closed_l φ closed .newest args rfl (fun _ => rfl)) (lr_rel_delta_l ..) ξ ζ
      (Fin.cases cuts (fun j => graph (ρ.bound j)))
    exact (sc_relative_sat_l (h.cut_transitive_l Z i₁) (h.cut_nonempty_l Z i₁)
      φ closed ρ ξ .newest args rfl (fun _ => rfl)).symm.trans
      (transfer.trans (sc_relative_sat_l (h.cut_transitive_l Z k₁) (h.cut_nonempty_l Z k₁)
        φ closed η ζ .newest args rfl (fun _ => rfl)))
  · intro x hx
    exact commute x x x x ((row x x hx).mpr rfl) ((leftRows x x hx).mpr rfl)
      ((rightRows x x (sub x hx)).mpr rfl)
  · exact cut₁.hierarchy.ordinal_subset_l Z tx cut₁.member (h.stage i).critical (rise si.predecessor_mem)

/-- In the original class union every closed formula has the same truth at
either of two critical points, with any finite list of parameters from the
earlier critical cut held fixed. -/
theoremₛ Nd_top_prefix_family_d.class_critical_truth_l
    (i k : {i : M.Domain // M.IsOrdinal i}) (ik : i.val = k.val ∨ M.mem i.val k.val) {n : Nat}
    (φ : Formula 1 (n+1)) (closed : φ.FreeClosed)
    (ρ η : Env (h.class_model_l Z) (n+1))
    (at_i : (ρ.bound 0).val = (h.stage i).critical)
    (at_k : (η.bound 0).val = (h.stage k).critical)
    (params : ∀ r : Fin n, ρ.bound r.succ = η.bound r.succ ∧ M.mem (ρ.bound r.succ).val (h.cut Z i)) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  obtain_dep ⟨i₁, oi₁, si⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) i.property
  obtain_dep ⟨k₁, ok₁, sk⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) k.property
  let a : {i : M.Domain // M.IsOrdinal i} := ⟨i₁, oi₁⟩
  let b : {i : M.Domain // M.IsOrdinal i} := ⟨k₁, ok₁⟩
  obtain_dep ⟨t, move, map, graph, elem, critical, fixed, hi⟩ := h.successor_cut_copy_l Z i k a b ik si sk
  obtain_dep ⟨_, _, _, _, sub, _, _, _, _⟩ := h.edge_cut_l Z i a (Or.inr si.predecessor_mem)
  let κ : (h.cut_model_l Z a).Domain := ⟨(h.stage i).critical, hi⟩
  let ρ₀ : Env (h.cut_model_l Z a) (n+1) :=
    ⟨Fin.cases κ (fun r => ⟨(ρ.bound r.succ).val, sub (ρ.bound r.succ).val (params r).2⟩), fun _ => κ⟩
  let η₀ := image_env_l move ρ₀
  let enter := h.include_cut_l Z a
  let enter' := h.include_cut_l Z b
  have source : (image_env_l enter ρ₀).bound = ρ.bound := by
    funext r
    refine Fin.cases ?_ (fun _ => ?_) r
    · exact Subtype.ext at_i.symm
    · exact Subtype.ext rfl
  have target : (image_env_l enter' η₀).bound = η.bound := by
    funext r
    refine Fin.cases ?_ (fun j => ?_) r
    · have same := map.1.1.1.2 (h.stage i).critical (move κ).val (h.stage k).critical (graph κ) critical
      exact Subtype.ext (same.trans at_k.symm)
    · have row := graph (ρ₀.bound j.succ)
      have keep := fixed (ρ.bound j.succ).val (params j).2
      have same := map.1.1.1.2 (ρ.bound j.succ).val (η₀.bound j.succ).val (ρ.bound j.succ).val row keep
      exact Subtype.ext (same.trans (congrArg Subtype.val (params j).1))
  have here := Formula.closed_env_l φ closed (ρ := image_env_l enter ρ₀) (η := ρ) source
  have there := Formula.closed_env_l φ closed (ρ := image_env_l enter' η₀) (η := η) target
  exact here.symm.trans ((h.include_elementary_l Z a φ closed ρ₀).symm.trans
    ((elem φ closed ρ₀).trans ((h.include_elementary_l Z b φ closed η₀).trans there)))

end YesMetaZFC.SetTheory.LargeCardinal
