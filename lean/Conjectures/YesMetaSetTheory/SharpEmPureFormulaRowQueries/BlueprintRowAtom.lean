import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintRowFormula
import YesMetaZFC.Model.SetTheory.EM.StandardTerm

/-! # 共同支撑上的原两项原子 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private noncomputable def bl_row_atom_body_m {d : Nat} (member : Bool)
    (left right : Formula 0 (d+2)) (b : Nat) (p : Fin d → Term b)
    (w : Fin 3 → Term b) : Formula 0 b :=
  .conj (source_core_l (Formula.isEmpty (w 0)))
    (.conj (st_apply_m left (Fin.lastCases (w 0) p) (w 1))
      (.conj (st_apply_m right (Fin.lastCases (w 0) p) (w 2))
        (if member then .mem (w 1) (w 2) else st_eq_m (w 1) (w 2))))

private theoremₛ bl_row_atom_closed_l {d : Nat} (member : Bool)
    {left right : Formula 0 (d+2)} (lc : left.FreeClosed) (rc : right.FreeClosed) :
    (st_bind_m 3 (bl_row_atom_body_m member left right)).FreeClosed := by
  apply st_bind_closed_l
  intro b p w hp hw
  have args (i : Fin (d+1)) :
      (Fin.lastCases (motive := fun _ => Term b) (w 0) p i).freeSupport = [] := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using hw 0
    · simpa only [Fin.lastCases_castSucc] using hp j
  refine ⟨source_core_closed_l _ (Formula.isEmpty_freeClosed _ (hw 0)),
    st_apply_closed_l left lc _ args _ (hw 1), st_apply_closed_l right rc _ args _ (hw 2), ?_⟩
  cases member
  · exact st_eq_closed_l _ _ (hw 1) (hw 2)
  · exact ⟨hw 1, hw 2⟩

private theoremₛ bl_row_atom_sat_l {N : Structure.{u}} (ext : Extensional N)
    {d : Nat} (member : Bool) (left right : Formula 0 (d+2))
    (p : Fin d → N.Domain) (u : N.Domain) (empty : ∀ x, ¬ N.mem x u) :
    (Definitional.Semantics.satisfies Semantics.interpretation) (⟨p, fun _ => u⟩ : Env N d) (st_bind_m 3 (bl_row_atom_body_m member left right)) ↔
      ∃ x y : N.Domain,
        (Definitional.Semantics.satisfies Semantics.interpretation) (St_env_m (fun _ => u) (Fin.lastCases u p) x) left ∧
        (Definitional.Semantics.satisfies Semantics.interpretation) (St_env_m (fun _ => u) (Fin.lastCases u p) y) right ∧
        if member then N.mem x y else x = y := by
  let ρ : Env N d := ⟨p, fun _ => u⟩
  let compare (x y : N.Domain) := if member then N.mem x y else x = y
  let P (v : Fin 3 → N.Domain) :=
    v 0 = u ∧ (Definitional.Semantics.satisfies Semantics.interpretation) (St_env_m ρ.free (Fin.lastCases (v 0) p) (v 1)) left ∧
      (Definitional.Semantics.satisfies Semantics.interpretation) (St_env_m ρ.free (Fin.lastCases (v 0) p) (v 2)) right ∧ compare (v 1) (v 2)
  have read (b : Nat) (η : Env N b) (a : Fin d → Term b) (w : Fin 3 → Term b)
      (ha : ∀ i, (a i).eval η = ρ.bound i) (he : η.free = ρ.free) :
      (Definitional.Semantics.satisfies Semantics.interpretation) η (bl_row_atom_body_m member left right b a w) ↔ P (fun i => (w i).eval η) := by
    have nul : (Definitional.Semantics.satisfies Semantics.interpretation) η (source_core_l (Formula.isEmpty (w 0))) ↔ (w 0).eval η = u :=
      (source_core_sat_l _ η).trans ((Formula.satisfies_isEmpty_iff η (w 0)).trans
        ⟨fun h => ext.eq_of_same_members _ _ (fun x => iff_of_false (h x) (empty x)),
          fun e => e.symm ▸ empty⟩)
    have args : (fun j => (Fin.lastCases (motive := fun _ => Term b) (w 0) a j).eval η) =
        Fin.lastCases ((w 0).eval η) p := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.lastCases_last]
      · simpa only [Fin.lastCases_castSucc] using ha i
    have applyRow (row : Formula 0 (d+2)) (i : Fin 3) :
        (Definitional.Semantics.satisfies Semantics.interpretation) η (st_apply_m row (Fin.lastCases (w 0) a) (w i)) ↔
        (Definitional.Semantics.satisfies Semantics.interpretation) (St_env_m ρ.free (Fin.lastCases ((w 0).eval η) p) ((w i).eval η)) row := by
      refine (st_apply_sat_l η row _ _).trans ?_
      rw [St_pred_d, he, args]
    have atom :
        (Definitional.Semantics.satisfies Semantics.interpretation) η (if member then .mem (w 1) (w 2) else st_eq_m (w 1) (w 2)) ↔
          compare ((w 1).eval η) ((w 2).eval η) := by
      cases member
      · exact st_eq_sat_l ext η _ _
      · rfl
    exact and_congr nul (and_congr (applyRow left 1) (and_congr (applyRow right 2) atom))
  refine (st_bind_sat_l ρ (bl_row_atom_body_m member left right) P read).trans ⟨?_, ?_⟩
  · rintro ⟨v, h, hl, hr, hc⟩
    have hl' : (Definitional.Semantics.satisfies Semantics.interpretation) (St_env_m (fun _ => u) (Fin.lastCases u p) (v 1)) left := by
      simpa [ρ, h] using hl
    have hr' : (Definitional.Semantics.satisfies Semantics.interpretation) (St_env_m (fun _ => u) (Fin.lastCases u p) (v 2)) right := by
      simpa [ρ, h] using hr
    exact ⟨v 1, v 2, hl', hr', hc⟩
  · rintro ⟨x, y, hl, hr, hc⟩
    let w : Fin 3 → N.Domain := Fin.cases u (Fin.cases x (fun _ => y))
    have w0 : w 0 = u := rfl
    have w1 : w 1 = x := rfl
    have w2 : w 2 = y := rfl
    refine ⟨w, w0, ?_, ?_, ?_⟩
    · change (Definitional.Semantics.satisfies Semantics.interpretation) (St_env_m (fun _ => u) (Fin.lastCases (w 0) p) (w 1)) left
      rw [w0, w1]
      exact hl
    · change (Definitional.Semantics.satisfies Semantics.interpretation) (St_env_m (fun _ => u) (Fin.lastCases (w 0) p) (w 2)) right
      rw [w0, w2]
      exact hr
    · change compare (w 1) (w 2)
      rw [w1, w2]
      exact hc

variable (Z : M.Models ZF)

/-- 空默认点由公式绑定，唯一的自由槽来自两个词的共同递增支撑。
公式同时读取每个编码传递源上的原平坦求值。 -/
theoremₛ bl_row_atom_formula_l {ω α B B₀ A o p l w k v a i m len F r
    a' i' m' len' F' r' d₀ h : M.Domain} {d : Nat}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω)
    (abc : Ep_alphabet_d α B₀ A o p) (base : ∀ b, M.mem b B₀ → b = B)
    (label : KPair_d M l a i) (iω : M.mem i ω) (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a len F r)
    (mω : M.mem m ω) (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w m A)
    (label' : KPair_d M k a' i') (iω' : M.mem i' ω) (form' : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a' len' F' r')
    (mω' : M.mem m' ω) (word' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) v m' A)
    (nd : Num_d d d₀) (support : Bl_query_support_d (kp_pair_l (ZF.modelsKP Z)) α p w v d₀ h) (member : Bool) :
    ∃ φ : Formula 0 d, φ.FreeClosed ∧
      ∀ {c X R n s f : M.Domain} (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
      (hB : M.mem B X) (empty : ∀ x, ¬ M.mem x B) (sf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X)
      (place : Bl_query_place_d h s f),
      let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1
      let u : N.Domain := ⟨B, hB⟩
      ∀ (coords : Fin d → N.Domain)
        (entries : ∀ j q, Num_d j.val q → Rd_entry_d q (coords j).val s),
        (Definitional.Semantics.satisfies Semantics.interpretation) (⟨coords, fun _ => u⟩ : Env N d) φ ↔
          ∃ x y, Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x ∧ Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v f y ∧
            if member then M.mem x y else x = y := by
  have chart := fn0_function_l (ZF.modelsKP Z) support.1
  obtain_dep ⟨left, lc, leftRead⟩ := bl_row_formula_l Z hw standard abc base label iω form mω word
    nd chart (fun x hx => (support.2.2 x).mpr (Or.inl hx))
  obtain_dep ⟨right, rc, rightRead⟩ := bl_row_formula_l Z hw standard abc base label' iω' form' mω' word'
    nd chart (fun x hx => (support.2.2 x).mpr (Or.inr hx))
  refine ⟨st_bind_m 3 (bl_row_atom_body_m member left right), bl_row_atom_closed_l member lc rc, ?_⟩
  intro c X R n s f source tr hB empty sf place
  dsimp only
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1
  let u : N.Domain := ⟨B, hB⟩
  intro coords entries
  have nul (x : N.Domain) : ¬ N.mem x u :=
    fun hx => empty x.val ((smem_member_l (kp_pair_l (ZF.modelsKP Z)) source.1 source.2 x u).mp hx)
  refine (bl_row_atom_sat_l (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) source.1 source.2 tr Z.1) member left right coords u nul).trans ?_
  have read {x y : N.Domain} :
      (if member then N.mem x y else x = y) ↔ if member then M.mem x.val y.val else x.val = y.val := by
    cases member
    · exact ⟨congrArg Subtype.val, Subtype.ext⟩
    · exact smem_member_l (kp_pair_l (ZF.modelsKP Z)) source.1 source.2 x y
  have bounded {j v x : M.Domain} (hx : Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p j v f x) : M.mem x X := by
    obtain_dep ⟨t, q, _, _, _, a, i, l, s, _, _, value⟩ := hx
    exact value.elim And.left (fun h => h.2 ▸ hB)
  constructor
  · rintro ⟨x, y, lx, ry, atom⟩
    exact ⟨x.val, y.val, (leftRead source tr hB sf place coords entries x).mp lx,
      (rightRead source tr hB sf place coords entries y).mp ry, read.mp atom⟩
  · rintro ⟨x, y, lx, ry, atom⟩
    let x₀ : N.Domain := ⟨x, bounded lx⟩
    let y₀ : N.Domain := ⟨y, bounded ry⟩
    exact ⟨x₀, y₀, (leftRead source tr hB sf place coords entries x₀).mpr lx,
      (rightRead source tr hB sf place coords entries y₀).mpr ry, read.mpr atom⟩

end YesMetaZFC.SetTheory.Internal
