import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure

/-! # 派生扩张子分量的共同点

Jensen–Steel Claim 5.12 中，序列闭包把整个测度一集合列送回坍塌源。
目标中的同一个种子满足所有像纤维的成员条件，有界初等性将存在式反射回源。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 长度 ν 及其成员都被 π 固定时，长为整个 ν 的实际测度一集合列有共同点。
    派生分量允许只定义在源中存在的子集上。 -/
theoremₛ js_derived_common_point_l {ω N V A B π D D' a U ν F : M.Domain}
    (hw : M.IsOmega ω) (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π)
    (algebra : Sc_algebra_d N) (closed : Ec_closed_d ν N)
    (lengthFixed : Rd_entry_d ν ν π)
    (indexFixed : ∀ i, M.mem i ν → Rd_entry_d i i π)
    (space : Rd_entry_d D D' π) (seed : M.mem a D')
    (derived : Ed_filter_d (kp_pair_l (ZF.modelsKP Z)) π a D U) (family : Fn0_d ν U F) :
    ∃ x, M.mem x D ∧ ∀ i T, Rd_entry_d i T F → M.mem x T := by
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain ⟨_, _, _, _, _, _, h⟩ := emb
    exact h.1.1
  have fN : M.mem F N := closed F (family.retarget_l fun i T iT => by
    obtain ⟨_, T', image, _⟩ := (derived T).mp (family.bound_l iT).2
    exact map.input_mem_of_pairMember image)
  obtain ⟨R, rN, coords⟩ := algebra.envelope_l fN
  have domainValues : Fn0_d ν R F := family.retarget_l fun i T iT => (coords i T iT).2
  obtain ⟨F', _, fImage⟩ := map.2.2 F fN
  obtain ⟨R', _, rImage⟩ := map.2.2 R rN
  have target := (spred_function_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb Ntrans Vtrans lengthFixed rImage fImage).mp
    domainValues
  have targetMember i (hi : M.mem i ν) T (iT : Rd_entry_d i T F') : M.mem a T := by
    obtain ⟨S, hS, iS⟩ := family.2.1 i hi
    obtain ⟨_, S', sImage, aS⟩ := (derived S).mp hS
    have iS' := (spred_entry_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb Ntrans Vtrans (indexFixed i hi) sImage fImage).mp iS
    exact (fn0_function_l (ZF.modelsKP Z) target).1.2 i S' T iS' iT ▸ aS
  let φ : Formula 1 4 := Formula.existsMem (.bound 3) <|
    Formula.forallMem (.bound 3) <| Formula.forallMem (.bound 3) <|
      .imp (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem (.bound 2) .newest)
  let env (f r n d : M.Domain) : Env M 4 := ⟨fun i => [f, r, n, d].get i, fun _ => d⟩
  have read f r n d : Formula.satisfies (env f r n d) φ ↔
      ∃ x, M.mem x d ∧ ∀ i, M.mem i n → ∀ T, M.mem T r →
        Rd_entry_d i T f → M.mem x T := by
    simp only [φ, Formula.satisfies_existsMem_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_imp_iff, rd_entry0_sat_l Z.1, Formula.satisfies_mem_iff]
    rfl
  have transfer := spred_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw emb Ntrans Vtrans φ
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (.existsMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..)))))
    (env F R ν D) (env F' R' ν D')
    (Fin.cases fImage (Fin.cases rImage (Fin.cases lengthFixed (Fin.cases space (fun i => Fin.elim0 i)))))
  obtain ⟨x, hx, member⟩ := (read F R ν D).mp (transfer.mpr ((read F' R' ν D').mpr
    ⟨a, seed, fun i hi T _ iT => targetMember i hi T iT⟩))
  exact ⟨x, hx, fun i T iT => member i (family.bound_l iT).1 T (coords i T iT).2 iT⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
