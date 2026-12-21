import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeEM
import YesMetaZFC.Model.SetTheory.EM.BlueprintAtoms

/-! # 从实际蓝图读出命名词项模型的有限参数真值 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 两项比较都使用同一条实际蓝图任务。谓词名称是源模型中真实的末槽对象。 -/
theorem sharp_relative_em_blueprint_l
    {ω κ c X R B a H J D C Q S P T A F θ : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B a C Q S P T J A F)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H J D)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H)
    (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X) (hHκ : M.MemberSubset H κ)
    {nx : Nonempty {x // M.mem x X}} (ha : M.mem a X)
    (g : {i // M.mem i θ} → (rt_model_l X nx).Domain)
    (inH : ∀ i, M.mem (g i).val H)
    (ordered : ∀ i j, M.mem i.val j.val → M.mem (g i).val (g j).val) :
    SharpRelativeIndiscernibles_d (N := rt_model_l X nx) ⟨a, ha⟩
      (fun b : {b // M.mem b B} => ⟨b.val, hBX b.val b.property⟩) g := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  let N := rt_model_l X nx
  let named : N.Domain := ⟨a, ha⟩
  let base (b : {b // M.mem b B}) : N.Domain := ⟨b.val, hBX b.val b.property⟩
  intro n k s t r hs ht φ closed
  change Formula.satisfies (sharp_em_env_l named base (g ∘ s) r) φ ↔
    Formula.satisfies (sharp_em_env_l named base (g ∘ t) r) φ
  obtain ⟨q, l, G, e, code, decode⟩ :=
    pr_source_compile_l I Z (n := n) (m := k) hw source.1 φ closed hBX ha
  obtain ⟨m, hm⟩ := num_exists_l K k
  obtain ⟨v, hv⟩ := wt_seq_exists_l I K (fun j : Fin k => (r j).val)
  have intoB := hv.function_l I K hm (fun j => (r j).property)
  have mω := num_mem_l Z.1 hw hm
  have pv := (family.params v).mpr ⟨m, mω, intoB⟩
  obtain ⟨len, hlen⟩ := num_exists_l K n
  have lenω := num_mem_l Z.1 hw hlen
  obtain ⟨j, jJ, task, _⟩ := family.index_l Z ((family.codes q).mpr ⟨l, G, e, code⟩) lenω pv
  have compare (w : Fin n → {i // M.mem i θ})
      (inc : ∀ i j : Fin n, i < j → M.mem (w i).val (w j).val) :
      M.mem j D ↔ Formula.satisfies (sharp_em_env_l named base (g ∘ w) r) φ := by
    let coords (i : Fin n) := (g (w i)).val
    obtain ⟨n', seq, hn', read, _, grows⟩ :=
      wt_increasing_sequence_l I K hw ord coords
        (fun i => hHκ _ (inH (w i))) (fun i j ij => ordered _ _ (inc i j ij))
    have eq : n' = len := num_unique_l Z.1 hn' hlen
    subst n'
    have inX (i : Fin n) : M.mem (coords i) X := (g (w i)).property
    have seqH := read.function_l I K hlen (fun i => inH (w i))
    have fromBP := bp.read_l I ind jJ task code lenω mω
      (fn0_of_function_l K intoB) (fn0_of_function_l K seqH) grows
    have decoded := decode coords (fun i => (r i).val) len v seq hlen read hv inX (fun i => (r i).property)
    let ρ := sharp_em_env_l named base (g ∘ w) r
    let η := pr_env_l I (R := R) source.1.2.1 coords (fun i => (r i).val) a
      inX (fun i => hBX _ (r i).property) ha
    let target : Env (smdl_structure_l I (R := R) source.1.2.1) (n + k + 1) :=
      ⟨ρ.bound, ρ.free⟩
    let orderCoords : Fin n → N.Domain := g ∘ w
    let parameters : Fin k → N.Domain := fun i => base (r i)
    let paramsVal : Fin k → M.Domain := fun i => (r i).val
    let core : Fin (n + k) → N.Domain := Fin.addCases orderCoords parameters
    have values (i : Fin (n + k)) : Fin.addCases coords paramsVal i = (core i).val := by
      refine Fin.addCases (m := n) (n := k)
        (motive := fun j => Fin.addCases coords paramsVal j = (core j).val) ?_ ?_ i
      · intro j
        simp [core, coords, orderCoords]
      · intro j
        calc
          Fin.addCases coords paramsVal (Fin.natAdd n j) = paramsVal j := Fin.addCases_right j
          _ = (core (Fin.natAdd n j)).val := by
            have hi : core (Fin.natAdd n j) = parameters j := Fin.addCases_right j
            exact (congrArg (fun x : N.Domain => x.val) hi).symm
    let slots : Fin (n + k + 1) → N.Domain := Fin.lastCases named core
    have reads (i : Fin (n + k + 1)) :
        Pr_values_l coords paramsVal a i = (slots i).val := by
      refine Fin.lastCases (motive := fun j =>
        Pr_values_l coords paramsVal a j = (slots j).val) ?_ ?_ i
      · have hi : slots (Fin.last (n + k)) = named := Fin.lastCases_last
        simp only [hi, Pr_values_l, Fin.lastCases_last, named]
      · intro j
        have hi : slots j.castSucc = core j := Fin.lastCases_castSucc j
        simpa only [Pr_values_l, hi, Fin.lastCases_castSucc] using values j
    have aligned : η.bound = target.bound := by
      funext i
      exact Subtype.ext (reads i)
    have sameTruth := Formula.closed_env_l φ closed (ρ := η) (η := target) aligned
    exact fromBP.trans
      (decoded.trans (sameTruth.trans (smem_formula_l I source nx φ ρ).symm))
  exact (compare s hs).symm.trans (compare t ht)

/-- 直接在实际蓝图的源模型上构造词项移位，给出两端值的逐项读回。 -/
theorem sharp_relative_em_blueprint_shift_l
    {ω κ c X R B a H J D C Q S P T A F θ U : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (orderIndex : M.IsOrdinal θ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B a C Q S P T J A F)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H J D)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B a H)
    (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X) (hHκ : M.MemberSubset H κ)
    {nx : Nonempty {x // M.mem x X}} (ha : M.mem a X)
    (ext : Extensional (rt_model_l X nx))
    (g : {i // M.mem i θ} → (rt_model_l X nx).Domain)
    (inH : ∀ i, M.mem (g i).val H)
    (ordered : ∀ i j, M.mem i.val j.val → M.mem (g i).val (g j).val)
    (h : {i // M.mem i θ} → {i // M.mem i θ})
    (increasing : ∀ i j, M.mem i.val j.val → M.mem (h i).val (h j).val) :
    let I := kp_pair_l (ZF.modelsKP Z)
    let N := rt_model_l X nx
    let named : N.Domain := ⟨a, ha⟩
    let base (b : {b // M.mem b B}) : N.Domain := ⟨b.val, hBX b.val b.property⟩
    let Term := Bp_term_m I ω B θ U
    (∀ x : N.Domain, ∃ t : Term, St_term_native_d I (Sum.elim base g) named t x) →
    ∃ f : N.Domain → N.Domain, Pe_d f ∧
      (∀ (t : Term) {x y}, St_term_native_d I (Sum.elim base g) named t x →
        St_term_native_d I (Sum.elim base (g ∘ h)) named t y → f x = y) ∧
      (∀ b, f (base b) = base b) ∧ ∀ i, f (g i) = g (h i) := by
  dsimp only
  intro covers
  exact sharp_relative_em_shift_l (kp_pair_l (ZF.modelsKP Z)) ext Z.1 orderIndex
    ⟨a, ha⟩ (fun b : {b // M.mem b B} => ⟨b.val, hBX b.val b.property⟩) g
    (sharp_relative_em_blueprint_l Z hw ord source family bp ind hκX hBX hHκ ha g inH ordered)
    h increasing covers

end YesMetaZFC.SetTheory.InnerModel
