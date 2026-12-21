import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeSharpCode
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.CofinalTarget
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeEMReal

/-! # 相对锐锋实数码在整个 L[A] 中的读回

一个局部命名源经初等图和共尾回嵌进入实际 Jensen 并类。有限窗口提供
各元数的匹配坐标，全类不可分辨性再将同一码位传给任一同长递增元组。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v

private theorem sharp_named_code_image_l
    {S : Structure.{u}} {T : Structure.{v}} (extS : Extensional S) (extT : Extensional T)
    (f : S.Domain → T.Domain) (elem : Pe_d (M := S) (N := T) f)
    (a : S.Domain) (b : T.Domain) (name : f a = b)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) (ρ : Env S n) :
    lp_expanded_satisfies_l (fun x => S.mem x a) ρ p ↔
      lp_expanded_satisfies_l (fun x => T.mem x b) (image_env_l f ρ) p := by
  let t : Term (n + 1) := .newest
  let w (i : Fin n) : Term (n + 1) := .bound i.succ
  let q := sharp_named_formula_m p t w
  have cq : q.FreeClosed := sharp_named_formula_closed_l p closed t w rfl (fun _ => rfl)
  have left := sharp_named_formula_sat_l extS p closed a t w (ρ.push a) ρ
    rfl (fun _ => rfl)
  have right := sharp_named_formula_sat_l extT p closed b t w (image_env_l f (ρ.push a))
    (image_env_l f ρ) name (fun _ => rfl)
  exact left.symm.trans ((elem q cq (ρ.push a)).trans right)

variable {M P : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF)

/-- 从一个局部命名实现的实际实数码读出全类 L[A] 的扩张公式真值。
    窗口只需在每个有限长度上给出匹配坐标，读码适用于全类实现中的每个递增元组。 -/
theoremₛ Sharp_relative_real_d.read_cofinal_class_l
    {ω κ c X R B A H zero D : M.Domain}
    (code : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H zero D)
    (hw : M.IsOmega ω) (real : M.MemberSubset A ω)
    (ord : M.IsOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (localInd : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H)
    (hBX : M.MemberSubset B X) (hHκ : M.MemberSubset H κ)
    (empty : ∀ x, ¬ M.mem x zero) {nx : Nonempty {x // M.mem x X}}
    (hAX : M.mem A X) (extX : Extensional (rt_model_l X nx))
    (W : N.Models ZF) (i : N.Domain → M.Domain) (inj : Function.Injective i)
    (full : ∀ a y, M.mem y (i a) ↔ ∃ b, N.mem b a ∧ i b = y)
    (cofinal : ∀ a, M.IsOrdinal a → ∃ b, M.mem a (i b))
    {A' : N.Domain} (name : i A' = A)
    (e : (rt_model_l X nx).Domain → (ja_model_l W A').Domain)
    (elem : Pe_d (M := rt_model_l X nx) (N := ja_model_l W A') e)
    (nameE : (e ⟨A, hAX⟩).val = A')
    {θ : P.Domain} {β : Type u}
    (base : β → (ja_model_l Z A).Domain)
    (g : {j // P.mem j θ} → (ja_model_l Z A).Domain)
    (ind : SharpRelativeIndiscernibles_d (M := P) (N := ja_model_l Z A)
      ⟨A, sharp_relative_em_real_in_l Z hw real⟩ base g)
    (ordered : ∀ s t, P.mem s.val t.val → M.mem (g s).val (g t).val)
    (window : ∀ n : Nat, ∃ s : Fin n → {j // P.mem j θ},
      (∀ j k, j < k → P.mem (s j).val (s k).val) ∧
      ∀ j, ∃ x : (rt_model_l X nx).Domain, M.mem x.val H ∧ i (e x).val = (g (s j)).val)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
      ∀ (t : Fin n → {j // P.mem j θ}), (∀ j k, j < k → P.mem (t j).val (t k).val) →
        (M.mem bit D ↔ lp_expanded_satisfies_l
          (fun x : (ja_model_l Z A).Domain => M.mem x.val A)
          ⟨g ∘ t, fun _ => ⟨A, sharp_relative_em_real_in_l Z hw real⟩⟩ p) := by
  let S := rt_model_l X nx
  let L := ja_model_l Z A
  let localName : S.Domain := ⟨A, hAX⟩
  let className : L.Domain := ⟨A, sharp_relative_em_real_in_l Z hw real⟩
  obtain ⟨k, ek, _, kVal⟩ := sharp_ja_cofinal_inclusion_l Z W i inj full cofinal name
  let lift (x : S.Domain) : L.Domain := k (e x)
  have liftVal (x : S.Domain) : (lift x).val = i (e x).val := kVal (e x)
  have liftElem : Pe_d (M := S) (N := L) lift := by
    intro d φ cφ ρ
    exact (elem φ cφ ρ).trans (ek φ cφ (image_env_l e ρ))
  have nameLift : lift localName = className :=
    Subtype.ext ((liftVal localName).trans ((congrArg i nameE).trans name))
  obtain ⟨s, hs, coverage⟩ := window n
  obtain ⟨coords, hcoords⟩ := wt_collect_l coverage
  have aligns (j : Fin n) : lift (coords j) = g (s j) :=
    Subtype.ext ((liftVal (coords j)).trans (hcoords j).2)
  have localOrder (j k : Fin n) (jk : j < k) : M.mem (coords j).val (coords k).val := by
    let ρ : Env S 2 := ⟨Fin.cases (coords j) (fun _ => coords k), fun _ => localName⟩
    let q : Formula 1 2 := .mem .newest (.bound 1)
    have cq : q.FreeClosed := ⟨rfl, rfl⟩
    have target : M.mem (lift (coords j)).val (lift (coords k)).val := by
      rw [aligns j, aligns k]
      exact ordered (s j) (s k) (hs j k jk)
    let η : Env L 2 := image_env_l lift ρ
    have read : Formula.satisfies η q :=
      (Formula.satisfies_mem_iff η .newest (.bound 1)).mpr target
    exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).mp ((liftElem q cq ρ).mpr read)
  obtain ⟨len, q, l, F, r, num, bit, hlen, form, number, pair, bitω, query⟩ :=
    code.read_expanded_l Z hw ord source localInd hBX hHκ empty hAX extX p closed
  let ρ : Env S n := ⟨coords, fun _ => localName⟩
  let classEnv (t : Fin n → {j // P.mem j θ}) : Env L n := ⟨g ∘ t, fun _ => className⟩
  have envLift : image_env_l lift ρ = classEnv s := by
    change (⟨fun j => lift (coords j), fun _ => lift localName⟩ : Env L n) =
      ⟨g ∘ s, fun _ => className⟩
    rw [Env.mk.injEq]
    exact ⟨funext aligns, funext (fun _ => nameLift)⟩
  have firstRead : M.mem bit D ↔ lp_expanded_satisfies_l
      (fun x : L.Domain => M.mem x.val A) (classEnv s) p := by
    have transport := sharp_named_code_image_l extX (ja_model_zf_l Z A).1 lift liftElem
      localName className nameLift p closed ρ
    rw [envLift] at transport
    exact (query coords (fun j => (hcoords j).1) localOrder).trans transport
  let params : Fin 0 → β := Fin.elim0
  let tName : Term (n + 1) := .bound (Fin.last n)
  let tCoord (j : Fin n) : Term (n + 1) := .bound j.castSucc
  let φ := sharp_named_formula_m p tName tCoord
  have cφ : φ.FreeClosed := sharp_named_formula_closed_l p closed tName tCoord rfl (fun _ => rfl)
  have translated (t : Fin n → {j // P.mem j θ}) :
      Formula.satisfies (sharp_em_env_l className base (g ∘ t) params) φ ↔
        lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) (classEnv t) p := by
    let η := sharp_em_env_l (N := L) className base (g ∘ t) params
    have nameSlot : tName.eval η = className := by
      change (Fin.lastCases (n := n + 0) (motive := fun _ => L.Domain) className
        (Fin.addCases (m := n) (n := 0) (g ∘ t) (fun i => base (params i))) (Fin.last (n + 0))) =
        className
      exact Fin.lastCases_last (n := n + 0) (motive := fun _ => L.Domain)
    have coordSlot (j : Fin n) : (tCoord j).eval η = (classEnv t).bound j := by
      let core : Fin (n + 0) → L.Domain :=
        Fin.addCases (m := n) (n := 0) (g ∘ t) (fun i => base (params i))
      let j' := Fin.castAdd 0 j
      change Fin.lastCases (n := n + 0) (motive := fun _ => L.Domain) className core j'.castSucc =
        (g ∘ t) j
      calc
        _ = core j' := Fin.lastCases_castSucc (n := n + 0) (motive := fun _ => L.Domain) j'
        _ = _ := Fin.addCases_left (m := n) (n := 0) (motive := fun _ => L.Domain)
          (left := g ∘ t) (right := fun i => base (params i)) j
    exact sharp_named_formula_sat_l (ja_model_zf_l Z A).1 p closed className
      tName tCoord η (classEnv t) nameSlot coordSlot
  refine ⟨len, q, l, F, r, num, bit, hlen, form, number, pair, bitω, ?_⟩
  intro t ht
  exact firstRead.trans ((translated s).symm.trans
    ((ind s t params hs ht φ cφ).trans (translated t)))

/-- 一个有相容局部窗口的全类相对 EM 实现同时给出实数码与非平凡后继移位。
    码在全部递增坐标元组和移位像的赋值上读同一个扩张公式。 -/
theoremₛ sharp4LA_real_code_and_shift_l
    {𝒞 : OrderedPairConvention} (IP : 𝒞.Interpretation P)
    (wf : WellFounded M.mem)
    {ω κ c X R B A H zero : M.Domain} (hw : M.IsOmega ω) (real : M.MemberSubset A ω)
    (ord : M.IsOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (localInd : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H)
    (hBX : M.MemberSubset B X) (hHκ : M.MemberSubset H κ)
    (empty : ∀ x, ¬ M.mem x zero) {nx : Nonempty {x // M.mem x X}}
    (hAX : M.mem A X) (extX : Extensional (rt_model_l X nx))
    (W : N.Models ZF) (i : N.Domain → M.Domain) (inj : Function.Injective i)
    (full : ∀ a y, M.mem y (i a) ↔ ∃ b, N.mem b a ∧ i b = y)
    (cofinal : ∀ a, M.IsOrdinal a → ∃ b, M.mem a (i b))
    {A' : N.Domain} (name : i A' = A)
    (e : (rt_model_l X nx).Domain → (ja_model_l W A').Domain)
    (elem : Pe_d (M := rt_model_l X nx) (N := ja_model_l W A') e)
    (nameE : (e ⟨A, hAX⟩).val = A')
    {ωP T θ : P.Domain} (limit : P.IsLimitOrdinal θ) (indexKP : P.Models KP)
    {β : Type u} :
    let L := ja_model_l Z A
    let a : L.Domain := ⟨A, sharp_relative_em_real_in_l Z hw real⟩
    ∀ (base : β → L.Domain) (g : {j // P.mem j θ} → L.Domain),
      SharpRelativeIndiscernibles_d (M := P) (N := L) a base g →
      (∀ x : L.Domain, ∃ t : Wt_term_m (β ⊕ {j // P.mem j θ}) (St_label_m IP ωP T),
        St_term_native_d IP (Sum.elim base g) a t x) →
      (∀ j, M.IsOrdinal (g j).val) →
      (∀ s t, P.mem s.val t.val → M.mem (g s).val (g t).val) →
      (∀ x, M.IsOrdinal x → ∃ j, M.mem x (g j).val) →
      (∃ b, base b = a) →
      (∀ x : L.Domain, x.val = ω ∨ M.mem x.val ω → ∃ b, base b = x) →
      (∀ n : Nat, ∃ s : Fin n → {j // P.mem j θ},
        (∀ j k, j < k → P.mem (s j).val (s k).val) ∧
        ∀ j, ∃ x : (rt_model_l X nx).Domain, M.mem x.val H ∧ i (e x).val = (g (s j)).val) →
      ∃ (D : M.Domain) (j : L.Domain → L.Domain) (γ : L.Domain)
        (h : {s // P.mem s θ} → {s // P.mem s θ}),
        Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H zero D ∧
        Pe_d (M := L) (N := L) j ∧ M.IsOrdinal γ.val ∧ M.mem ω γ.val ∧
        M.mem γ.val (j γ).val ∧ (∀ x : L.Domain, M.mem x.val γ.val → j x = x) ∧ j a = a ∧
        (∀ s, P.SuccessorOf (h s).val s.val ∧ j (g s) = g (h s)) ∧
        ∀ {n : Nat} (p : LpExpandedFormula n), p.FreeClosed →
          ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l F r ∧
            Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
            ∀ (t : Fin n → {s // P.mem s θ}), (∀ s u, s < u → P.mem (t s).val (t u).val) →
              let pred (x : L.Domain) := M.mem x.val A
              let ρ : Env L n := ⟨g ∘ t, fun _ => a⟩
              (M.mem bit D ↔ lp_expanded_satisfies_l pred ρ p) ∧
              (M.mem bit D ↔ lp_expanded_satisfies_l pred (image_env_l j ρ) p) := by
  dsimp only
  intro base g ind covers ords ordered cofinalG containsA containsNat window
  obtain ⟨D, code⟩ := sharp_relative_real_exists_l Z ω c X B A H zero
  obtain ⟨j, γ, h, ej, oγ, ωγ, moved, below, fixed, points, _, _, expanded⟩ :=
    sharp4LA_real_em_shift_l IP Z wf hw real (ωP := ωP) (T := T) limit indexKP base g ind covers ords
      ordered cofinalG containsA containsNat
  refine ⟨D, j, γ, h, code, ej, oγ, ωγ, moved, below, fixed, points, ?_⟩
  intro n p closed
  obtain ⟨len, q, l, F, r, num, bit, hlen, form, number, pair, bitω, read⟩ :=
    code.read_cofinal_class_l Z hw real ord source localInd hBX hHκ empty hAX extX
      W i inj full cofinal name e elem nameE base g ind ordered window p closed
  refine ⟨len, q, l, F, r, num, bit, hlen, form, number, pair, bitω, ?_⟩
  intro t ht
  let L := ja_model_l Z A
  let a : L.Domain := ⟨A, sharp_relative_em_real_in_l Z hw real⟩
  let ρ : Env L n := ⟨g ∘ t, fun _ => a⟩
  have bitRead : M.mem bit D ↔
      lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) ρ p := read t ht
  exact ⟨bitRead, bitRead.trans (expanded p closed ρ)⟩

end YesMetaZFC.SetTheory.InnerModel
