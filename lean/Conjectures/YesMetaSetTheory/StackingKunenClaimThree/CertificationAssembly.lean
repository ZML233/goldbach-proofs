import Conjectures.YesMetaSetTheory.StackingKunenClaimThree.HereditaryRestriction
import Conjectures.YesMetaSetTheory.StackingKunenClaimThree.CertificationCardinal
import YesMetaZFC.SetTheory.InnerModel.Recursion.Injection

/-! # Stacking mice，坍塌认证的实际图及其截断

在目标模型的内部语言中从 k 限制出认证图。给定较小截点，沿原认证图
重新收集实际扩张子行并证明它们与对原扩张子的截断逐边相等。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Definition 2.2 的坍塌见证。这里的 F 是论文 §1 的幂集算子图。
    预鼠及初段条件由采用该见证的扩张子构造另行验证。 -/
noncomputable def Stacking_collapse_cert_d (ω κ γ cutoff Stack E F : M.Domain) : Prop :=
  (cutoff = γ ∨ M.mem cutoff γ) ∧ M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) γ ∧
  (∀ η W, M.mem η γ → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) W ω η →
    ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) W μ) ∧
  ((∀ α P δ, M.mem α γ → M.IsPowerSetOf P α → M.IsCardinalOf (kp_pair_l (ZF.modelsKP Z)) δ P → M.mem δ γ) ∧
    (∀ β, M.mem β γ → ∃ P δ, M.IsPowerSetOf P β ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP Z)) δ P ∧ M.mem β δ)) ∧
  ∃ χ A H a b R S j, M.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) χ γ ∧ H_d (kp_pair_l (ZF.modelsKP Z)) χ H ∧ M.TransitiveSet A ∧
    M.mem E A ∧ Rd_entry_d κ γ j ∧
    Smem_d (kp_pair_l (ZF.modelsKP Z)) a A R ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b H S ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b A H j ∧
    (∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω A → M.mem f A) ∧
    (∀ x, M.mem x Stack → M.MemberSubset x κ → M.mem x A) ∧
    ∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y j ∧ ∀ t, M.mem t z ↔ M.mem t y ∧ M.mem t cutoff

private theoremₛ stacking_collect_collapse_trace_l
    {A H j Stack κ cutoff : M.Domain} (fn : Fn0_d A H j)
    (domains : ∀ x, M.mem x Stack → M.MemberSubset x κ → M.mem x A) :
    ∃ F D U, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F D U ∧
      (∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ) ∧
      M.IsPowerSetOf U cutoff ∧
      ∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y j ∧ ∀ t, M.mem t z ↔ M.mem t y ∧ M.mem t cutoff := by
  obtainₛ D,d := ⟪x ∈ Stack | x ⊆ κ⟫
  obtainₛ U,u := ⟪𝒫(cutoff)⟫
  obtainₛ F,graph,read := ⟪x ∈ D ↦ z ∈ U | ∃ y ∈ H, Rd_entry_d(x, y, j) ∧
    ∀ t, t ∈ z ↔ t ∈ y ∧ t ∈ cutoff⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x xD
    obtain ⟨xS,sub⟩ := (d x).mp xD
    obtain_dep ⟨y,yH,xy⟩ := fn.2.1 x (domains x xS sub)
    obtain_dep ⟨z,iz⟩ := KP.intersection_exists_d (ZF.modelsKP Z) y cutoff
    exact ⟨z,y,yH,xy,iz⟩
  case unique =>
    intro x xD z v hz hv
    obtain ⟨xS,sub⟩ := (d x).mp xD
    obtain_dep ⟨y,yH,xy,iz⟩ := hz
    obtain_dep ⟨w,wH,xw,iv⟩ := hv
    have eq := fn.2.2 x (domains x xS sub) y yH w wH xy xw
    subst w
    exact Z.1.eq_of_same_members z v fun t => (iz t).trans (iv t).symm
  case bound =>
    intro x z _ hz
    obtain_dep ⟨_,_,_,iz⟩ := hz
    exact (u z).mpr (fun t ht => ((iz t).mp ht).2)
  refine ⟨F,D,U,graph,d,u,fun x z => (read x z).trans ?_⟩
  refine ⟨?_,?_⟩
  · rintro ⟨xD,y,_,xy,iz⟩
    obtain ⟨xS,sub⟩ := (d x).mp xD
    exact ⟨xS,sub,y,xy,iz⟩
  · rintro ⟨xS,sub,y,xy,iz⟩
    exact ⟨(d x).mpr ⟨xS,sub⟩,y,(fn.bound_l xy).2,xy,iz⟩

/-- 源内指向 κ 的实际单射随 π 送到目标，给出传递栈像的 γ 大小界。
    同一张 π 的成员关系保持把所有 k 值放进这个传递容器。 -/
theoremₛ stacking_kunen_small_image_l
    {ω X Y π c d R S κ γ Stack k : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (edge : Rd_entry_d κ γ π) (stackX : M.mem Stack X) (trStack : M.TransitiveSet Stack)
    (small : ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f Stack κ)
    (agree : ∀ x, M.mem x Stack → ∀ y, Rd_entry_d x y k ↔ Rd_entry_d x y π) :
    ∃ Q F, M.mem Q Y ∧ M.mem F Y ∧ M.TransitiveSet Q ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) F Q γ ∧
      ∀ x, M.mem x Stack → ∀ y, Rd_entry_d x y k → M.mem y Q := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨Q,qY,sq⟩ := map.1.1.2.2 Stack stackX
  obtain_dep ⟨f,fX,hf⟩ := small
  obtain_dep ⟨g,gY,fg⟩ := map.1.1.2.2 f fX
  have trQ : M.TransitiveSet Q := by
    let σ : Formula 1 1 := Formula.isTransitive .newest
    let ρ : Env M 1 := ⟨fun _ => Stack,fun _ => Stack⟩
    let τ : Env M 1 := ⟨fun _ => Q,fun _ => Q⟩
    have move := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw trX trY src dst map σ
      (Formula.isTransitive_freeClosed _ rfl) (Formula.isTransitive_delta0 _) ρ τ (fun _ => sq)
    exact (Formula.satisfies_isTransitive_iff τ .newest).mp
      (move.mp ((Formula.satisfies_isTransitive_iff ρ .newest).mpr trStack))
  let ρ : Env M 3 := ⟨Fin.cases f (Fin.cases κ (fun _ => Stack)),fun _ => Stack⟩
  let τ : Env M 3 := ⟨Fin.cases g (Fin.cases γ (fun _ => Q)),fun _ => Q⟩
  let φ : Formula 1 3 := co_inj0_m (.bound 2) (.bound 1) .newest
  have move := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw trX trY src dst map φ
    (co_inj0_m_freeClosed _ _ _ rfl rfl rfl) (co_inj0_delta_l ..) ρ τ
    (Fin.cases fg (Fin.cases edge (fun _ => sq)))
  have known : Co_inj0_d Stack κ f := (co_inj0_iff_l kp).mpr hf
  have hg : Co_inj0_d Q γ g := (co_inj0_sat_l Z.1 τ (.bound 2) (.bound 1) .newest).mp
    (move.mp ((co_inj0_sat_l Z.1 ρ (.bound 2) (.bound 1) .newest).mpr known))
  exact ⟨Q,g,qY,gY,trQ,(co_inj0_iff_l kp).mp hg,
    fun x hx y xy => (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst ((agree x hx y).mp xy) sq).mp hx⟩

variable (C : M.Models ZFC)

/-- 从 k 的实际初等性构造坍塌认证及 F。栈的所有 k 值位于传递集合 Q，
    Q 的大小至多为 γ。因此同一限制保留 E ↾ κ 和每条栈上的派生行。 -/
theoremₛ stacking_kunen_collapse_cert_from_available_target_l
    {ω θ P T k κ γ cutoff Stack E Q p t R S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wP : M.mem ω P)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (γθ : M.mem γ θ)
    (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T) (trP : M.TransitiveSet P)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t T S) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p t P T k)
    (κγ : Rd_entry_d κ γ k) (above : M.mem ω γ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) γ) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) γ)
    (length : cutoff = γ ∨ M.mem cutoff γ)
    (hereditaryTarget : ∃ χ H, M.mem χ θ ∧ M.mem χ T ∧ M.mem H T ∧
      M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) χ γ ∧ H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) χ H)
    (closed : ∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f ω P → M.mem f P)
    (stackP : M.MemberSubset Stack P) (eStack : M.mem E Stack)
    (trQ : M.TransitiveSet Q) (qγ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Q γ)
    (images : ∀ x, M.mem x Stack → ∀ y, Rd_entry_d x y k → M.mem y Q) :
    ∃ F, Stacking_collapse_cert_d (ZFC.models_zf_l C) ω κ γ cutoff Stack E F ∧
      ∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a cutoff := by
  let kp := ZF.modelsKP (ZFC.models_zf_l C)
  obtain_dep ⟨χ,H,χθ,χT,HT,next,hH⟩ := hereditaryTarget
  obtain_dep ⟨_,A,trA,_,AH⟩ :=
    stacking_kunen_hereditary_preimage_l (ZFC.models_zf_l C) hw lim wθ hT trP src dst map κγ γθ χθ χT HT next hH
  have γχ := (next.2 γ strong.1.1).mpr
    (ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (fun _ h => h))
  have wχ := next.1.transitive γ γχ ω above
  have infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω γ :=
    ⟨strong.1,ZF.exists_inclusionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (strong.1.1.transitive ω above)⟩
  have regχ := ZFC.hartogs_regular_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C hw infinite next
  obtain_dep ⟨a,b,R₀,S₀,j,src₀,dst₀,hj,edge,read,_,closedA⟩ :=
    stacking_kunen_restrict_to_hereditary_l C wf hw wP trP
      (ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hT) trA src dst map AH κγ regχ wχ γχ hH closed
  have preserve (x y : M.Domain) (xS : M.mem x Stack) (xy : Rd_entry_d x y k) :
      Rd_entry_d x y j :=
    (read x y).mpr ⟨xy,(hH y).mpr (ZF.hmem_of_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) trQ (images x xS y xy) γχ qγ)⟩
  have included : M.MemberSubset Stack A := by
    intro x xS
    obtain_dep ⟨y,_,xy⟩ := map.1.1.2.2 x (stackP x xS)
    exact hj.1.1.input_mem_of_pairMember (preserve x y xS xy)
  have dom x (xS : M.mem x Stack) (_ : M.MemberSubset x κ) : M.mem x A := included x xS
  obtain_dep ⟨F,_,_,_,_,_,traces⟩ :=
    stacking_collect_collapse_trace_l (ZFC.models_zf_l C) (cutoff := cutoff) (fn0_of_function_l kp hj.1.1) dom
  refine ⟨F,⟨length,regular,fun _ _ h w => stacking_countable_power_below_l (ZFC.models_zf_l C) hw above strong h w,
    stacking_binary_power_sup_l (ZFC.models_zf_l C) strong,χ,A,H,a,b,R₀,S₀,j,next,hH,trA,included E eStack,
    edge,src₀,dst₀,hj,closedA,dom,traces⟩,fun x z => (traces x z).trans ?_⟩
  refine and_congr_right fun xS => and_congr_right fun _ => exists_congr fun y => and_congr_left ?_
  exact fun _ => ⟨fun xy => ((read x y).mp xy).1, preserve x y xS⟩

/-- 选择累计秩界时，用原见证构造定理取得同一个可用遗传目标。 -/
theoremₛ stacking_kunen_collapse_cert_l
    {ω θ P T k κ γ cutoff Stack E Q p t R S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wP : M.mem ω P)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (γθ : M.mem γ θ)
    (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T) (trP : M.TransitiveSet P)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t T S) (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p t P T k)
    (κγ : Rd_entry_d κ γ k) (above : M.mem ω γ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) γ) (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) γ)
    (length : cutoff = γ ∨ M.mem cutoff γ)
    (rankBound : ∀ χ, M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) χ γ →
      ∃ V μ, V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) χ V ∧ M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) V μ)
    (closed : ∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f ω P → M.mem f P)
    (stackP : M.MemberSubset Stack P) (eStack : M.mem E Stack)
    (trQ : M.TransitiveSet Q) (qγ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Q γ)
    (images : ∀ x, M.mem x Stack → ∀ y, Rd_entry_d x y k → M.mem y Q) :
    ∃ F, Stacking_collapse_cert_d (ZFC.models_zf_l C) ω κ γ cutoff Stack E F ∧
      ∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a cutoff := by
  exact stacking_kunen_collapse_cert_from_available_target_l C wf hw wP lim wθ γθ hT trP src dst map
    κγ above regular strong length (stacking_kunen_hereditary_target_l (ZFC.models_zf_l C) lim hT rankBound)
    closed stackP eStack trQ qγ images

/-- 以上见证同时认证较短的算子。实际新图等于把原图每一输出与 μ 相交。 -/
theoremₛ stacking_collapse_cert_truncate_l {ω κ γ cutoff μ Stack E F : M.Domain}
    (cert : Stacking_collapse_cert_d Z ω κ γ cutoff Stack E F)
    (short : μ = cutoff ∨ M.mem μ cutoff) :
    ∃ G, Stacking_collapse_cert_d Z ω κ γ μ Stack E G ∧
      ∀ x z, Rd_entry_d x z G ↔
        ∃ y, Rd_entry_d x y F ∧ ∀ t, M.mem t z ↔ M.mem t y ∧ M.mem t μ := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨len,regular,closed,binary,χ,A,H,a,b,R,S,j,next,hH,trA,eA,
    edge,left,right,hj,closedA,dom,old⟩ := cert
  have ordcutoff : M.IsOrdinal cutoff := len.elim
    (fun eq => eq.symm ▸ regular.isCardinal.1)
    (fun lt => regular.isCardinal.1.mem lt)
  have sub : M.MemberSubset μ cutoff := short.elim
    (fun eq => eq ▸ fun _ h => h)
    (fun lt => ordcutoff.transitive μ lt)
  have len' : μ = γ ∨ M.mem μ γ := by
    rcases short with same | lt
    · exact same.symm ▸ len
    · rcases len with eq | rel
      · exact .inr (eq ▸ lt)
      · exact .inr (regular.isCardinal.1.transitive cutoff rel μ lt)
  obtain_dep ⟨G,_,_,_,_,_,read⟩ :=
    stacking_collect_collapse_trace_l Z (cutoff := μ) (fn0_of_function_l kp hj.1.1) dom
  refine ⟨G,⟨len',regular,closed,binary,χ,A,H,a,b,R,S,j,next,hH,trA,eA,
    edge,left,right,hj,closedA,dom,read⟩,fun x z => (read x z).trans ?_⟩
  constructor
  · rintro ⟨xS,xκ,y,xy,iz⟩
    obtain_dep ⟨v,iv⟩ := KP.intersection_exists_d kp y cutoff
    refine ⟨v,(old x v).mpr ⟨xS,xκ,y,xy,iv⟩,fun t => (iz t).trans ?_⟩
    exact ⟨fun ⟨ty,tμ⟩ => ⟨(iv t).mpr ⟨ty,sub t tμ⟩,tμ⟩,
      fun ⟨tv,tμ⟩ => ⟨((iv t).mp tv).1,tμ⟩⟩
  · rintro ⟨v,xv,iz⟩
    obtain_dep ⟨xS,xκ,y,xy,iv⟩ := (old x v).mp xv
    refine ⟨xS,xκ,y,xy,fun t => (iz t).trans ?_⟩
    exact ⟨fun ⟨tv,tμ⟩ => ⟨((iv t).mp tv).1,tμ⟩,
      fun ⟨ty,tμ⟩ => ⟨(iv t).mpr ⟨ty,sub t tμ⟩,tμ⟩⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
