import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffImage
import YesMetaZFC.SetTheory.Ord.Code.Enumeration
import YesMetaZFC.SetTheory.TransitiveClosureImage

/-! # 共享实数与序数代码下的收益运输 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Model.Forcing.Internal
universe u v w

/-- 规范配对码在源中即可恢复两个坐标，进而在源中分离出实际收益。 -/
theoremₛ jp_code_pull_l {M : Structure.{u}} {N : Structure.{v}}
    (hM : M.Models ZF) (hN : N.Models ZF)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {φ : Formula 1 4} (hc : φ.FreeClosed) {S B a c : M.Domain} {A : N.Domain}
    (present : Jp_d (kp_pair_l (ZF.modelsKP hN)) φ (e S) (e B) (e a) (e c) A) :
    ∃ A₀, Jp_d (kp_pair_l (ZF.modelsKP hM)) φ S B a c A₀ ∧ e A₀ = A := by
  let kM := ZF.modelsKP hM
  let kN := ZF.modelsKP hN
  obtain_dep ⟨γ,q,U,code,layer,hB,ha,hq,members⟩ := present
  have ord := oc_pair_types_l (kp_pair_l kN) hN code
  have bounded := oc_pair_coord_l hN code
  have lift {x : N.Domain} (ox : N.IsOrdinal x) (bound : N.MemberSubset x (e c)) :
      ∃ y : M.Domain, M.IsOrdinal y ∧ e y = x := by
    rcases KP.ordinal_trichotomy_l kN ox ord.2.2 with eq | lt | gt
    · exact ⟨c,(image_ordinal_kp_iff_l e ei ef kM kN).mpr (eq ▸ ox),eq.symm⟩
    · obtain ⟨y,_,eq⟩ := (ef c x).mp lt
      exact ⟨y,(image_ordinal_kp_iff_l e ei ef kM kN).mpr (eq.symm ▸ ox),eq⟩
    · exact (ox.wellOrder.linear.irrefl (e c) gt (bound (e c) gt)).elim
  obtain ⟨γ₀,oγ,eγ⟩ := lift ord.1 bounded.1
  obtain ⟨q₀,oq,eq⟩ := lift ord.2.1 bounded.2
  rw [← eγ, ← eq] at code
  rw [← eγ] at layer
  rw [← eq] at hq members
  have values : Jp_value_d φ (e B) (e a) (e q₀) U A :=
    ⟨fun y hy => ((members y).mp hy).1,
      fun y hy => (members y).trans (and_iff_right hy)⟩
  obtain ⟨c₀,A₀,original,code_image,payoff_image⟩ :=
    jp_pull_l hM hN e ei ef hc oγ oq code layer hB ha hq values
  have same_code : c₀ = c := ei code_image
  exact ⟨A₀,same_code ▸ original,payoff_image⟩

/-- 两个背景模型识别同一实数载体、实数参数与序数代码时，另一背景的
    `L(ℝ)` 中有同一个收益。这里只在实际产生的相对层上求公式真值。 -/
theoremₛ jp_common_real_payoff_l {M : Structure.{u}} {N : Structure.{v}} {D : Structure.{w}}
    (hM : M.Models ZF) (hN : N.Models ZF) (hD : D.Models ZF)
    (e : M.Domain → D.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, D.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    (f : N.Domain → D.Domain) (fi : Function.Injective f)
    (ff : ∀ a y, D.mem y (f a) ↔ ∃ b, N.mem b a ∧ f b = y)
    {φ : Formula 1 4} (hc : φ.FreeClosed)
    {ω B S a c A : M.Domain} {ν C T b d : N.Domain}
    (leftSeed : Lr_seed_d hM ω B S) (rightSeed : Lr_seed_d hN ν C T)
    (base : e B = f C) (param : e a = f b) (index : e c = f d) (real : N.mem b C)
    (present : Jp_d (kp_pair_l (ZF.modelsKP hM)) φ S B a c A) :
    ∃ A', Lr_d hN A' ∧ Jp_d (kp_pair_l (ZF.modelsKP hN)) φ T C b d A' ∧ f A' = e A := by
  let kN := ZF.models_kpi_l hN
  let kD := ZF.models_kpi_l hD
  have leftTc := Tc_d.image_l (ZF.models_kpi_l hM) kD e ei ef leftSeed.2
  have rightTc := Tc_d.image_l kN kD f fi ff rightSeed.2
  rw [base] at leftTc
  have sameSeed := tc_unique_l hD.1 leftTc rightTc
  have moved : Jp_d (kp_pair_l (ZF.modelsKP hD)) φ (f T) (f C) (f b) (f d) (e A) := by
    simpa only [sameSeed,base,param,index] using present.image_l hM hD e ei ef hc
  have od : N.IsOrdinal d :=
    (image_ordinal_kp_iff_l f fi ff (ZF.modelsKP hN) (ZF.modelsKP hD)).mpr (moved.ordinal_l hD)
  let L := la_model_l T kN
  have tr : N.TransitiveSet T := rightSeed.2.1
  have zL : L.Models ZF := la_model_zf_l T hN tr
  have inC : La_d T C := la_transitive_l T kN tr (la_seed_l T kN) rightSeed.2.2.1
  let s₀ : L.Domain := ⟨T,la_seed_l T kN⟩
  let C₀ : L.Domain := ⟨C,inC⟩
  let b₀ : L.Domain := ⟨b,la_transitive_l T kN tr inC real⟩
  let d₀ : L.Domain := ⟨d,la_ordinal_l T kN tr od⟩
  let g : L.Domain → D.Domain := fun x => f x.val
  have gi : Function.Injective g := fun _ _ eq => Subtype.ext (fi eq)
  have gf (x : L.Domain) (y : D.Domain) : D.mem y (g x) ↔ ∃ z : L.Domain, L.mem z x ∧ g z = y := by
    constructor
    · intro hy
      obtain ⟨z,hz,eq⟩ := (ff x.val y).mp hy
      exact ⟨⟨z,la_transitive_l T kN tr x.property hz⟩,hz,eq⟩
    · rintro ⟨z,hz,eq⟩
      exact (ff x.val y).mpr ⟨z.val,hz,eq⟩
  obtain ⟨X,pulled,same⟩ := jp_code_pull_l zL hD g gi gf hc
    (S := s₀) (B := C₀) (a := b₀) (c := d₀) moved
  have outward := pulled.image_l zL hN (Subtype.val : L.Domain → N.Domain)
    (fun _ _ eq => Subtype.ext eq) (la_full_l T kN tr) hc
  exact ⟨X.val,(lr_iff_l hN rightSeed X.val).mpr X.property,outward,same⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
