import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.Existence
import YesMetaZFC.Model.SetTheory.TransitiveImage
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 同一背景 HOD 的参数映射

将 `N` 中的对象沿实际传递包含送回 `V`。两边 HOD 的集合相等时，
该包含在 HOD 上给出满射的隶属同构。背景初等映射在此识别前后使用同一参数像。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (ZN : N.Models ZF)

/-- HOD 的背景限制与传递包含分别解释参数的原像和陪域识别。 -/
structure HodCommonDomain_d (f : M.Domain → N.Domain) (i : N.Domain → M.Domain)
    (r : ((hod_model_l Z)).Domain → ((hod_model_l ZN)).Domain) (k : ((hod_model_l ZN)).Domain → ((hod_model_l Z)).Domain) : Prop where
  restrictElementary : Pe_d r
  identifyElementary : Pe_d k
  identifyBijective : Function.Injective k ∧ Function.Surjective k
  restrictValue : ∀ x, (r x).val = f x.val
  identifyValue : ∀ x, (k x).val = i x.val

/-- `HOD^V = HOD^N` 沿传递包含诱导的映射保持和反映所有带 HOD 参数的公式。 -/
theorem sharp4HOD_common_domain_l (f : M.Domain → N.Domain) (elem : Pe_d f)
    (i : N.Domain → M.Domain) (inj : Function.Injective i)
    (full : ∀ a x, M.mem x (i a) ↔ ∃ b, N.mem b a ∧ i b = x)
    (equalHod : ∀ x : M.Domain, Hod_d x ↔
      ∃ y : N.Domain, Hod_d y ∧ i y = x) :
    ∃ (r : ((hod_model_l Z)).Domain → ((hod_model_l ZN)).Domain) (k : ((hod_model_l ZN)).Domain → ((hod_model_l Z)).Domain),
      HodCommonDomain_d Z ZN f i r k := by
  obtain ⟨r, rElem, rValue⟩ := sharp4HOD_restriction_l Z ZN f elem
  let k (x : ((hod_model_l ZN)).Domain) : ((hod_model_l Z)).Domain :=
    ⟨i x.val, (equalHod (i x.val)).mpr ⟨x.val, x.property, rfl⟩⟩
  have onto : Function.Surjective k := by
    intro x
    obtain ⟨y, hY, eq⟩ := (equalHod x.val).mp x.property
    exact ⟨⟨y, hY⟩, Subtype.ext eq⟩
  have one : Function.Injective k := by
    intro x y eq
    exact Subtype.ext (inj (congrArg (fun z : ((hod_model_l Z)).Domain => z.val) eq))
  have mem (x y : ((hod_model_l ZN)).Domain) : ((hod_model_l ZN)).mem x y ↔ ((hod_model_l Z)).mem (k x) (k y) :=
    (KP.kp_mem_image_l i inj full (x := x.val) (a := y.val)).symm
  have kElem : Pe_d k := by
    intro n φ _ ρ
    exact formula_image_l k onto mem φ ρ
  exact ⟨r, k, rElem, kElem, ⟨one, onto⟩, rValue, fun _ => rfl⟩

/-- 在源 HOD 给参数、在目标 HOD 取原映射的像，再在共同 HOD 读取同一公式。 -/
theorem HodCommonDomain_d.formula_l {f : M.Domain → N.Domain} {i : N.Domain → M.Domain}
    {r : ((hod_model_l Z)).Domain → ((hod_model_l ZN)).Domain} {k : ((hod_model_l ZN)).Domain → ((hod_model_l Z)).Domain}
    (common : HodCommonDomain_d Z ZN f i r k) {n : Nat}
    (φ : Formula 1 n) (closed : φ.FreeClosed) (ρ : Env ((hod_model_l Z)) n) :
    (Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l r ρ) φ) ∧
    (Formula.satisfies (image_env_l r ρ) φ ↔
      Formula.satisfies (image_env_l (k ∘ r) ρ) φ) :=
  ⟨common.restrictElementary φ closed ρ, common.identifyElementary φ closed (image_env_l r ρ)⟩

/-- 同一 HOD 自嵌入逐点取背景原映射的对象像。 -/
theorem HodCommonDomain_d.value_l {f : M.Domain → N.Domain} {i : N.Domain → M.Domain}
    {r : ((hod_model_l Z)).Domain → ((hod_model_l ZN)).Domain} {k : ((hod_model_l ZN)).Domain → ((hod_model_l Z)).Domain}
    (common : HodCommonDomain_d Z ZN f i r k) (x : ((hod_model_l Z)).Domain) :
    ((k ∘ r) x).val = i (f x.val) :=
  (common.identifyValue (r x)).trans (congrArg i (common.restrictValue x))

/-- 背景元素经过原初等映射时的隶属读回。 -/
theorem hod_background_elementary_mem_l {f : M.Domain → N.Domain} (elem : Pe_d f)
    (x y : M.Domain) : M.mem x y ↔ N.mem (f x) (f y) := by
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => y⟩
  let φ : Formula 1 2 := .mem .newest (.bound 1)
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((elem φ ⟨rfl, rfl⟩ ρ).trans
      (Formula.satisfies_mem_iff (image_env_l f ρ) .newest (.bound 1)))

include Z ZN in
/-- 在良基背景上，传递包含把原嵌入的实数像识别为同一个实际自然数子集。 -/
theorem sharp4HOD_common_real_image_l (wf : WellFounded M.mem)
    (f : M.Domain → N.Domain) (elem : Pe_d f) (i : N.Domain → M.Domain)
    (inj : Function.Injective i)
    (full : ∀ a x, M.mem x (i a) ↔ ∃ b, N.mem b a ∧ i b = x)
    {ω D : M.Domain} (hw : M.IsOmega ω) (sub : M.MemberSubset D ω) :
    N.IsOmega (f ω) ∧ N.MemberSubset (f D) (f ω) ∧ i (f D) = D := by
  let η : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  have hwN : N.IsOmega (f ω) :=
    (Formula.satisfies_isOmega_iff (image_env_l f η) .newest).mp
      ((elem (Formula.isOmega .newest) (Formula.isOmega_freeClosed _ rfl) η).mp
        ((Formula.satisfies_isOmega_iff η .newest).mpr hw))
  have omegaEq : i (f ω) = ω :=
    KP.kp_omega_image_eq_l (ZF.modelsKP ZN) (ZF.modelsKP Z) i inj full hwN hw
  let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => D), fun _ => D⟩
  let φ : Formula 1 2 := Formula.subset (.bound 1) .newest
  have cl : φ.FreeClosed := (Formula.subset_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩
  have source : Formula.satisfies ρ φ ↔ M.MemberSubset D ω :=
    Formula.satisfies_subset_iff ρ (.bound 1) .newest
  have target : Formula.satisfies (image_env_l f ρ) φ ↔ N.MemberSubset (f D) (f ω) :=
    Formula.satisfies_subset_iff (image_env_l f ρ) (.bound 1) .newest
  have subN := target.mp ((elem φ cl ρ).mp (source.mpr sub))
  have fix (b : M.Domain) (bw : M.mem b ω) : i (f b) = b := by
    obtain ⟨n, num⟩ := std_of_acc_l (ZF.modelsKP Z) hw (wf.apply b) bw
    let σ : Env M 1 := ⟨fun _ => b, fun _ => b⟩
    let τ := image_env_l f σ
    have inN : Formula.satisfies τ (num0_m n .newest) :=
      (elem (num0_m n .newest) (num0_closed_l n .newest rfl) σ).mp
        ((num0_sat_l Z.1 n σ .newest).mpr num)
    have inM : Num_d n (i (f b)) :=
      (num0_sat_l Z.1 n (image_env_l i τ) .newest).mp
        ((delta0_image_l i inj full (num0_delta_l n .newest) τ).mp inN)
    exact num_unique_l Z.1 inM num
  refine ⟨hwN, subN, Z.1.eq_of_same_members (i (f D)) D (fun x => ⟨?_, ?_⟩)⟩
  · intro hx
    obtain ⟨y, hy, yx⟩ := (full (f D) x).mp hx
    have xw : M.mem x ω := omegaEq ▸ (full (f ω) x).mpr ⟨y, subN y hy, yx⟩
    have eq : f x = y := inj ((fix x xw).trans yx.symm)
    exact (hod_background_elementary_mem_l elem x D).mpr (eq.symm ▸ hy)
  · intro hx
    exact (full (f D) x).mpr ⟨f x, (hod_background_elementary_mem_l elem x D).mp hx, fix x (sub x hx)⟩

end YesMetaZFC.SetTheory.InnerModel
