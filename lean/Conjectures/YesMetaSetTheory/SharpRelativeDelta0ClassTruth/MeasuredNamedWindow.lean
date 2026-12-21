import YesMetaZFC.Model.SetTheory.EM.BlueprintImage
import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredHistoryAndEmbeddings.FiniteRelativeMeasuredReal
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.CofinalTarget
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeEMReal
import Conjectures.YesMetaSetTheory.SharpLrealNormalDiagonalOrbitCode.NormalUltrapowerDiagonal

/-! # 同一正规测度的实际命名目标层 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 目标层、尾列、位和全类移位共用同一次正规超幂坍塌。 -/
structure Sharp_relative_measured_window_m {ω κ U a : M.Domain}
    (source : Sharp_relative_measured_source_m Z ω κ U a) where
  image : M.Domain → M.Domain
  delta : ∀ {n : Nat} (φ : Formula 1 n), φ.FreeClosed → φ.IsDelta0 → ∀ ρ : Env M n,
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l image ρ) φ
  diagonal : ∀ x, Nu_diagonal_value_d Z source.measure.ultra x (image x)
  critical_move : M.mem κ (image κ)
  critical_in_window : M.mem κ (image source.H)
  fixed_below : ∀ x, M.mem x κ → image x = x
  fixed_natural : ∀ x, M.mem x ω → image x = x
  fixed_name : image a = a
  fixed_code : image source.D = source.D
  index : M.IsOrdinal (image source.α)
  layer : Ja_value_d a (image source.α) (image source.X)
  height : Ra_height_d (image κ) (image source.X)
  inside : M.MemberSubset (image source.H) (image source.X)
  name_mem : M.mem a (image source.X)
  enumeration : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) (image source.E) (image κ) (image source.H)
  increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) (image source.E) (image κ)
  shift : (ja_model_l Z a).Domain → (ja_model_l Z a).Domain
  elementary : Pe_d (M := ja_model_l Z a) (N := ja_model_l Z a) shift
  action : ∀ x, (shift x).val = image x.val

namespace Sharp_relative_measured_window_m

variable {Z} {ω κ U a : M.Domain} {source : Sharp_relative_measured_source_m Z ω κ U a}
  (window : Sharp_relative_measured_window_m Z source)

/-- 同一背景映射也读取原枚举行。 -/
theoremₛ row_image_l {j x : M.Domain} (edge : Rd_entry_d j x source.E) :
    Rd_entry_d (window.image j) (window.image x) (window.image source.E) := by
  let ρ : Env M 3 := ⟨Fin.cases j (Fin.cases x (fun _ => source.E)), fun _ => a⟩
  let j₀ : Term 3 := .newest
  let x₀ : Term 3 := .bound 1
  let E₀ : Term 3 := .bound 2
  exact (rd_entry0_sat_l Z.1 (image_env_l window.image ρ) j₀ x₀ E₀).mp
    ((window.delta (rd_entry0_m j₀ x₀ E₀) (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)
      (rd_entry0_delta_l _ _ _) ρ).mp ((rd_entry0_sat_l Z.1 ρ j₀ x₀ E₀).mpr edge))

/-- 原枚举正是移位枚举在原极限长度上的实际限制。 -/
theoremₛ enumeration_prefix_l : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) source.E (window.image source.E) κ := by
  let old := source.enumeration.1.1
  let new := window.enumeration.1.1
  have lift {j x : M.Domain} (row : Rd_entry_d j x source.E) :
      Rd_entry_d j x (window.image source.E) := by
    have jκ := old.input_mem_of_pairMember row
    have xκ := source.measure.ultra.1.1 source.H source.large x (old.output_mem_of_pairMember row)
    simpa only [window.fixed_below j jκ, window.fixed_below x xκ] using window.row_image_l row
  refine ⟨old.1.1, fun j x => ⟨fun row => ⟨old.input_mem_of_pairMember row, lift row⟩, ?_⟩⟩
  rintro ⟨hj, row⟩
  obtain ⟨y, _, jy⟩ := old.2.2 j hj
  exact (new.1.2 j y x (lift jy) row) ▸ jy

/-- 正规测度的种子在目标尾列中有一个由原枚举之像计算的唯一指标。 -/
theoremₛ critical_row_l :
    ∃ j, M.mem j (window.image κ) ∧ Rd_entry_d j κ (window.image source.E) ∧
      ∀ k, Rd_entry_d k κ (window.image source.E) → k = j := by
  obtain ⟨j, hj, row⟩ := window.enumeration.2 κ window.critical_in_window
  exact ⟨j, hj, row, fun k hk => window.enumeration.1.2 k j κ hk row⟩

theoremₛ member_image_l (x y : M.Domain) : M.mem x y ↔ M.mem (window.image x) (window.image y) := by
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
  let φ : Formula 1 2 := .mem .newest (.bound 1)
  have closed : φ.FreeClosed := by simp [φ, Definitional.Formula.FreeClosed]
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((window.delta φ closed (.mem ..) ρ).trans
      (Formula.satisfies_mem_iff (image_env_l window.image ρ) .newest (.bound 1)))

/-- 移位尾列的 κ 行正好是正规种子 κ。先用原极限初段，再用值域的一一对应。 -/
theoremₛ critical_at_index_l : Rd_entry_d κ κ (window.image source.E) := by
  obtain ⟨j, hj, row, unique⟩ := window.critical_row_l
  let old := source.enumeration.1.1
  let new := window.enumeration.1.1
  have oκ := source.limit.1
  have oj := window.increasing.1.1.1.mem hj
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oj oκ with e | jκ | κj
  · exact e ▸ row
  · obtain ⟨x, hx, jx⟩ := old.2.2 j jκ
    have xκ := source.measure.ultra.1.1 source.H source.large x hx
    have move := ((window.enumeration_prefix_l.2 j x).mp jx).2
    have eq := new.1.2 j x κ move row
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (eq ▸ xκ)).elim
  · obtain ⟨x, hx, κx⟩ := new.2.2 κ window.critical_move
    have xκ := window.increasing.2 κ window.critical_move j hj κj x κ κx row
    have orig : M.mem x source.H :=
      (window.member_image_l x source.H).mpr ((window.fixed_below x xκ).symm ▸ hx)
    obtain ⟨k, hk, kx⟩ := source.enumeration.2 x orig
    have move := ((window.enumeration_prefix_l.2 k x).mp kx).2
    have eq := window.enumeration.1.2 k κ x move κx
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (eq ▸ hk)).elim

end Sharp_relative_measured_window_m

variable (C : M.Models ZFC)

/-- 由原正规测度产生实际相对层及命名全类的同一个像。 -/
theoremₛ Sharp_relative_measured_source_m.normal_window_l {ω κ U a : M.Domain}
    (source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a) (above : M.mem ω κ) :
    Nonempty (Sharp_relative_measured_window_m (ZFC.models_zf_l C) source) := by
  let Z := (ZFC.models_zf_l C)
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  let Q := nu_structure_l I source.measure.ultra.1 Z
  let W : Q.Models ZF := ZFC.models_zf_l (nu_models_zfc_l C source.measure.ultra)
  let KQ := ZF.modelsKP W
  let IQ := kp_pair_l KQ
  obtain ⟨V, rank⟩ := ZF.v_exists_l I Z source.limit.1
  obtain ⟨i, j, elem, inj, full, cofinal, fixed, moved, diagonal, seeded⟩ :=
    nu_normal_collapsed_diagonal_read_l C source.measure.ultra source.omega above source.limit.1
      source.measure.nonprincipal source.measure.complete source.measure.normal rank
  let f (x : M.Domain) := i (j x)
  have delta {n : Nat} (φ : Formula 1 n) (hφ : φ.FreeClosed) (dφ : φ.IsDelta0) (ρ : Env M n) :
      Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (M := M) (N := M) f ρ) φ :=
    (elem φ hφ ρ).trans (delta0_image_l i inj full dφ (image_env_l j ρ))
  have inRank := ZF.v_ordinal_mem_l I Z rank above
  have fixedBelow (x : M.Domain) (hx : M.mem x κ) : f x = x :=
    fixed x (ZF.v_ordinal_mem_l I Z rank hx)
  have fixedName : f a = a := fixed a (v_subset_mem_l I rank inRank source.real)
  have fixedCode : f source.D = source.D :=
    fixed source.D (v_subset_mem_l I rank inRank (fun x hx => ((source.code x).mp hx).1))
  let ρ : Env M 6 := ⟨fun k => [a, source.α, source.X, κ, source.H, source.E].get k, fun _ => a⟩
  let η := image_env_l j ρ
  have transfer {φ : Formula 1 6} (closed : φ.FreeClosed) (truth : Formula.satisfies ρ φ) :
      Formula.satisfies η φ := (elem φ closed ρ).mp truth
  have rawIndex : Q.IsOrdinal (j source.α) :=
    (KP.ord0_sat_l KQ η (.bound 1)).mp (transfer (KP.ord0_m_freeClosed _ rfl)
      ((KP.ord0_sat_l K ρ (.bound 1)).mpr source.index_ordinal))
  have rawLayer : Ja_value_d (M := Q) (j a) (j source.α) (j source.X) :=
    (ja_value_sat_l η .newest (.bound 1) (.bound 2)).mp
      (transfer (ja_value_m_freeClosed _ _ _ rfl rfl rfl)
        ((ja_value_sat_l ρ .newest (.bound 1) (.bound 2)).mpr source.layer))
  have level : Ja_value_d a (f source.α) (f source.X) := by
    have h : Ja_value_d (f a) (f source.α) (f source.X) :=
      Ja_value_d.image_l i inj full rawLayer
    exact Eq.mp (congrArg (fun A : M.Domain => Ja_value_d A (f source.α) (f source.X)) fixedName) h
  have rawHeight : Ra_height_d (M := Q) (j κ) (j source.X) :=
    (ra_height_sat_l KQ η (.bound 3) (.bound 2)).mp
      (transfer (ra_height_m_freeClosed _ _ rfl rfl)
        ((ra_height_sat_l K ρ (.bound 3) (.bound 2)).mpr source.height))
  have rawBij : Q.IsSetBijectionFromTo IQ (j source.E) (j κ) (j source.H) :=
    (Formula.satisfies_isBijectionFromTo_iff IQ W.1 η (.bound 5) (.bound 3) (.bound 4)).mp
      (transfer (Formula.isBijectionFromTo_freeClosed kpair_convention_l _ _ _ rfl rfl rfl)
        ((Formula.satisfies_isBijectionFromTo_iff I Z.1 ρ (.bound 5) (.bound 3) (.bound 4)).mpr
          source.enumeration))
  have rawInc : Q.IsIncreasingOrdinalSequence IQ (j source.E) (j κ) :=
    (Formula.satisfies_isIncreasingOrdinalSequence_iff IQ W.1 η (.bound 5) (.bound 3)).mp
      (transfer (Formula.isIncreasingOrdinalSequence_freeClosed kpair_convention_l _ _ rfl rfl)
        ((Formula.satisfies_isIncreasingOrdinalSequence_iff I Z.1 ρ (.bound 5) (.bound 3)).mpr
          source.increasing))
  have iOrd {x : Q.Domain} : Q.IsOrdinal x ↔ M.IsOrdinal (i x) :=
    KP.kp_ord_image_l KQ K i inj full
  have iMem {x y : Q.Domain} : M.mem (i x) (i y) ↔ Q.mem x y :=
    KP.kp_mem_image_l i inj full
  have height : Ra_height_d (f κ) (f source.X) := by
    intro x
    constructor
    · intro hx
      obtain ⟨q, hq, rfl⟩ := (full (j κ) x).mp hx
      exact ⟨iMem.mpr ((rawHeight q).mp hq).1, iOrd.mp ((rawHeight q).mp hq).2⟩
    · rintro ⟨hx, ox⟩
      obtain ⟨q, hq, rfl⟩ := (full (j source.X) x).mp hx
      exact iMem.mpr ((rawHeight q).mpr ⟨hq, iOrd.mpr ox⟩)
  have rawOrd (x : Q.Domain) (hx : Q.mem x (j source.H)) : Q.IsOrdinal x := by
    obtain ⟨s, hs, row⟩ := rawBij.2 x hx
    exact rawInc.1.2 s hs x row
  have inside : M.MemberSubset (f source.H) (f source.X) := by
    have cap := source.measure.ultra.1.1 source.H source.large
    have sub : M.MemberSubset source.H source.X := fun x hx => ((source.height x).mp (cap x hx)).1
    let φ := Formula.subset (.bound 4 : Term 6) (.bound 2)
    exact (Formula.satisfies_subset_iff (image_env_l f ρ) (.bound 4) (.bound 2)).mp
      ((delta φ (by simp [φ, Formula.subset, Definitional.Formula.FreeClosed]) (.atom ..) ρ).mp
        ((Formula.satisfies_subset_iff ρ (.bound 4) (.bound 2)).mpr sub))
  have nameM : M.mem a (f source.X) := by
    let φ : Formula 1 6 := .mem .newest (.bound 2)
    have closed : φ.FreeClosed := by simp [φ, Definitional.Formula.FreeClosed]
    have member : M.mem (f a) (f source.X) :=
      (Formula.satisfies_mem_iff (image_env_l f ρ) .newest (.bound 2)).mp
        ((delta φ closed (.mem ..) ρ).mp
          ((Formula.satisfies_mem_iff ρ .newest (.bound 2)).mpr source.name_mem))
    exact Eq.mp (congrArg (fun A : M.Domain => M.mem A (f source.X)) fixedName) member
  obtain ⟨r, er, rVal⟩ := sharp_ja_elementary_l Z W j elem a
  obtain ⟨k, ek, _, kVal⟩ := sharp_ja_cofinal_inclusion_l Z W i inj full cofinal fixedName
  let shift (x : (ja_model_l Z a).Domain) := k (r x)
  have elementary : Pe_d (M := ja_model_l Z a) (N := ja_model_l Z a) shift := by
    intro n φ closed τ
    exact (er φ closed τ).trans (ek φ closed (image_env_l r τ))
  exact ⟨{
    image := f
    delta := delta
    diagonal := diagonal
    critical_move := moved
    critical_in_window := seeded source.H source.large
    fixed_below := fixedBelow
    fixed_natural := fun x hx => fixedBelow x (source.limit.1.transitive ω above x hx)
    fixed_name := fixedName
    fixed_code := fixedCode
    index := iOrd.mp rawIndex
    layer := level
    height := height
    inside := inside
    name_mem := nameM
    enumeration := KP.kp_bijection_image_l KQ K i inj full rawBij
    increasing := (bp_inc_image_l W Z i inj full rawBij.1.1 rawInc.1.1.1 rawOrd).mp rawInc
    shift := shift
    elementary := elementary
    action := fun x => (kVal (r x)).trans (congrArg i (rVal x))
  }⟩

end YesMetaZFC.SetTheory.InnerModel
