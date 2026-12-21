import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceDelta
import YesMetaZFC.SetTheory.InnerModel.Separation.Enclosure

/-! # Stacking 真截点处短嵌入的扩张子谓词

沿短长坍塌的因子回拉长目标的谓词。长嵌入搬运源谓词的局部迹，
交换图使同一张短嵌入搬运回拉谓词的迹。若该回拉与 W 的共同
被动初段相合，便得到 Lemma 2.12 所用的带谓词 Σ₀ 图。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ stacking_short_s0_of_cuts_l
    {A E V B a c R d S p : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A) (trV : M.TransitiveSet V)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A E R) (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) d V B S)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) p A V)
    (delta : ∀ {n} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed →
      ∀ (ρ σ : Env M n),
        (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) p) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ))
    (cuts : ∀ {U U' C C'}, Rd_entry_d U U' p → Rd_entry_d C C' p →
      Ra_cut_d E U C → Ra_cut_d B U' C') :
    Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S p src.1 dst.1 := by
  let k := ZF.modelsKP Z
  let L := ZF.models_kpi_l Z
  have trA := ja_value_trans_l L lev
  have cl := ja_value_closed_l L oa lev
  have transitive {x y} (xy : Rd_entry_d x y p) (tx : M.TransitiveSet x) :
      M.TransitiveSet y := by
    let φ := Formula.isTransitive (.newest : Term 1)
    let ρ (t : M.Domain) : Env M 1 := ⟨fun _ => t, fun _ => t⟩
    have shift := delta (φ := φ) (Formula.isTransitive_delta0 _)
      (Formula.isTransitive_freeClosed _ rfl) (ρ x) (ρ y) (fun _ => xy)
    exact (Formula.satisfies_isTransitive_iff ..).mp
      (shift.mp ((Formula.satisfies_isTransitive_iff ..).mpr tx))
  have member {x y u v} (xy : Rd_entry_d x y p) (uv : Rd_entry_d u v p) :
      M.mem x u ↔ M.mem y v := by
    let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
    have shift := delta (φ := .mem .newest (.bound 1)) (.mem ..)
      (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed])
      (ρ x u) (ρ y v) (Fin.cases xy (fun _ => uv))
    rw [Formula.satisfies_mem_iff, Formula.satisfies_mem_iff] at shift
    exact shift
  refine ⟨inj, ?_⟩
  intro n φ cp dp ρ σ par
  obtain_dep ⟨x, xA⟩ := src.1.2.1
  obtain_dep ⟨T, tA, trT, _⟩ := ja_transitive_enclosure_l Z lev xA
  let values (i : Fin n) := (ρ.bound i).val
  obtain_dep ⟨U, uA, trU, _, all⟩ := rd_finite_enclosed_l k cl.1 tA trT
    (List.ofFn values) (by
      intro y hy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      exact ja_transitive_enclosure_l Z lev (ρ.bound i).property)
  obtain_dep ⟨U', _, uu⟩ := inj.1.2.2 U uA
  obtain_dep ⟨C, cut⟩ := ra_cut_exists_l k E U
  obtain_dep ⟨C', _, cc⟩ := inj.1.2.2 C (cl.2 U uA C cut)
  have inside i := all (values i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have trU' := transitive uu trU
  have cut' := cuts uu cc cut
  obtain_dep ⟨ψ, dψ, cψ, read⟩ :=
    pr_trace_delta_l (kp_pair_l (ZF.modelsKP Z)) dp cp (m := n+1) Fin.succ .newest rfl
  let ξ : Env M (n+1) := ⟨Fin.cases C values, fun _ => C⟩
  let ζ : Env M (n+1) := ⟨Fin.cases C' (fun i => (σ.bound i).val), fun _ => C'⟩
  have left := read k src trA trU ρ ξ (fun i => ⟨rfl, inside i⟩)
    (fun t ht => (((ra_cut_iff_l.mp cut) t).trans (and_iff_right ht)).symm)
  have right := read k dst trV trU' σ ζ
    (fun i => ⟨rfl, (member (par i) uu).mp (inside i)⟩)
    (fun t ht => (((ra_cut_iff_l.mp cut') t).trans (and_iff_right ht)).symm)
  exact left.trans ((delta dψ cψ ξ ζ (Fin.cases cc par)).trans right.symm)

private theoremₛ stacking_pullback_cuts_l
    {A E V T C B c R d S p q e : M.Domain}
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A E R) (full : Spred_d (kp_pair_l (ZF.modelsKP Z)) d T C S)
    (qMap : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S q src.1 full.1)
    (trA : M.TransitiveSet A) (trV : M.TransitiveSet V) (trT : M.TransitiveSet T)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) p A V) (factor : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e V T)
    (commute : ∀ {x u v}, Rd_entry_d x u p → Rd_entry_d x v q → Rd_entry_d u v e)
    (eMem : ∀ {x u y v}, Rd_entry_d x y e → Rd_entry_d u v e → (M.mem x u ↔ M.mem y v))
    (trace : ∀ x y, Rd_entry_d x y e → (M.mem x B ↔ M.mem y C))
    {U U' D D' : M.Domain} (uu : Rd_entry_d U U' p) (dd : Rd_entry_d D D' p)
    (cut : Ra_cut_d E U D) : Ra_cut_d B U' D' := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨u, _, uq⟩ := qMap.inject.1.2.2 U (inj.1.input_mem_of_pairMember uu)
  obtain_dep ⟨d', _, dq⟩ := qMap.inject.1.2.2 D (inj.1.input_mem_of_pairMember dd)
  have ue := commute uu uq
  have de := commute dd dq
  have long := (qMap.cut_l (kp_pair_l (ZF.modelsKP Z)) k src full trA trT uq dq).mp cut
  have point {t} (ht : M.mem t V) : M.mem t D' ↔ M.mem t U' ∧ M.mem t B := by
    obtain_dep ⟨v, _, tv⟩ := factor.1.2.2 t ht
    exact (eMem tv de).trans (((ra_cut_iff_l.mp long) v).trans
      (and_congr (eMem tv ue).symm (trace t v tv).symm))
  refine ra_cut_iff_l.mpr (fun t => ⟨?_, ?_⟩)
  · intro ht
    exact (point (trV D' (inj.1.output_mem_of_pairMember dd) t ht)).mp ht
  · intro ht
    exact (point (trV U' (inj.1.output_mem_of_pairMember uu) t ht.1)).mpr ht

/-- 由长嵌入与因子的交换式推出短嵌入保持实际回拉谓词的有界公式。 -/
theoremₛ stacking_short_predicate_pullback_l
    {A E V T C a c R d S p q e : M.Domain}
    (oa : M.IsOrdinal a) (lev : Ja_value_d E a A)
    (trV : M.TransitiveSet V) (trT : M.TransitiveSet T)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A E R) (full : Spred_d (kp_pair_l (ZF.modelsKP Z)) d T C S)
    (qMap : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S q src.1 full.1)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) p A V) (factor : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e V T)
    (commute : ∀ {x u v}, Rd_entry_d x u p → Rd_entry_d x v q → Rd_entry_d u v e)
    (eMem : ∀ {x u y v}, Rd_entry_d x y e → Rd_entry_d u v e → (M.mem x u ↔ M.mem y v))
    (delta : ∀ {n} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed →
      ∀ (ρ σ : Env M n),
        (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) p) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)) :
    ∃ B c' S', ∃ dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) c' V B S',
      Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R c' S' p src.1 dst.1 ∧
      ∀ x, M.mem x B ↔ M.mem x V ∧ ∃ y, Rd_entry_d x y e ∧ M.mem y C := by
  obtainₛ B, read := ⟪x ∈ V | ∃ y ∈ T, Rd_entry_d(x, y, e) ∧ y ∈ C⟫
  have actual x : M.mem x B ↔ M.mem x V ∧ ∃ y, Rd_entry_d x y e ∧ M.mem y C := by
    exact (read x).trans (and_congr_right fun _ => ⟨fun ⟨y, _, xy, yc⟩ => ⟨y, xy, yc⟩,
      fun ⟨y, xy, yc⟩ => ⟨y, factor.1.output_mem_of_pairMember xy, xy, yc⟩⟩)
  have trace x y (xy : Rd_entry_d x y e) : M.mem x B ↔ M.mem y C := by
    constructor
    · intro hx
      obtain_dep ⟨_, v, xv, vc⟩ := (actual x).mp hx
      exact factor.1.1.2 x v y xv xy ▸ vc
    · intro yc
      exact (actual x).mpr ⟨factor.1.input_mem_of_pairMember xy, y, xy, yc⟩
  obtain_dep ⟨x, xA⟩ := src.1.2.1
  obtain_dep ⟨y, yV, _⟩ := inj.1.2.2 x xA
  obtain_dep ⟨c', S', dst⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨y, yV⟩
    (fun t h => ((actual t).mp h).1)
  have cuts {U U' D D' : M.Domain} (uu : Rd_entry_d U U' p) (dd : Rd_entry_d D D' p)
      (cut : Ra_cut_d E U D) : Ra_cut_d B U' D' :=
    stacking_pullback_cuts_l Z src full qMap (ja_value_trans_l (ZF.models_kpi_l Z) lev)
      trV trT inj factor commute eMem trace uu dd cut
  exact ⟨B, c', S', dst, stacking_short_s0_of_cuts_l Z oa lev trV src dst inj delta cuts, actual⟩

/-- 将同一张认证短图送到 W 的被动初段。因子的序列原子比较只需对其实际边验证。 -/
theoremₛ stacking_certified_short_map_to_core_prefix_l
    {ω κ lam α η A E ECert H D V T a b E₀ E₁ C c R d S p q e : M.Domain}
    (cert : Stacking_collapse_cert_d Z ω κ lam α A ECert H)
    (cut : M.mem α lam) (oη : M.IsOrdinal η)
    (below : ∀ δ, M.mem α δ → M.mem δ η → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) δ α)
    (oa : M.IsOrdinal a) (levA : Ja_value_d E a A)
    (ob : M.IsOrdinal b) (levV : Ja_value_d E₀ b V) (height : Ra_height_d η V)
    (indexed₀ : Je_seq_indexed_d E₀) (indexed₁ : Je_seq_indexed_d E₁)
    (agree : ∀ i x y t, M.mem i lam → Rd_triple_d t i x y → (M.mem t E₀ ↔ M.mem t E₁))
    (trT : M.TransitiveSet T) (fullTrace : Ra_cut_d E₀ T C)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A E R) (full : Spred_d (kp_pair_l (ZF.modelsKP Z)) d T C S)
    (qMap : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S q src.1 full.1)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) p A V) (factor : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e V T)
    (commute : ∀ {x u v}, Rd_entry_d x u p → Rd_entry_d x v q → Rd_entry_d u v e)
    (eMem : ∀ {x u y v}, Rd_entry_d x y e → Rd_entry_d u v e → (M.mem x u ↔ M.mem y v))
    (eMark : ∀ x y, Rd_entry_d x y e → (M.mem x E₀ ↔ M.mem y E₀))
    (delta : ∀ {n} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed →
      ∀ (ρ σ : Env M n),
        (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) p) →
          (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ))
    (critical : Rd_entry_d κ α p) (fixed : ∀ x, M.mem x κ → Rd_entry_d x x p)
    (dom : ∀ x, M.mem x D ↔ M.mem x A ∧ M.MemberSubset x κ)
    (restrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) H p D) :
    ∃ P B c' S', ∃ dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) c' V B S',
      Ja_value_d E₁ b V ∧ Je_seq_passive_cut_d E₁ η P ∧ Ra_cut_d P V B ∧
      Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R c' S' p src.1 dst.1 ∧
      Rd_entry_d κ α p ∧ (∀ x, M.mem x κ → Rd_entry_d x x p) ∧
      (∀ x y, Rd_entry_d x y H ↔ M.mem x A ∧ M.MemberSubset x κ ∧ Rd_entry_d x y p) ∧
      Stacking_collapse_cert_d Z ω κ lam α A ECert H := by
  have trV := ja_value_trans_l (ZF.models_kpi_l Z) levV
  obtain ⟨_, hPrefix⟩ :=
    stacking_certified_cutpoint_passive_prefix_l Z cert cut oη below ob levV height indexed₀ indexed₁ agree
  obtain_dep ⟨P, B, _, cut₁, prefixTrace, stackTrace, _, _, levW⟩ := hPrefix
  obtain_dep ⟨B', c', S', dst, pMap, pullback⟩ := stacking_short_predicate_pullback_l Z oa levA trV trT
    src full qMap inj factor commute eMem delta
  have same : B' = B := Z.1.eq_of_same_members B' B fun x => by
    rw [pullback x, (ra_cut_iff_l.mp stackTrace) x]
    apply and_congr_right
    intro hx
    constructor
    · rintro ⟨y, xy, hy⟩
      exact (eMark x y xy).mpr (((ra_cut_iff_l.mp fullTrace) y).mp hy).2
    · intro he
      obtain_dep ⟨y, hy, xy⟩ := factor.1.2.2 x hx
      exact ⟨y, xy, ((ra_cut_iff_l.mp fullTrace) y).mpr ⟨hy, (eMark x y xy).mp he⟩⟩
  subst B'
  have rows x y : Rd_entry_d x y H ↔ M.mem x A ∧ M.MemberSubset x κ ∧ Rd_entry_d x y p :=
    (restrict.2 x y).trans ⟨fun ⟨hx, xy⟩ => ⟨((dom x).mp hx).1, ((dom x).mp hx).2, xy⟩,
      fun ⟨hx, xκ, xy⟩ => ⟨(dom x).mpr ⟨hx, xκ⟩, xy⟩⟩
  exact ⟨P, B, c', S', dst, levW, cut₁, prefixTrace, pMap, critical, fixed, rows, cert⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
