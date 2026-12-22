import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceComposition
import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.SetTheory.Card.Aleph.Basic

/-! # 稳定 phalanx 的内部后继基数

在原施加前驱中取最小无法由临界点及其以下序数双射编号的序数。
恒等和复合图属于同一个前驱，因此该序数是在原传递模型中计算的后继基数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- `δ` 是原载体的传递隶属模型中严格大于 `κ` 的最小基数。 -/
noncomputable def Js_internal_cardinal_successor_d (X κ δ : M.Domain) : Prop :=
  ∃ (trans : M.TransitiveSet X)
    (pairs : ∀ a b, M.mem a X → M.mem b X → ∃ p, M.mem p X ∧ Pair_d M p a b)
    (hκ : M.mem κ X) (hδ : M.mem δ X),
    let nonempty : Nonempty {x // M.mem x X} := ⟨⟨κ, hκ⟩⟩
    (rt_model_l X nonempty).IsCardinalSuccessor
      (rt_pair_l trans nonempty Z.1 pairs) ⟨δ, hδ⟩ ⟨κ, hκ⟩

variable (k : M.Models KP) in
private set_predicate Js_exchange_short_d / js_exchange_short_m (X B a) in M using k, k.1 :=
  ⟪∃ b ∈ B, ∃ f ∈ X, sh_bijection_sat_l(f, b, a)⟫

private theoremₛ js_phalanx_compose_bijections_l
    {ω κ K X R A B C t f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (hA : M.mem A X) (hB : M.mem B X) (hC : M.mem C X)
    (ht : M.mem t X) (hf : M.mem f X)
    (bt : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) t A B) (bf : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f B C) :
    ∃ g, M.mem g X ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g A C := by
  obtain_dep ⟨c, model⟩ := source.code
  have ft := fn0_of_function_l (ZF.modelsKP Z) bt.1.1
  have ff := fn0_of_function_l (ZF.modelsKP Z) bf.1.1
  obtain_dep ⟨g, owned, broad⟩ := sc_compose_l Z source.omega source.transitive model source.theory
    hA hB ht hf ft (ff.mono_target_l (source.transitive C hC))
  have comp := broad.retarget_l ff
  refine ⟨g, owned.1, ⟨fn0_function_l (ZF.modelsKP Z) comp.1, ?_⟩, ?_⟩
  · intro a b z az bz
    obtain ⟨x, ax, xz⟩ := (comp.entry_l ft ff).mp az
    obtain ⟨y, by', yz⟩ := (comp.entry_l ft ff).mp bz
    have same := bf.1.2 x y z xz yz
    exact bt.1.2 a b x ax (same.symm ▸ by')
  · intro z hz
    obtain ⟨y, hy, yz⟩ := bf.2 z hz
    obtain ⟨a, ha, ay⟩ := bt.2 y hy
    exact ⟨a, ha, (comp.entry_l ft ff).mpr ⟨y, ay, yz⟩⟩

/-- 排除 `cut` 的所有原短双射后，在原载体中取得实际后继基数 `δ ≤ cut`。 -/
theoremₛ js_phalanx_internal_successor_bound_l
    {ω κ K X R cut : M.Domain} (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (cutX : M.mem cut X) (oCut : M.IsOrdinal cut) (κcut : M.mem κ cut)
    (large : ∀ a f, (a = κ ∨ M.mem a κ) → M.mem f X → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a cut) :
    ∃ δ, Js_internal_cardinal_successor_d Z X κ δ ∧ (δ = cut ∨ M.mem δ cut) := by
  let k := ZF.modelsKP Z
  have oκ := oCut.mem κcut
  obtain_dep ⟨σ, oσ, succCut⟩ := KP.ordinal_successor_l k oCut
  obtain_dep ⟨B, _, succκ⟩ := KP.ordinal_successor_l k oκ
  have bounded a (aB : M.mem a B) : a = κ ∨ M.mem a κ :=
    ((succκ a).mp aB).elim Or.inr (fun eq => Or.inl (Z.1.eq_of_same_members a κ eq))
  obtainₛ D, read := ⟪a ∈ σ | ¬ Js_exchange_short_d(X, B, a)⟫
  have largeCut : ¬ Js_exchange_short_d k X B cut := by
    rintro ⟨a, aB, f, fX, bij⟩
    exact large a f (bounded a aB) fX bij
  obtain_dep ⟨δ, δD, least⟩ := KP.mem_minimal_exists_d k
    ⟨cut, (read cut).mpr ⟨succCut.predecessor_mem, largeCut⟩⟩
  obtain ⟨δσ, largeδ⟩ := (read δ).mp δD
  have δcut : δ = cut ∨ M.mem δ cut :=
    ((succCut δ).mp δσ).elim Or.inr (fun eq => Or.inl (Z.1.eq_of_same_members δ cut eq))
  have δX := δcut.elim (fun eq => eq.symm ▸ cutX) (source.transitive cut cutX δ)
  have oδ := oσ.mem δσ
  have before a (aδ : M.mem a δ) : Js_exchange_short_d k X B a := by
    apply Classical.byContradiction
    intro absent
    exact least a ((read a).mpr ⟨oσ.transitive δ δσ a aδ, absent⟩) aδ
  obtain_dep ⟨c, model⟩ := source.code
  have excludes (δB : M.mem δ B) : False := by
    obtain_dep ⟨e, eX, fn, diag⟩ := sc_identity_l Z source.omega source.transitive model source.theory δX
    have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e δ δ :=
      ⟨⟨fn0_function_l k fn, fun a b x ax bx =>
        ((diag a x).mp ax).2.trans ((diag b x).mp bx).2.symm⟩,
        fun x hx => ⟨x, hx, (diag x x).mpr ⟨hx, rfl⟩⟩⟩
    exact largeδ ⟨δ, δB, e, eX, bij⟩
  have κδ : M.mem κ δ := by
    rcases KP.ordinal_trichotomy_l k oκ oδ with eq | lt | gt
    · exact (excludes (eq ▸ succκ.predecessor_mem)).elim
    · exact lt
    · exact (excludes ((succκ δ).mpr (Or.inl gt))).elim
  have cardδ a f (aδ : M.mem a δ) (fX : M.mem f X) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a δ) : False := by
    obtain_dep ⟨b, bB, g, gX, bg⟩ := before a aδ
    have bX := (bounded b bB).elim (fun eq => eq.symm ▸ source.cardinal_mem)
      (source.transitive κ source.cardinal_mem b)
    obtain_dep ⟨h, hX, bh⟩ := js_phalanx_compose_bijections_l Z source bX
      (source.transitive δ δX a aδ) δX gX fX bg bij
    exact largeδ ⟨b, bB, h, hX, bh⟩
  let ne : Nonempty {x // M.mem x X} := ⟨⟨κ, source.cardinal_mem⟩⟩
  let N := rt_model_l X ne
  have pairs := (source.algebra_l k).pair
  let J := rt_pair_l source.transitive ne Z.1 pairs
  let a : N.Domain := ⟨κ, source.cardinal_mem⟩
  let b : N.Domain := ⟨δ, δX⟩
  have readBijection (f v w : N.Domain) : N.IsSetBijectionFromTo J f v w ↔
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f.val v.val w.val :=
    rt_bijection_l source.transitive ne Z.1 (KP.exists_pair k) pairs f v w
  have card : N.IsCardinal J b := by
    refine ⟨rt_ordinal_l source.transitive ne b oδ, ?_⟩
    rintro v vb ⟨f, bij⟩
    exact cardδ v.val f.val vb f.property ((readBijection f v b).mp bij)
  refine ⟨δ, ⟨source.transitive, pairs, source.cardinal_mem, δX, ?_⟩, δcut⟩
  change N.IsCardinalSuccessor J b a
  refine ⟨card, κδ, ?_⟩
  intro v cv av
  have ov := (rt_ordinal_iff_l source.transitive ne k v).mp cv.1
  rcases KP.ordinal_trichotomy_l k oδ ov with eq | lt | gt
  · exact Or.inl (Subtype.ext eq)
  · exact Or.inr lt
  · obtain_dep ⟨d, dB, g, gX, bg⟩ := before v.val gt
    have dv : M.mem d v.val := (bounded d dB).elim (fun eq => eq.symm ▸ av)
      (ov.transitive κ av d)
    let x : N.Domain := ⟨d, source.transitive v.val v.property d dv⟩
    let f : N.Domain := ⟨g, gX⟩
    exact (cv.2 x dv ⟨f, (readBijection f x v).mpr bg⟩).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
