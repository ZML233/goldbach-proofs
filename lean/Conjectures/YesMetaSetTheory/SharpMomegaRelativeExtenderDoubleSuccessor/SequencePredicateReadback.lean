import YesMetaZFC.Model.Forcing.Ground.CheckPool
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.DerivedConstructibleFilter
import Conjectures.YesMetaSetTheory.SharpBoundedPredicateTraceAndCode.SeedPredicateShift
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.ActivePredicate

/-! # Steel §3.2 的原扩张子序列与相对锐锋

从原背景构造的 Jensen 索引及其载荷所在层，证明原序列三元组属于相对并类。
同一个种子移位固定原集合序列，在移动的截点上仍读取实际序列初段。
原主动层的两个标签使用这个初段后，保留原层、原测度图和原谓词集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Stacking
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ momega_sequence_row_owned_l {E p i x y a X : M.Domain}
    (oi : M.IsOrdinal i) (oa : M.IsOrdinal a) (level : Ja_value_d E a X)
    (hx : M.mem x X) (hy : M.mem y X) (row : Rd_triple_d p i x y) : Ja_member_d E p := by
  let coords : Fin 3 → M.Domain := Fin.cases i (Fin.cases x (fun _ => y))
  have all (j : Fin 3) : Ja_member_d E (coords j) := by
    refine Fin.cases (motive := fun k => Ja_member_d E (coords k)) ?_ ?_ j
    · exact ja_member_ordinal_l Z E oi
    · intro j
      refine Fin.cases (motive := fun k => Ja_member_d E (coords k.succ)) ?_ ?_ j
      · exact ⟨a, X, oa, level, hx⟩
      · intro _
        exact ⟨a, X, oa, level, hy⟩
  obtain_dep ⟨b, B, ob, lev, inside⟩ := ja_member_finite_l Z coords all
  have closed := (ja_value_closed_l (ZF.models_kpi_l Z) ob lev).1
  exact ⟨b, B, ob, lev, closed .triple i x y (inside 0) (inside 1) (inside 2) p
    (rd_triple_value_l Z.1 row)⟩

private noncomputable def momega_sequence_prefix_schema : UnarySchema 1 :=
  ⟨closedₛ je_seq_index_below_m .newest (.bound 1)⟩

private def momega_sequence_prefix_env {N : Structure.{u}} (η : N.Domain) : Env N 1 :=
  ⟨fun _ => η, fun _ => η⟩

private theorem momega_sequence_prefix_sat_l {N : Structure.{u}} (ext : Extensional N) (η p : N.Domain) :
    momega_sequence_prefix_schema.denote (momega_sequence_prefix_env η) p ↔
      Je_seq_index_below_d (M := N) p η := by
  simp only [momega_sequence_prefix_schema, schema_read]
  exact je_seq_index_below_sat_l ext ((momega_sequence_prefix_env η).push p) .newest (.bound 1)

section PredicateModel

variable {E : M.Domain}

private theoremₛ momega_sequence_index_absolute_l (η p : (ja_model_l Z E).Domain) :
    Je_seq_index_below_d (M := (ja_model_l Z E)) p η ↔ Je_seq_index_below_d (M := M) p.val η.val := by
  let v : (ja_model_l Z E).Domain → M.Domain := Subtype.val
  have full := ja_full_l (M := M) Z E
  have inj : Function.Injective v := fun _ _ h => Subtype.ext h
  have k := ZF.modelsKP (ja_model_zf_l Z E)
  constructor
  · rintro ⟨i, hi, x, y, q, inner, outer⟩
    exact ⟨i.val, hi, x.val, y.val, q.val,
      Model.Forcing.Internal.image_kpair_l v full inner,
      Model.Forcing.Internal.image_kpair_l v full outer⟩
  · rintro ⟨i, hi, x, y, q, inner, outer⟩
    obtain_dep ⟨i₀, q₀, out₀, ei, eq⟩ :=
      Model.Forcing.Internal.image_kpair_pull_l k Z.1 v inj full outer
    have inside : KPair_d M (v q₀) x y := eq.symm ▸ inner
    obtain_dep ⟨x₀, y₀, in₀, _, _⟩ :=
      Model.Forcing.Internal.image_kpair_pull_l k Z.1 v inj full inside
    have hi₀ : (ja_model_l Z E).mem i₀ η := by
      change M.mem (v i₀) η.val
      exact Eq.mpr (congrArg (fun t => M.mem t η.val) ei) hi
    exact ⟨i₀, hi₀, x₀, y₀, q₀, in₀, out₀⟩

private theorem momega_sequence_prefix_absolute_l (s η p : (ja_model_l Z E).Domain)
    (cut : Je_seq_passive_cut_d (M := (ja_model_l Z E)) s η p) : Je_seq_passive_cut_d s.val η.val p.val := by
  intro row
  constructor
  · intro hp
    let r : (ja_model_l Z E).Domain := ⟨row, p.property.transitive_l Z hp⟩
    obtain ⟨hs, hr⟩ := (cut r).mp hp
    exact ⟨hs, (momega_sequence_index_absolute_l Z η r).mp hr⟩
  · rintro ⟨hs, hr⟩
    let r : (ja_model_l Z E).Domain := ⟨row, s.property.transitive_l Z hs⟩
    exact (cut r).mpr ⟨hs, (momega_sequence_index_absolute_l Z η r).mpr hr⟩

private theorem momega_sequence_prefix_l (s η : (ja_model_l Z E).Domain) :
    ∃ p : (ja_model_l Z E).Domain, Je_seq_passive_cut_d (M := (ja_model_l Z E)) s η p := by
  obtain ⟨p, cut⟩ := ZF.separation_exists_d (ja_model_zf_l Z E)
    momega_sequence_prefix_schema (momega_sequence_prefix_env η) s
  exact ⟨p, fun r => (cut r).trans (and_congr_right fun _ =>
    momega_sequence_prefix_sat_l (ja_model_zf_l Z E).1 η r)⟩

private theorem momega_sequence_prefix_image_l (s η p : (ja_model_l Z E).Domain) {e : (ja_model_l Z E).Domain → (ja_model_l Z E).Domain}
    (elem : Pe_d (M := (ja_model_l Z E)) (N := (ja_model_l Z E)) e) (cut : Je_seq_passive_cut_d (M := (ja_model_l Z E)) s η p) :
    Je_seq_passive_cut_d (M := (ja_model_l Z E)) (e s) (e η) (e p) := by
  have source (r : (ja_model_l Z E).Domain) : (ja_model_l Z E).mem r p ↔ (ja_model_l Z E).mem r s ∧
      momega_sequence_prefix_schema.denote (momega_sequence_prefix_env η) r :=
    (cut r).trans (and_congr_right fun _ => (momega_sequence_prefix_sat_l (ja_model_zf_l Z E).1 η r).symm)
  have target := sharp_separation_image_l elem momega_sequence_prefix_schema
    (momega_sequence_prefix_env η) source
  intro r
  have read : momega_sequence_prefix_schema.denote
      (image_env_l e (momega_sequence_prefix_env η)) r ↔ Je_seq_index_below_d (M := (ja_model_l Z E)) r (e η) :=
    momega_sequence_prefix_sat_l (ja_model_zf_l Z E).1 (e η) r
  exact (target r).trans (and_congr_right fun _ => read)

end PredicateModel

private theorem momega_sequence_prefix_entry_l {E η P p i x y : M.Domain}
    (cut : Je_seq_passive_cut_d (M := M) E η P) (row : Rd_triple_d p i x y) :
    M.mem p P ↔ M.mem p E ∧ M.mem i η := by
  refine (cut p).trans (and_congr_right fun _ => ⟨?_, fun hi => ⟨i, hi, x, y, row⟩⟩)
  rintro ⟨j, hj, x', y', row'⟩
  exact (Rd_triple_d.unique_l row row').1.symm ▸ hj

/-- Steel 3.2 的原序列记录由实际层内的载荷构造。原局部种子图在
    L[E] 上的移位固定 E，并将其原被动初段送到移动后的截点。切下的
    谓词仍给出同一个 Jensen 层及主动谓词，包括原顶测度图的所有条目。 -/
theoremₛ sharp4MOmega_sequence_sharp_at_stage_l
    {ω E S a X η F zero one A : M.Domain}
    (hw : M.IsOmega ω) (tc : Tc_d E S)
    (coordinates : ∀ p, M.mem p E → ∃ i x y b T,
      M.IsOrdinal i ∧ Rd_triple_d p i x y ∧ M.IsOrdinal b ∧ Ja_value_d E b T ∧
        M.mem x T ∧ M.mem y T)
    (oa : M.IsOrdinal a) (level : Ja_value_d E a X) (oη : M.IsOrdinal η) (height : Ra_height_d η X)
    (active : Momega_active_predicate_d X E F zero one A)
    {ι : Type v} (C Y β g : ι → M.Domain)
    (stage : ∀ i, Relative.SharpSeedLayerMap_d Z S (C i) (Y i) (β i) (g i))
    (compatible : ∀ i j a b c, Rd_entry_d a b (g i) → Rd_entry_d a c (g j) → b = c)
    (domainCofinal : ∀ t, M.IsOrdinal t → ∃ i, M.mem t (C i))
    (moved : ∃ i t u, M.IsOrdinal t ∧ Rd_entry_d t u (g i) ∧ u ≠ t) :
    let L := ja_model_l Z E
    let c : L.Domain := ⟨η, ja_member_ordinal_l Z E oη⟩
    ∃ (e : L.Domain → L.Domain) (s p : L.Domain),
      Pe_d (M := L) (N := L) e ∧
      (∀ x y : L.Domain, e x = y ↔ ∃ i, Rd_entry_d x.val y.val (g i)) ∧
      s.val = E ∧ e s = s ∧ (∃ x : L.Domain, M.IsOrdinal x.val ∧ e x ≠ x) ∧
      Je_seq_passive_cut_d E η p.val ∧ Je_seq_passive_cut_d E (e c).val (e p).val ∧
      Ja_value_d p.val a X ∧ Momega_active_predicate_d X p.val F zero one A ∧
      (∀ i x y t, Rd_triple_d t i x y → (M.mem t (e p).val ↔ M.mem t E ∧ M.mem i (e c).val)) ∧
      ∀ {n} (φ : LpExpandedFormula n), φ.FreeClosed → ∀ ρ : Env L n,
        lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val E) ρ φ ↔
          lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val E) (image_env_l e ρ) φ := by
  let L := ja_model_l Z E
  let c : L.Domain := ⟨η, ja_member_ordinal_l Z E oη⟩
  have owns (p : M.Domain) (hp : M.mem p E) : Ja_member_d E p := by
    obtain_dep ⟨i, x, y, b, T, oi, row, ob, hT, hx, hy⟩ := coordinates p hp
    exact momega_sequence_row_owned_l Z oi ob hT hx hy row
  obtain_dep ⟨e, s, elem, graph, name, fixed, nontrivial, _, truth⟩ :=
    sharp_ja_of_seed_layer_maps_l Z hw tc owns C Y β g stage compatible domainCofinal moved
  obtain_dep ⟨p, native⟩ := momega_sequence_prefix_l Z s c
  have nativeImage := momega_sequence_prefix_image_l Z s c p elem native
  have original : Je_seq_passive_cut_d E η p.val := by
    simpa only [name] using momega_sequence_prefix_absolute_l Z s c p native
  have image : Je_seq_passive_cut_d E (e c).val (e p).val := by
    simpa only [fixed, name] using momega_sequence_prefix_absolute_l Z (e s) (e c) (e p) nativeImage
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) level
  have agree (t : M.Domain) (ht : M.mem t X) : M.mem t E ↔ M.mem t p.val := by
    refine ⟨?_, fun hp => ((original t).mp hp).1⟩
    intro hE
    obtain_dep ⟨i, x, y, _, _, oi, row, _, _, _, _⟩ := coordinates t hE
    have hi : M.mem i X := by
      obtain_dep ⟨_, _, outer⟩ := row
      exact (outer.mem_l M tx ht).1
    exact (momega_sequence_prefix_entry_l original row).mpr ⟨hE, (height i).mpr ⟨hi, oi⟩⟩
  have cutLevel := ja_value_congr_l (ZF.models_kpi_l Z) oa level agree
  have cutActive : Momega_active_predicate_d X p.val F zero one A := by
    intro t
    refine (active t).trans (and_congr_right fun _ => or_congr ?_ Iff.rfl)
    exact exists_congr fun r => and_congr_right fun hr => and_congr (agree r hr) Iff.rfl
  exact ⟨e, s, p, elem, graph, name, fixed, nontrivial, original, image, cutLevel, cutActive,
    fun _ _ _ _ row => momega_sequence_prefix_entry_l image row, @truth⟩

end YesMetaZFC.SetTheory.InnerModel

