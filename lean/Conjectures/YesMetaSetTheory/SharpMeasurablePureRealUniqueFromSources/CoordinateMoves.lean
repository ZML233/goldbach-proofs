import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullGap
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.TupleTruth

/-! # Devlin §4.2 的逐坐标移动

以同一基数高度上的逆坍缩构造每个初等映射。原嵌入固定低参数和
所有指定尾集，尾集逐层收缩且在后层的每个基数下保有该基数的大小。
壳采用原文的有限 Skolem 生成呈现。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u v
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- Devlin 输入的嵌入、层和尾集条件，以及证明所取的两个参数块的壳。 -/
structure SharpDevlinTails_d (ZC : M.Models ZFC) (hn : Nonempty {x // M.mem x C})
    {ι : Type v} (lt : ι → ι → Prop) (κ ω : M.Domain) (γ : (rt_model_l C hn).Domain)
    (e : (rt_model_l C hn).Domain → (rt_model_l C hn).Domain)
    (U : ι → M.Domain) : Prop where
  omega : M.IsOmega ω
  cardinal : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ
  uncountable : M.mem ω κ
  layer : Jh_value_d κ C
  height : ∀ x, M.IsOrdinal x → (M.mem x C ↔ M.mem x κ)
  critical_ordinal : M.IsOrdinal γ.val
  elementary : Pe_d e
  moved : M.mem γ.val (e γ).val
  fixed_lower : ∀ x : (rt_model_l C hn).Domain, M.mem x.val γ.val → e x = x
  fixed_tail : ∀ p x, M.mem x.val (U p) → e x = x
  descending : ∀ p q, lt p q → M.MemberSubset (U q) (U p)
  full_size : ∀ p, M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) κ (U p)
  tail_density : ∀ p q, lt p q → ∀ x, M.mem x (U q) →
    M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) x ∧
      ∃ A, M.MemberSubset A (U p) ∧ M.MemberSubset A x ∧
        M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) x A
  hull : ∀ (a : (rt_model_l C hn).Domain), M.IsOrdinal a.val → ∀ p,
    ∃ X, SharpOrdinalHull_d hn a (U p) X

variable {ι : Type v} {lt : ι → ι → Prop} {κ ω : M.Domain}
variable {γ : ((rt_model_l C hn)).Domain} {e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain} {U : ι → M.Domain}

/-- 同一坐标族同时读取原壳中的最小递增序数和混合壳的逆坍缩。 -/
theoremₛ SharpDevlinTails_d.coordinate_uncollapses_with_shells_l (ZC : M.Models ZFC)
    (d : SharpDevlinTails_d ZC hn lt κ ω γ e U) :
    ∃ s : ι → ((rt_model_l C hn)).Domain,
      (∀ p, M.IsOrdinal (s p).val ∧ M.mem γ.val (s p).val) ∧
      (∀ p q, lt p q → M.mem (s p).val (s q).val) ∧
      (∀ p, ∃ X, SharpOrdinalHull_d hn γ (U p) X ∧ M.mem (s p).val X ∧
        ∀ x, M.mem x X → M.mem x (s p).val → M.mem x γ.val) ∧
      ∀ p q, lt p q →
        ∃ X F, SharpOrdinalHull_d hn (s p) (U q) X ∧ Mc_iso_d X C F ∧
          ∃ j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain, Pe_d j ∧ j (s p) = s q ∧
            (∀ x : ((rt_model_l C hn)).Domain, M.mem x.val (s p).val → j x = x) ∧
            (∀ i, lt q i → j (s i) = s i) ∧ ∀ x, Rd_entry_d (j x).val x.val F := by
  let Z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have trans := jh_value_transitive_l K d.layer
  have ext := rt_model_ext_l Z.1 trans hn
  have uncollapse {a : ((rt_model_l C hn)).Domain} {X} (p : ι) (h : SharpOrdinalHull_d hn a (U p) X) :
      ∃ F, Mc_iso_d X C F ∧ ∃ j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain,
        Pe_d j ∧ ∀ x, Rd_entry_d (j x).val x.val F := by
    obtain ⟨f, hf⟩ := d.full_size p
    obtain ⟨g, hg⟩ := ZF.exists_inclusionInjection Z I h.tail
    exact sharp_hull_uncollapse_l ZC d.omega d.cardinal d.uncountable d.layer d.height
      h.nonempty hn h.subset h.elementary_l (ZF.exists_compositionInjection Z I hf hg)
  obtain_dep ⟨H, shell⟩ := Classical.axiomOfChoice (d.hull γ d.critical_ordinal)
  have inverse (p : ι) : ∃ D : M.Domain × (((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain),
      Mc_iso_d (H p) C D.1 ∧ Pe_d D.2 ∧ ∀ x, Rd_entry_d (D.2 x).val x.val D.1 := by
    obtain_dep ⟨F, iso, j, elem, graph⟩ := uncollapse p (shell p)
    exact ⟨(F, j), iso, elem, graph⟩
  obtain_dep ⟨D, hD⟩ := Classical.axiomOfChoice inverse
  let j (p : ι) := (D p).2
  let s (p : ι) := j p γ
  have cut p := sharp_uncollapse_cut_l Z trans (hD p).1 (hD p).2.2 (hD p).2.1
    γ d.critical_ordinal (shell p).lower
  have ord (p : ι) : M.IsOrdinal (s p).val := (cut p).1
  have point (p : ι) : M.mem (s p).val (H p) := (cut p).2.1
  have lowFix (p : ι) (x : ((rt_model_l C hn)).Domain) (hx : M.mem x.val γ.val) : j p x = x :=
    sharp_uncollapse_fixed_l K trans (hD p).1 (hD p).2.2 d.critical_ordinal.transitive (shell p).lower x hx
  have above (p : ι) : M.mem γ.val (s p).val := by
    rcases KP.ordinal_trichotomy_l k d.critical_ordinal (ord p) with eq | lt | gt
    · have γH : M.mem γ.val (H p) := eq.symm ▸ point p
      have fix := (shell p).fixed_l d.elementary d.fixed_lower (d.fixed_tail p) γ γH
      have bad := d.moved
      rw [fix] at bad
      exact (KP.mem_irrefl_d k γ.val bad).elim
    · exact lt
    · exact ((cut p).2.2.1 gt).elim
  have tailFix (p q : ι) (pq : lt p q) (x : ((rt_model_l C hn)).Domain) (hx : M.mem x.val (U q)) :
      j p x = x := by
    obtain_dep ⟨card, A, AU, Ax, size⟩ := d.tail_density p q pq x.val hx
    exact sharp_uncollapse_cardinal_l Z trans (hD p).1 (hD p).2.2 x card
      ((shell p).tail _ (d.descending p q pq _ hx))
      (fun a ha => (shell p).tail a (AU a ha)) Ax size
  have shellFix (p q : ι) (pq : lt p q) (x : ((rt_model_l C hn)).Domain) (hx : M.mem x.val (H q)) :
      j p x = x :=
    (shell q).fixed_l (hD p).2.1 (lowFix p) (tailFix p q pq) x hx
  have inc (p q : ι) (pq : lt p q) : M.mem (s p).val (s q).val := by
    rcases KP.ordinal_trichotomy_l k (ord p) (ord q) with eq | lt | gt
    · have same : s p = s q := Subtype.ext eq
      have fix := shellFix p q pq (s q) (point q)
      rw [← same] at fix
      have edge : M.mem (s p).val (j p (s p)).val :=
        ((hD p).1.member _ _ _ _ ((hD p).2.2 γ) ((hD p).2.2 (s p))).mpr (above p)
      rw [fix] at edge
      exact (KP.mem_irrefl_d k _ edge).elim
    · exact lt
    · have qH := (shell q).mono_l (shell p) (fun _ hx => hx) (d.descending p q pq) _ (point q)
      exact ((cut q).2.2.1 ((cut p).2.2.2 _ qH gt)).elim
  refine ⟨s, fun p => ⟨ord p, above p⟩, inc,
    fun p => ⟨H p, shell p, point p, (cut p).2.2.2⟩, ?_⟩
  intro p q pq
  obtain_dep ⟨Y, mixed⟩ := d.hull (s p) (ord p) q
  obtain_dep ⟨F, iso, i, elem, graph⟩ := uncollapse q mixed
  have movedCut := sharp_uncollapse_cut_l Z trans iso graph elem (s p) (ord p) mixed.lower
  have γbelow : M.MemberSubset γ.val (s p).val := (ord p).transitive γ.val (above p)
  have qY := (shell q).mono_l mixed γbelow (fun _ hx => hx) _ (point q)
  have move : i (s p) = s q := by
    apply Subtype.ext
    rcases KP.ordinal_trichotomy_l k movedCut.1 (ord q) with eq | lt | gt
    · exact eq
    · obtain_dep ⟨y, yH, low, high⟩ := sharp_hull_gap_pull_l ext (hD p).2.1
        (shellFix p q pq (s q) (point q)) (tailFix p q pq) (shell q) mixed
        (i (s p)) movedCut.2.1 movedCut.2.2.1 lt
      exact (low ((cut q).2.2.2 y.val yH high)).elim
    · exact (KP.mem_irrefl_d k (s p).val
        ((ord p).transitive (s q).val (movedCut.2.2.2 _ qY gt) _ (inc p q pq))).elim
  have fixed (x : ((rt_model_l C hn)).Domain) (hx : M.mem x.val (s p).val) : i x = x :=
    sharp_uncollapse_fixed_l K trans iso graph (ord p).transitive mixed.lower x hx
  refine ⟨Y, F, mixed, iso, i, elem, move, fixed, ?_, graph⟩
  intro r qr
  apply (shell r).fixed_l elem (fun x hx => fixed x (γbelow _ hx)) _ (s r) (point r)
  intro x hx
  obtain_dep ⟨card, A, AU, Ax, size⟩ := d.tail_density q r qr x.val hx
  exact sharp_uncollapse_cardinal_l Z trans iso graph x card
    (mixed.tail _ (d.descending q r qr _ hx)) (fun a ha => mixed.tail a (AU a ha)) Ax size

/-- 在同一原层内构造 Claim 1 的序数序列和 Claim 2 的逐坐标初等自嵌入，
    并保留产生这些映射的混合壳和实际坍缩图。 -/
theoremₛ SharpDevlinTails_d.coordinate_uncollapses_l (ZC : M.Models ZFC)
    (d : SharpDevlinTails_d ZC hn lt κ ω γ e U) :
    ∃ s : ι → ((rt_model_l C hn)).Domain,
      (∀ p, M.IsOrdinal (s p).val ∧ M.mem γ.val (s p).val) ∧
      (∀ p q, lt p q → M.mem (s p).val (s q).val) ∧
      ∀ p q, lt p q →
        ∃ X F, SharpOrdinalHull_d hn (s p) (U q) X ∧ Mc_iso_d X C F ∧
          ∃ j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain, Pe_d j ∧ j (s p) = s q ∧
            (∀ x : ((rt_model_l C hn)).Domain, M.mem x.val (s p).val → j x = x) ∧
            (∀ i, lt q i → j (s i) = s i) ∧ ∀ x, Rd_entry_d (j x).val x.val F := by
  obtain_dep ⟨s, ord, inc, _, mixed⟩ := d.coordinate_uncollapses_with_shells_l ZC
  exact ⟨s, ord, inc, mixed⟩

/-- 逐坐标初等自嵌入固定首段和所有较晚坐标。 -/
theoremₛ SharpDevlinTails_d.coordinate_moves_l (ZC : M.Models ZFC)
    (d : SharpDevlinTails_d ZC hn lt κ ω γ e U) :
    ∃ s : ι → ((rt_model_l C hn)).Domain,
      (∀ p, M.IsOrdinal (s p).val ∧ M.mem γ.val (s p).val) ∧
      (∀ p q, lt p q → M.mem (s p).val (s q).val) ∧
      ∀ p q, lt p q →
        ∃ j : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain, Pe_d j ∧ j (s p) = s q ∧
          (∀ x : ((rt_model_l C hn)).Domain, M.mem x.val (s p).val → j x = x) ∧
          ∀ i, lt q i → j (s i) = s i := by
  obtain_dep ⟨s, ord, inc, collapse⟩ := d.coordinate_uncollapses_l ZC
  refine ⟨s, ord, inc, fun p q pq => ?_⟩
  obtain_dep ⟨_, _, _, _, j, elem, move, fixed, later, _⟩ := collapse p q pq
  exact ⟨j, elem, move, fixed, later⟩

/-- 用已构造的逐坐标映射比较两条递增元组的任意原公式。 -/
theoremₛ SharpDevlinTails_d.indiscernible_l (ZC : M.Models ZFC)
    (d : SharpDevlinTails_d ZC hn lt κ ω γ e U)
    (upper : ∀ {n : Nat} (a b : Fin n → ι),
      (∀ i k : Fin n, i.val < k.val → lt (a i) (a k)) →
      (∀ i k : Fin n, i.val < k.val → lt (b i) (b k)) →
      ∃ c : Fin n → ι, (∀ i k : Fin n, i.val < k.val → lt (c i) (c k)) ∧
        (∀ i, lt (a i) (c i)) ∧ (∀ i, lt (b i) (c i))) :
    ∃ s : ι → ((rt_model_l C hn)).Domain,
      (∀ p, M.IsOrdinal (s p).val ∧ M.mem γ.val (s p).val) ∧
      (∀ p q, lt p q → M.mem (s p).val (s q).val) ∧
      ∀ {n : Nat} (a b : Fin n → ι)
        (ha : ∀ i k : Fin n, i.val < k.val → lt (a i) (a k))
        (hb : ∀ i k : Fin n, i.val < k.val → lt (b i) (b k))
        (φ : Formula 1 n) (_ : φ.FreeClosed),
        Formula.satisfies (⟨fun i => s (a i), fun _ => γ⟩ : Env ((rt_model_l C hn)) n) φ ↔
          Formula.satisfies (⟨fun i => s (b i), fun _ => γ⟩ : Env ((rt_model_l C hn)) n) φ := by
  obtain_dep ⟨s, ord, inc, move⟩ := d.coordinate_moves_l ZC
  have moves : ElementaryCoordinateMoves_d lt s := by
    intro p q pq
    obtain_dep ⟨j, elem, moveTo, fixed, later⟩ := move p q pq
    exact ⟨j, elem, moveTo, fun i h => h.elim (fun ip => fixed (s i) (inc i p ip)) (later i)⟩
  refine ⟨s, ord, inc, ?_⟩
  intro n a b ha hb φ hφ
  obtain_dep ⟨c, hc, ac, bc⟩ := upper a b ha hb
  exact sharp_tuple_truth_l moves a b c ha hb hc ac bc γ φ hφ

end YesMetaZFC.SetTheory.InnerModel
