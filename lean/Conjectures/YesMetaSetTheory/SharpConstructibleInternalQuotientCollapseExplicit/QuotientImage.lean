import Conjectures.YesMetaSetTheory.SharpConstructibleInternalQuotientCollapseExplicit.QuotientRelation
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! # 全部成对查询识别实际关系及其等价类商 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (K : M.Models KP) (J : N.Models KP)
variable (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)

include full in
private theoremₛ quotient_image_pairs_l {G : M.Domain}
    (pairs : ∀ p, M.mem p G → ∃ a b, KPair_d M p a b) :
    ∀ p, N.mem p (e G) → ∃ a b, KPair_d N p a b := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := (full G p).mp hp
  obtain_dep ⟨a, b, code⟩ := pairs q hq
  exact ⟨e a, e b, image_kpair_l e full code⟩

include inj full in
/-- The inner rows exhaust the common carrier. Agreement at every pair of rows
therefore identifies the original set of ordered pairs. -/
theoremₛ quotient_query_relation_eq_l {F G : M.Domain} {G' : N.Domain}
    (hG : M.IsSetRelationOn (kp_pair_l K) G F)
    (hG' : N.IsSetRelationOn (kp_pair_l J) G' (e F))
    (read : ∀ a b, M.mem a F → M.mem b F →
      (Rd_entry_d a b G ↔ Rd_entry_d (e a) (e b) G')) : e G = G' := by
  apply Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := kp_pair_l J) J.1
    (quotient_image_pairs_l e full hG.1) hG'.1
  intro x y
  constructor
  · intro xy
    obtain_dep ⟨a, b, ab, rfl, rfl⟩ := (image_entries_l e full hG.1 x y).mp xy
    obtain ⟨ha, hb⟩ := hG.2 a b ab
    exact (read a b ha hb).mp ab
  · intro xy
    obtain ⟨hx, hy⟩ := hG'.2 x y xy
    obtain ⟨a, ha, rfl⟩ := (full F x).mp hx
    obtain ⟨b, hb, rfl⟩ := (full F y).mp hy
    exact (image_entry_iff_l e inj full (KP.exists_pair K) J.1 a b G).mp
      ((read a b ha hb).mpr xy)

include K J inj full in
theoremₛ qt_equiv_reflect_l {A E : M.Domain} (h : Qt_equiv_d (e A) (e E)) :
    Qt_equiv_d A E := by
  have entry := image_entry_iff_l e inj full (KP.exists_pair K) J.1
  refine ⟨fun a ha => (entry a a E).mpr (h.refl (e a) ((image_member_l e inj full).mpr ha)),
    fun a b ab => (entry b a E).mpr (h.symm (e a) (e b) ((entry a b E).mp ab)), ?_⟩
  intro a b c ab bc
  exact (entry a c E).mpr (h.trans (e a) (e b) (e c) ((entry a b E).mp ab) ((entry b c E).mp bc))

include K J inj full in
theoremₛ qt_class_image_iff_l {A E a C : M.Domain} :
    Qt_class_d A E a C ↔ Qt_class_d (e A) (e E) (e a) (e C) := by
  have entry := image_entry_iff_l e inj full (KP.exists_pair K) J.1
  have mem {x y : M.Domain} : N.mem (e x) (e y) ↔ M.mem x y :=
    image_member_l e inj full
  constructor
  · intro h y
    constructor
    · intro hy
      obtain ⟨b, hb, rfl⟩ := (full C y).mp hy
      obtain ⟨ha, ab⟩ := (h b).mp hb
      exact ⟨mem.mpr ha, (entry a b E).mp ab⟩
    · rintro ⟨hy, ab⟩
      obtain ⟨b, hb, rfl⟩ := (full A y).mp hy
      exact mem.mpr ((h b).mpr ⟨hb, (entry a b E).mpr ab⟩)
  · intro h b
    exact (mem (x := b) (y := C)).symm.trans
      ((h (e b)).trans (and_congr (mem (x := b) (y := A)) (entry a b E).symm))

include K J inj full in
theoremₛ Qt_map_d.image_l {A E q C : M.Domain} (h : Qt_map_d A E q C) :
    Qt_map_d (e A) (e E) (e q) (e C) := by
  have entry := image_entry_iff_l e inj full (KP.exists_pair K) J.1
  have mem {x y : M.Domain} : N.mem (e x) (e y) ↔ M.mem x y :=
    image_member_l e inj full
  have fn := fn0_function_l K h.function
  have imageFn : Fn0_d (e A) (e C) (e q) :=
    fn0_of_function_l J (image_function_l (hEN := J.1) (hPN := KP.exists_pair J)
      e inj full fn)
  refine ⟨imageFn, fun B => ⟨?_, ?_⟩, fun x B => ⟨?_, ?_⟩⟩
  · intro hB
    obtain ⟨D, hD, rfl⟩ := (full C B).mp hB
    obtain ⟨a, ad⟩ := (h.range D).mp hD
    exact ⟨e a, (entry a D q).mp ad⟩
  · rintro ⟨x, xb⟩
    exact (imageFn.bound_l xb).2
  · intro xb
    obtain_dep ⟨a, D, ad, rfl, rfl⟩ := (image_entries_l e full fn.1.1 x B).mp xb
    obtain ⟨ha, hD⟩ := (h.classes a D).mp ad
    exact ⟨mem.mpr ha, (qt_class_image_iff_l K J e inj full).mp hD⟩
  · rintro ⟨hx, hB⟩
    obtain ⟨a, ha, rfl⟩ := (full A x).mp hx
    obtain_dep ⟨D, _, ad⟩ := h.function.2.1 a ha
    have hD : Qt_class_d (e A) (e E) (e a) (e D) :=
      (qt_class_image_iff_l K J e inj full).mp ((h.classes a D).mp ad).2
    have eq : e D = B := J.1.eq_of_same_members (e D) B (fun y => (hD y).trans (hB y).symm)
    exact eq ▸ (entry a D q).mp ad

include K J inj full in
theoremₛ Qt_relation_d.image_l {A C R q S : M.Domain} (hq : Fn0_d A C q)
    (h : Qt_relation_d R q S) : Qt_relation_d (e R) (e q) (e S) := by
  have entry := image_entry_iff_l e inj full (KP.exists_pair K) J.1
  have qPairs := (fn0_function_l K hq).1.1
  refine ⟨quotient_image_pairs_l e full h.pairs, fun c d => ⟨?_, ?_⟩⟩
  · intro cd
    obtain_dep ⟨c₀, d₀, cd₀, rfl, rfl⟩ := (image_entries_l e full h.pairs c d).mp cd
    obtain_dep ⟨a, b, ac, bd, ab⟩ := (h.entries c₀ d₀).mp cd₀
    exact ⟨e a, e b, (entry a c₀ q).mp ac, (entry b d₀ q).mp bd, (entry a b R).mp ab⟩
  · rintro ⟨a, b, ac, bd, ab⟩
    obtain_dep ⟨a₀, c₀, ac₀, rfl, rfl⟩ := (image_entries_l e full qPairs a c).mp ac
    obtain_dep ⟨b₀, d₀, bd₀, rfl, rfl⟩ := (image_entries_l e full qPairs b d).mp bd
    exact (entry c₀ d₀ S).mp ((h.entries c₀ d₀).mpr
      ⟨a₀, b₀, ac₀, bd₀, (entry a₀ b₀ R).mpr ab⟩)

end YesMetaZFC.SetTheory.Internal
