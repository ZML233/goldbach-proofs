import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStep
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # Jensen 扩张子的长度截取

Stacking §1 将 F|ξ 定义为 {(x, y ∩ ξ) : (x, y) ∈ F}。
用有界替代构造实际图，并保留原图的输入坐标。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

variable (e : Extensional M) in
set_predicate Je_fragment_row_d / je_fragment_row_m (ξ p q) in M using e :=
  ⟪∃ a ∈ p, ∃ x ∈ a, ∃ b ∈ p, ∃ y ∈ b, ∃ c ∈ q, ∃ z ∈ c,
      kpair0_sat_l(p, x, y) ∧ ra_cut_sat_l(ξ, y, z) ∧ kpair0_sat_l(q, x, z)⟫

theorem je_fragment_row_delta_l {n} (ξ p q : Term n) :
    (je_fragment_row_m ξ p q).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (ra_cut_delta_l ..) (kpair0_delta_l ..))))))))

private theorem je_fragment_row_iff_l {ξ p q : M.Domain} :
    Je_fragment_row_d ξ p q ↔
      ∃ x y z, KPair_d M p x y ∧ Ra_cut_d ξ y z ∧ KPair_d M q x z := by
  constructor
  · rintro ⟨_, _, x, _, _, _, y, _, _, _, z, _, hp, cut, hq⟩
    exact ⟨x, y, z, hp, cut, hq⟩
  · rintro ⟨x, y, z, hp, cut, hq⟩
    obtain ⟨a, ap, xa⟩ := (kpair_union_l M hp x).mpr (Or.inl rfl)
    obtain ⟨b, bp, yb⟩ := (kpair_union_l M hp y).mpr (Or.inr rfl)
    obtain ⟨c, cq, zc⟩ := (kpair_union_l M hq z).mpr (Or.inr rfl)
    exact ⟨a, ap, x, xa, b, bp, y, yb, c, cq, z, zc, hp, cut, hq⟩

theorem je_fragment_row_exists_l (k : M.Models KP) {ξ p x y : M.Domain}
    (pair : KPair_d M p x y) : ∃ q, Je_fragment_row_d ξ p q := by
  obtain ⟨z, cut⟩ := ra_cut_exists_l k ξ y
  obtain ⟨q, hq⟩ := (kp_pair_l k).total x z
  exact ⟨q, je_fragment_row_iff_l.mpr ⟨x, y, z, pair, cut, hq⟩⟩

theorem je_fragment_row_unique_l (ext : Extensional M) {ξ p q q' : M.Domain}
    (left : Je_fragment_row_d ξ p q) (right : Je_fragment_row_d ξ p q') : q = q' := by
  obtain ⟨x, y, z, hp, cut, hq⟩ := je_fragment_row_iff_l.mp left
  obtain ⟨x', y', z', hp', cut', hq'⟩ := je_fragment_row_iff_l.mp right
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hp'
  obtain rfl := ra_cut_unique_l ext cut cut'
  exact kpair_unique_l M ext hq hq'

def Je_fragment_d (ξ F G : M.Domain) : Prop :=
  ∀ q, M.mem q G ↔ ∃ p, M.mem p F ∧ Je_fragment_row_d ξ p q

namespace Je_fragment_d

theorem unique_l (ext : Extensional M) {ξ F G H : M.Domain}
    (g : Je_fragment_d ξ F G) (h : Je_fragment_d ξ F H) : G = H :=
  ext.eq_of_same_members G H fun q => (g q).trans (h q).symm

theorem exists_l (k : M.Models KP) {A B F : M.Domain} (fn : Fn0_d A B F)
    (ξ : M.Domain) : ∃ G, Je_fragment_d ξ F G := by
  let φ : Delta0BinarySchema 1 :=
    { code := closedₛ je_fragment_row_m (.bound 2) (.bound 1) .newest
      delta0 := deltaₛ je_fragment_row_delta_l _ _ _ }
  let ρ : Env M 1 := ⟨fun _ => ξ, fun _ => ξ⟩
  have read p q : φ.toBinarySchema.denote ρ p q ↔ Je_fragment_row_d ξ p q := by
    simp only [φ, schema_read, je_fragment_row_sat_l k.1] <;> rfl
  have total p (hp : M.mem p F) : ∃ q, φ.toBinarySchema.denote ρ p q := by
    obtain ⟨x, _, y, _, pair⟩ := fn.1 p hp
    exact (je_fragment_row_exists_l k (ξ := ξ) pair).imp (fun q => (read p q).mpr)
  have unique p (_ : M.mem p F) q q' (left : φ.toBinarySchema.denote ρ p q)
      (right : φ.toBinarySchema.denote ρ p q') : q = q' :=
    je_fragment_row_unique_l k.1 ((read p q).mp left) ((read p q').mp right)
  obtain ⟨G, cert⟩ := KP.d0_image_l k φ ρ F total unique
  exact ⟨G, fun q => (cert q).trans (exists_congr fun p => and_congr_right fun _ => read p q)⟩

theorem rows_l {ξ F G q : M.Domain} (g : Je_fragment_d ξ F G) (hq : M.mem q G) :
    ∃ x z, KPair_d M q x z := by
  obtain ⟨p, _, row⟩ := (g q).mp hq
  obtain ⟨x, _, z, _, _, pair⟩ := je_fragment_row_iff_l.mp row
  exact ⟨x, z, pair⟩

theorem entry_l (k : M.Models KP) {ξ F G x z : M.Domain} (g : Je_fragment_d ξ F G) :
    Rd_entry_d x z G ↔ ∃ y, Rd_entry_d x y F ∧ Ra_cut_d ξ y z := by
  constructor
  · rintro ⟨q, hq, qG⟩
    obtain ⟨p, pF, row⟩ := (g q).mp qG
    obtain ⟨x', y, z', hp, cut, hq'⟩ := je_fragment_row_iff_l.mp row
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hq'
    exact ⟨y, ⟨p, hp, pF⟩, cut⟩
  · rintro ⟨y, ⟨p, hp, pF⟩, cut⟩
    obtain ⟨q, hq⟩ := (kp_pair_l k).total x z
    have row := je_fragment_row_iff_l.mpr ⟨x, y, z, hp, cut, hq⟩
    exact ⟨q, hq, (g q).mpr ⟨p, pF, row⟩⟩

theorem of_entries_l (ext : Extensional M) {ξ F G : M.Domain}
    (rows : ∀ q, M.mem q G → ∃ x z, KPair_d M q x z)
    (read : ∀ x z, Rd_entry_d x z G ↔ ∃ y, Rd_entry_d x y F ∧ Ra_cut_d ξ y z) :
    Je_fragment_d ξ F G := by
  intro q
  constructor
  · intro qG
    obtain ⟨x, z, hq⟩ := rows q qG
    obtain ⟨y, ⟨p, hp, pF⟩, cut⟩ := (read x z).mp ⟨q, hq, qG⟩
    exact ⟨p, pF, je_fragment_row_iff_l.mpr ⟨x, y, z, hp, cut, hq⟩⟩
  · rintro ⟨p, pF, row⟩
    obtain ⟨x, y, z, hp, cut, hq⟩ := je_fragment_row_iff_l.mp row
    obtain ⟨q', hq', qG⟩ := (read x z).mpr ⟨y, ⟨p, hp, pF⟩, cut⟩
    exact kpair_unique_l M ext hq' hq ▸ qG

/-- 截取后的图保留原定义域，值均为截取界的子集。 -/
theorem domain_l (k : M.Models KP) {ξ A B F G : M.Domain}
    (fn : Fn0_d A B F) (g : Je_fragment_d ξ F G) :
    (∀ x, M.mem x A ↔ ∃ z, Rd_entry_d x z G) ∧
      (∀ x z, Rd_entry_d x z G → M.MemberSubset z ξ) ∧
      (∀ x z w, Rd_entry_d x z G → Rd_entry_d x w G → z = w) := by
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨y, _, hy⟩ := fn.2.1 x hx
      obtain ⟨z, cut⟩ := ra_cut_exists_l k ξ y
      exact ⟨z, (g.entry_l k).mpr ⟨y, hy, cut⟩⟩
    · rintro ⟨z, hz⟩
      obtain ⟨y, hy, _⟩ := (g.entry_l k).mp hz
      exact (fn.bound_l hy).1
  · refine ⟨?_, ?_⟩
    · intro x z hz t ht
      obtain ⟨_, _, cut⟩ := (g.entry_l k).mp hz
      exact ((ra_cut_iff_l.mp cut t).mp ht).2
    · intro x z w hxz hxw
      obtain ⟨y, hy, cut⟩ := (g.entry_l k).mp hxz
      obtain ⟨v, hv, cut'⟩ := (g.entry_l k).mp hxw
      obtain rfl := (fn0_function_l k fn).1.2 x y v hy hv
      exact ra_cut_unique_l k.1 cut cut'

/-- 两次长度截取给出直接截到较短长度的实际图。 -/
theorem nested_l (k : M.Models KP) {ξ η F G H : M.Domain}
    (inc : M.MemberSubset ξ η) (g : Je_fragment_d η F G) (h : Je_fragment_d ξ G H) :
    Je_fragment_d ξ F H := by
  apply of_entries_l k.1 (fun _ hq => h.rows_l hq)
  intro x z
  constructor
  · intro hxz
    obtain ⟨v, hxv, short⟩ := (h.entry_l k).mp hxz
    obtain ⟨y, hxy, long⟩ := (g.entry_l k).mp hxv
    refine ⟨y, hxy, ra_cut_iff_l.mpr fun t => ?_⟩
    rw [ra_cut_iff_l.mp short t, ra_cut_iff_l.mp long t]
    exact ⟨fun ⟨⟨ty, _⟩, tξ⟩ => ⟨ty, tξ⟩,
      fun ⟨ty, tξ⟩ => ⟨⟨ty, inc t tξ⟩, tξ⟩⟩
  · rintro ⟨y, hxy, short⟩
    obtain ⟨v, long⟩ := ra_cut_exists_l k η y
    have hxv : Rd_entry_d x v G := (g.entry_l k).mpr ⟨y, hxy, long⟩
    refine (h.entry_l k).mpr ⟨v, hxv, ra_cut_iff_l.mpr fun t => ?_⟩
    rw [ra_cut_iff_l.mp short t, ra_cut_iff_l.mp long t]
    exact ⟨fun ⟨ty, tξ⟩ => ⟨⟨ty, inc t tξ⟩, tξ⟩,
      fun ⟨⟨ty, _⟩, tξ⟩ => ⟨ty, tξ⟩⟩

end Je_fragment_d

end YesMetaZFC.SetTheory.InnerModel
