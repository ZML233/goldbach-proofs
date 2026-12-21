import Conjectures.YesMetaSetTheory.SharpMomegaFirstProjectumFromReplay.TopExtender
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite

/-! # Steel §3.2 的主动层及顶测度读回

被动扩张子序列和顶扩张子的测度查询用不同标签放在同一个 Jensen
载体上。顶查询的取值来自原派生图的测度集合，标签也为测度零的查询存在。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 用 ⟨zero,x⟩ 标记序列成员，用 ⟨one,⟨a,T⟩⟩ 标记顶测度查询。 -/
def Momega_active_predicate_d (X E F zero one A : M.Domain) : Prop :=
  ∀ p, M.mem p A ↔ M.mem p X ∧
    ((∃ x, M.mem x X ∧ M.mem x E ∧ KPair_d M p zero x) ∨
      ∃ a T q U, M.mem a X ∧ M.mem T X ∧ KPair_d M p one q ∧
        KPair_d M q a T ∧ Rd_entry_d a U F ∧ M.mem T U)

variable (Z : M.Models ZF)

theoremₛ momega_active_predicate_exists_l {X E F zero one : M.Domain}
    (ne : ∃ x, M.mem x X) :
    ∃ A c R, Momega_active_predicate_d X E F zero one A ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R := by
  obtainₛ A, read := ⟪p ∈ X |
    (∃ x ∈ X, x ∈ E ∧ KPair_d(p, zero, x)) ∨
      (∃ a ∈ X, ∃ T ∈ X, ∃ q U, KPair_d(p, one, q) ∧
        KPair_d(q, a, T) ∧ Rd_entry_d(a, U, F) ∧ T ∈ U)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have spec : Momega_active_predicate_d X E F zero one A := by
    intro p
    refine (read p).trans (and_congr_right fun _ => or_congr Iff.rfl ?_)
    exact ⟨fun ⟨a, aX, T, TX, q, U, h, h', row, large⟩ =>
      ⟨a, T, q, U, aX, TX, h, h', row, large⟩,
      fun ⟨a, T, q, U, aX, TX, h, h', row, large⟩ =>
        ⟨a, aX, T, TX, q, U, h, h', row, large⟩⟩
  obtain_dep ⟨c, R, code⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ne (fun x hx => ((spec x).mp hx).1)
  exact ⟨A, c, R, spec, code⟩

theoremₛ Momega_active_predicate_d.sequence_l {X E F zero one A p x : M.Domain}
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (pX : M.mem p X) (xX : M.mem x X) (tag : KPair_d M p zero x) :
    M.mem p A ↔ M.mem x E := by
  constructor
  · intro hp
    rcases ((active p).mp hp).2 with ⟨y, _, hy, hyTag⟩ | ⟨a, T, q, U, _, _, h, _, _, _⟩
    · exact (kpair_injective_l M hyTag tag).2 ▸ hy
    · exact (ne (kpair_injective_l M tag h).1).elim
  · intro hx
    exact (active p).mpr ⟨pX, Or.inl ⟨x, xX, hx, tag⟩⟩

theoremₛ Momega_active_predicate_d.measure_l
    {ω κ L X E F zero one A p q a T U : M.Domain}
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (family : Em_source_d ω κ L X F) (row : Rd_entry_d a U F)
    (pX : M.mem p X) (aX : M.mem a X) (TX : M.mem T X)
    (tag : KPair_d M p one q) (pair : KPair_d M q a T) :
    M.mem p A ↔ M.mem T U := by
  constructor
  · intro hp
    rcases ((active p).mp hp).2 with ⟨x, _, _, h⟩ | ⟨b, T', r, V, _, _, h, g, bv, large⟩
    · exact (ne (kpair_injective_l M h tag).1).elim
    · obtain rfl := (kpair_injective_l M h tag).2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M g pair
      exact family.function _ _ _ bv row ▸ large
  · intro h
    exact (active p).mpr ⟨pX, Or.inr ⟨a, T, q, U, aX, TX, tag, pair, row, h⟩⟩

include Z in
/-- 每个有限支撑及源内集合都能形成同一载体内的查询码。 -/
theoremₛ momega_active_query_exists_l {ω κ L X E F zero one A n a T U : M.Domain}
    (hw : M.IsOmega ω) (cl : Rd_closed_d X) (oneX : M.mem one X)
    (support : M.MemberSubset L X) (hn : M.mem n ω) (ha : Fn0_d n L a)
    (TX : M.mem T X) (ne : zero ≠ one)
    (active : Momega_active_predicate_d X E F zero one A)
    (family : Em_source_d ω κ L X F) (row : Rd_entry_d a U F) :
    ∃ p q, M.mem p X ∧ KPair_d M p one q ∧ KPair_d M q a T ∧
      (M.mem p A ↔ M.mem T U) := by
  have aX := rd_finite_seq_mem_l Z hw cl oneX hn (fn0_function_l (ZF.modelsKP Z) (ha.mono_target_l support))
  obtain_dep ⟨q, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total a T
  have qX := cl .opair a T a aX TX aX q (rd_opair_value_l Z.1 pair)
  obtain_dep ⟨p, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total one q
  have pX := cl .opair one q one oneX qX oneX p (rd_opair_value_l Z.1 tag)
  exact ⟨p, q, pX, tag, pair, active.measure_l ne family row pX aX TX tag pair⟩

/-- 有界真值查询先在被动层分离，再经原派生图读成主动原子。 -/
theoremₛ sharp4MOmega_active_delta_l
    {ω E B P Q α β X Y j κ k L S F zero one A c R n a U : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ob : M.IsOrdinal β)
    (source : Ja_value_d E α X) (target : Ja_value_d B β Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y Q j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (bound : M.MemberSubset L k) (support : M.MemberSubset L X)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F) (family : Em_source_d ω κ L X F)
    (active : Momega_active_predicate_d X E F zero one A) (code : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (oneX : M.mem one X) (ne : zero ≠ one)
    (hn : M.mem n ω) (ha : Fn0_d n L a) (row : Rd_entry_d a U F)
    {r} (φ : Delta0UnarySchema r) (ρ η : Env M r)
    (params : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (ρ.bound i) (η.bound i) j) :
    ∃ T p q, M.mem T X ∧ M.mem p X ∧ KPair_d M p one q ∧ KPair_d M q a T ∧
      (∀ s, M.mem s T ↔ Fn0_d n κ s ∧ φ.toUnarySchema.denote ρ s) ∧
      (M.PairMember (kp_pair_l (ZF.modelsKP Z)) p p R ↔ φ.toUnarySchema.denote η a) := by
  obtain_dep ⟨T, TX, read, large⟩ := sharp4MOmega_top_measure_delta_l Z hw oa ob source target emb crit
    bound derived hn ha row φ ρ η params
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa source).1
  obtain_dep ⟨p, q, pX, tag, pair, hit⟩ :=
    momega_active_query_exists_l Z hw cl oneX support hn ha TX ne active family row
  exact ⟨T, p, q, TX, pX, tag, pair, read, (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) code p p).1.trans (hit.trans large)⟩

end YesMetaZFC.SetTheory.InnerModel
