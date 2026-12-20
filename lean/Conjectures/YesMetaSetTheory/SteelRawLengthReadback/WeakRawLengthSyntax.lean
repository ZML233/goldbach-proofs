import Conjectures.YesMetaSetTheory.SteelRawMoveCanonicalChallenge.WeakRawLengthNumbering

/-! # 树长根实码的序数语法

整张图须有零号根并满足外延性。根的前驱须对前驱封闭，且由严格边线序。
这些条件只量化原关系载体上的编号。二值性与良基性另由同一张图的读法给出。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

set_predicate It_weak_raw_length_shape_d / it_weak_raw_length_shape_m (z A R) in M
    using (Extensional M) :=
  ⟪z ∈ A ∧ wc_ext_sat_l(A,R) ∧
    (∀ b ∈ A, ∀ a ∈ A, rd_entry0_sat_l(a,b,R) → rd_entry0_sat_l(b,z,R) →
      rd_entry0_sat_l(a,z,R)) ∧
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, rd_entry0_sat_l(a,z,R) →
      rd_entry0_sat_l(b,z,R) → rd_entry0_sat_l(c,z,R) →
      rd_entry0_sat_l(a,b,R) → rd_entry0_sat_l(b,c,R) → rd_entry0_sat_l(a,c,R)) ∧
    ∀ a ∈ A, ∀ b ∈ A, rd_entry0_sat_l(a,z,R) → rd_entry0_sat_l(b,z,R) →
      Formula.satisfies_extensionalEq_iff_eq(a,b) ∨ rd_entry0_sat_l(a,b,R) ∨
      rd_entry0_sat_l(b,a,R)⟫

variable (Z : M.Models ZF)

private theorem weak_length_iso_edge_l {A R U F a b x y : M.Domain}
    (iso : Wc_iso_d A R U F) (ax : Rd_entry_d a x F) (byr : Rd_entry_d b y F) :
    Rd_entry_d a b R ↔ M.mem x y :=
  iso.member a (iso.function.bound_l ax).1 b (iso.function.bound_l byr).1
    x (iso.function.bound_l ax).2 y (iso.function.bound_l byr).2 ax byr

include Z in
private theorem weak_length_shape_of_root_l {z A R U F α : M.Domain}
    (iso : Wc_iso_d A R U F) (root : Rd_entry_d z α F) (ord : M.IsOrdinal α) :
    It_weak_raw_length_shape_d z A R := by
  refine ⟨(iso.function.bound_l root).1, iso.extensional_l Z.1, ?_, ?_, ?_⟩
  · intro b hb a ha ab bz
    obtain ⟨x, _, ax⟩ := iso.function.2.1 a ha
    obtain ⟨y, _, byf⟩ := iso.function.2.1 b hb
    exact (weak_length_iso_edge_l iso ax root).mpr
      (ord.transitive y ((weak_length_iso_edge_l iso byf root).mp bz)
        x ((weak_length_iso_edge_l iso ax byf).mp ab))
  · intro a ha b hb c hc az bz cz ab bc
    obtain ⟨x, _, ax⟩ := iso.function.2.1 a ha
    obtain ⟨y, _, byf⟩ := iso.function.2.1 b hb
    obtain ⟨w, _, cw⟩ := iso.function.2.1 c hc
    exact (weak_length_iso_edge_l iso ax cw).mpr
      (ord.wellOrder.linear.trans x ((weak_length_iso_edge_l iso ax root).mp az)
        y ((weak_length_iso_edge_l iso byf root).mp bz) w ((weak_length_iso_edge_l iso cw root).mp cz)
        ((weak_length_iso_edge_l iso ax byf).mp ab) ((weak_length_iso_edge_l iso byf cw).mp bc))
  · intro a ha b hb az bz
    obtain ⟨x, _, ax⟩ := iso.function.2.1 a ha
    obtain ⟨y, _, byf⟩ := iso.function.2.1 b hb
    rcases ord.compare_eq_l Z.1 ((weak_length_iso_edge_l iso ax root).mp az)
      ((weak_length_iso_edge_l iso byf root).mp bz) with eq | xy | yx
    · exact Or.inl ((iso.bijection_l (ZF.modelsKP Z)).1.2 a b y (eq ▸ ax) byf)
    · exact Or.inr (Or.inl ((weak_length_iso_edge_l iso ax byf).mpr xy))
    · exact Or.inr (Or.inr ((weak_length_iso_edge_l iso byf ax).mpr yx))

include Z in
private theorem weak_length_ordinal_of_root_l {z A R U F α : M.Domain}
    (iso : Wc_iso_d A R U F) (root : Rd_entry_d z α F) (shape : It_weak_raw_length_shape_d z A R) :
    M.IsOrdinal α := by
  obtain ⟨_, _, closed, trans, total⟩ := shape
  have αU := (iso.function.bound_l root).2
  have pred (x : M.Domain) (hx : M.mem x α) :
      ∃ a, M.mem a A ∧ Rd_entry_d a x F ∧ Rd_entry_d a z R := by
    obtain ⟨a, ha, ax⟩ := iso.onto x (iso.transitive α αU x hx)
    exact ⟨a, ha, ax, (weak_length_iso_edge_l iso ax root).mpr hx⟩
  have compare (x : M.Domain) (hx : M.mem x α) (y : M.Domain) (hy : M.mem y α) :
      M.SameMembers x y ∨ M.mem x y ∨ M.mem y x := by
    obtain ⟨a, ha, ax, az⟩ := pred x hx
    obtain ⟨b, hb, byf, bz⟩ := pred y hy
    rcases total a ha b hb az bz with eq | ab | ba
    · subst b
      have eq := (fn0_function_l (ZF.modelsKP Z) iso.function).1.2 a x y ax byf
      subst y
      exact Or.inl (fun _ => Iff.rfl)
    · exact Or.inr (Or.inl ((weak_length_iso_edge_l iso ax byf).mp ab))
    · exact Or.inr (Or.inr ((weak_length_iso_edge_l iso byf ax).mp ba))
  refine ⟨?_, ⟨⟨fun x _ => KP.mem_irrefl_d (ZF.modelsKP Z) x, ?_, compare⟩, ?_⟩⟩
  · intro y hy x xy
    obtain ⟨b, hb, byf, bz⟩ := pred y hy
    obtain ⟨a, ha, ax⟩ := iso.onto x (iso.transitive y (iso.function.bound_l byf).2 x xy)
    exact (weak_length_iso_edge_l iso ax root).mp
      (closed b hb a ha ((weak_length_iso_edge_l iso ax byf).mpr xy) bz)
  · intro x hx y hy w hw xy yw
    obtain ⟨a, ha, ax, az⟩ := pred x hx
    obtain ⟨b, hb, byf, bz⟩ := pred y hy
    obtain ⟨c, hc, cw, cz⟩ := pred w hw
    exact (weak_length_iso_edge_l iso ax cw).mp (trans a ha b hb c hc az bz cz
      ((weak_length_iso_edge_l iso ax byf).mpr xy) ((weak_length_iso_edge_l iso byf cw).mpr yw))
  · intro S sub nonempty
    obtain ⟨x, hx, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) nonempty
    refine ⟨x, hx, fun y hy => ?_⟩
    rcases compare x (sub x hx) y (sub y hy) with same | xy | yx
    · exact Or.inl same
    · exact Or.inr xy
    · exact (minimal y hy yx).elim

/-- 序数读值等价于二值性、原数字关系的序数语法及整张原图的良基性。
    反向直接坍塌原关系，因此生成的读值可供阶段行继续使用。 -/
theorem it_weak_raw_length_ordinal_iff_l {ω z l A R : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z) (read : Wo_read_d (kp_pair_l (ZF.modelsKP Z)) ω l A R) :
    (∃ α, Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α ∧ M.IsOrdinal α) ↔
      Bc_binary_d ω l ∧ It_weak_raw_length_shape_d z A R ∧ Wf_rel_d A R := by
  constructor
  · rintro ⟨α, code, ord⟩
    obtain ⟨binary, o, A', R', U, F, _, empty', read', iso, root⟩ := code
    obtain ⟨sameA, sameR⟩ := read.unique_l Z read'
    subst A' R'
    have eq := Z.1.eq_of_same_members o z (fun x => iff_of_false (empty' x) (empty x))
    subst o
    exact ⟨binary, weak_length_shape_of_root_l Z iso root ord, iso.well_founded_l (ZF.modelsKP Z)⟩
  · rintro ⟨binary, shape, wf⟩
    obtain ⟨U, F, iso⟩ := wc_iso_exists_l (ZF.modelsKP Z) (ZF.separates_l Z) wf shape.2.1
    obtain ⟨α, _, root⟩ := iso.function.2.1 z shape.1
    have zω := num_mem_l Z.1 (k := 0) hω empty
    exact ⟨α, ⟨binary, z, A, R, U, F, zω, empty, read, iso, root⟩,
      weak_length_ordinal_of_root_l Z iso root shape⟩

private theorem weak_length_number_read_l {ω l z A R U F α a x : M.Domain}
    (binary : Bc_binary_d ω l) (zω : M.mem z ω) (empty : ∀ v, ¬ M.mem v z)
    (read : Wo_read_d (kp_pair_l (ZF.modelsKP Z)) ω l A R) (iso : Wc_iso_d A R U F) (root : Rd_entry_d z α F) :
    Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω l α a x ↔ Rd_entry_d a x F ∧ M.mem x α := by
  obtain ⟨V, bounded, bits, field, rel, edge⟩ := read
  have diag i := (field i).trans (bits i i)
  have strict i j := (edge i j).trans (and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => bits i j)
  constructor
  · rintro ⟨_, hx, _, A', R', U', F', _, _, sameCode, _, ax⟩
    obtain ⟨_, diag', rel', strict', iso'⟩ := sameCode
    have sameA := Z.1.eq_of_same_members A A' (fun i => (diag i).trans (diag' i).symm)
    subst A'
    have sameR := rel.eq_of_pairMember_iff Z.1 rel' (fun i j => (strict i j).trans (strict' i j).symm)
    subst R'
    have sameF := iso.graph_unique_l Z iso'
    subst F'
    exact ⟨ax, hx⟩
  · rintro ⟨ax, hx⟩
    have aω := (bounded.2 a a ((field a).mp (iso.function.bound_l ax).1)).1
    exact ⟨aω, hx, z, A, R, U, F, zω, empty, ⟨binary, diag, rel, strict, iso⟩, root, ax⟩

/-- 已取得序数读值后，第 9 轮的树长编号恰为原图限制到零号根前驱的关系。
    阶段表和树边继续使用同一组原编号。 -/
theorem it_weak_raw_length_numbering_restrict_l {ω J z l α t q g T Q G A R : M.Domain}
    (empty : ∀ x, ¬ M.mem x z) (read : Wo_read_d (kp_pair_l (ZF.modelsKP Z)) ω l A R)
    (length : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α) (tables : It_weak_raw_tables_d (kp_pair_l (ZF.modelsKP Z)) ω J l α t q g T Q G) :
    ∃ D L e, M.MemberSubset D ω ∧ M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) L D ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D α ∧
      (∀ a, M.mem a D ↔ Rd_entry_d a z R) ∧
      (∀ a b, Rd_entry_d a b L ↔ M.mem a D ∧ M.mem b D ∧ Rd_entry_d a b R) ∧
      (∀ a x, Rd_entry_d a x e ↔ Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω l α a x) ∧
      (∀ a b x y, Rd_entry_d a x e → Rd_entry_d b y e →
        (Rd_entry_d x y T ↔ It_weak_raw_tree_bit_d (kp_pair_l (ZF.modelsKP Z)) ω t a b)) := by
  obtain ⟨D, L, e, sub, rel, enum, number, edge⟩ := it_weak_raw_length_numbering_l Z length tables
  obtain ⟨binary, o, A', R', U, F, oω, empty', read', iso, root⟩ := length
  obtain ⟨sameA, sameR⟩ := read.unique_l Z read'
  subst A' R'
  have eq := Z.1.eq_of_same_members o z (fun x => iff_of_false (empty' x) (empty x))
  subst o
  have coordinate a x : Rd_entry_d a x e ↔ Rd_entry_d a x F ∧ M.mem x α :=
    (number a x).trans (weak_length_number_read_l Z binary oω empty read iso root)
  have bounded a b (ab : Rd_entry_d a b R) : M.mem a A ∧ M.mem b A := by
    obtain ⟨_, _, _, _, _, rawEdge⟩ := read
    obtain ⟨ha, hb, _, _⟩ := (rawEdge a b).mp ab
    exact ⟨ha, hb⟩
  have domain a : M.mem a D ↔ Rd_entry_d a z R := by
    constructor
    · intro ha
      obtain ⟨x, _, ax⟩ := enum.1.1.2.2 a ha
      obtain ⟨af, hx⟩ := (coordinate a x).mp ax
      exact (weak_length_iso_edge_l iso af root).mpr hx
    · intro az
      obtain ⟨x, _, ax⟩ := iso.function.2.1 a (bounded a z az).1
      exact enum.1.1.input_mem_of_pairMember
        ((coordinate a x).mpr ⟨ax, (weak_length_iso_edge_l iso ax root).mp az⟩)
  refine ⟨D, L, e, sub, rel, enum, domain, ?_, number, fun a b x y ax byf => (edge a b x y ax byf).2⟩
  intro a b
  have compare (ha : M.mem a D) (hb : M.mem b D) : Rd_entry_d a b L ↔ Rd_entry_d a b R := by
    obtain ⟨x, _, ax⟩ := enum.1.1.2.2 a ha
    obtain ⟨y, _, byf⟩ := enum.1.1.2.2 b hb
    exact (edge a b x y ax byf).1.trans
      (weak_length_iso_edge_l iso ((coordinate a x).mp ax).1 ((coordinate b y).mp byf).1).symm
  exact ⟨fun ab => ⟨(rel.2 a b ab).1, (rel.2 a b ab).2, (compare (rel.2 a b ab).1 (rel.2 a b ab).2).mp ab⟩,
    fun ⟨ha, hb, ab⟩ => (compare ha hb).mpr ab⟩

end YesMetaZFC.SetTheory.LargeCardinal
