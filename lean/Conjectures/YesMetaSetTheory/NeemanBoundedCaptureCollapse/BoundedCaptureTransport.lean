import Conjectures.YesMetaSetTheory.NeemanBoundedCaptureCollapse.BoundedCaptureSlice

/-! # Neeman 4.3.4 的捕获表搬运

投影及原偏序留在共同背景。初等图只搬运表本身，并固定所有用作参数
的投影值和原定义域。逐条件比较读回的实际图。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable {ω c d X R Y S j : M.Domain}
  (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
  (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
include Z hw tx ty mx my map

/-- 原表和像表满足同一条件加强法则。所用投影可以在源载体外。 -/
theoremₛ it_capture_monotone_move_l {A O z F P W W' : M.Domain}
    (projection : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F A P)
    (low : ∀ a, M.mem a P → Rd_entry_d a a j) (ww : Rd_entry_d W W' j) :
    It_capture_monotone_d A O z F W ↔ It_capture_monotone_d A O z F W' := by
  have characterize (U : M.Domain) : It_capture_monotone_d A O z F U ↔
      ∀ p q a b, Below_d M A O z p q → Rd_entry_d q a F → Rd_entry_d p b F →
        ∀ w, Rd_entry_d w a U → Rd_entry_d w b U := by
    constructor
    · intro stronger p q a b below qa pb w wa
      obtain_dep ⟨b', pb', wb'⟩ := stronger p q (projection.input_mem_of_pairMember qa) below w ⟨a, qa, wa⟩
      exact (projection.1.2 p b' b pb' pb) ▸ wb'
    · intro strengthen p q _ below w
      rintro ⟨a, qa, wa⟩
      obtain_dep ⟨b, _, pb⟩ := projection.2.2 p below.1
      exact ⟨b, pb, strengthen p q a b below qa pb w wa⟩
  have fiber a b (ha : Rd_entry_d a a j) (hb : Rd_entry_d b b j) :
      (∀ w, Rd_entry_d w a W → Rd_entry_d w b W) ↔
        ∀ w, Rd_entry_d w a W' → Rd_entry_d w b W' := by
    let ρ (U : M.Domain) : Env M 3 := ⟨Fin.cases U (Fin.cases a (fun _ => b)), fun _ => U⟩
    let φ : Formula 1 4 := .imp (rd_entry0_m .newest (.bound 2) (.bound 1))
      (rd_entry0_m .newest (.bound 3) (.bound 1))
    have sat U w : Formula.satisfies ((ρ U).push w) φ ↔
        Rd_entry_d w a U → Rd_entry_d w b U := by
      simp only [φ, Formula.satisfies_imp_iff, rd_entry0_sat_l Z.1] <;> rfl
    have moved := map.forall_delta_l Z hw tx ty mx my φ
      (by exact ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩)
      (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
      (ρ W) (ρ W') (Fin.cases ww (Fin.cases ha (fun _ => hb)))
    constructor
    · intro h w row
      have inside := (rd_entry_transitive_l ty (map.1.1.output_mem_of_pairMember ww) row).1
      exact (sat W' w).mp (moved.mp (fun v _ => (sat W v).mpr (h v)) w inside) row
    · intro h w row
      have inside := (rd_entry_transitive_l tx (map.1.1.input_mem_of_pairMember ww) row).1
      exact (sat W w).mp (moved.mpr (fun v _ => (sat W' v).mpr (h v)) w inside) row
  rw [characterize W, characterize W']
  exact ⟨fun h p q a b below qa pb =>
      (fiber a b (low a (projection.output_mem_of_pairMember qa))
        (low b (projection.output_mem_of_pairMember pb))).mp (h p q a b below qa pb),
    fun h p q a b below qa pb =>
      (fiber a b (low a (projection.output_mem_of_pairMember qa))
        (low b (projection.output_mem_of_pairMember pb))).mpr (h p q a b below qa pb)⟩

/-- 对泛型中的每个原条件，像表的纤维是原纤维经初等图作用于值的结果。 -/
theoremₛ it_capture_graph_move_l {A F P W W' D : M.Domain} {H : M.Domain → Prop}
    (projection : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F A P)
    (low : ∀ a, M.mem a P → Rd_entry_d a a j) (ww : Rd_entry_d W W' j)
    (dd : Rd_entry_d D D j) (point : ∀ x, M.mem x D → Rd_entry_d x x j)
    (bound : ∀ p, H p → ∀ x y, It_capture_graph_at_d F W x y p → M.mem x D)
    (single : ∀ p, H p → ∀ x y v, It_capture_graph_at_d F W x y p →
      It_capture_graph_at_d F W x v p → y = v) :
    ∀ p, H p → ∀ x y', It_capture_graph_at_d F W' x y' p ↔
      ∃ y, Rd_entry_d y y' j ∧ It_capture_graph_at_d F W x y p := by
  intro p hp x y'
  constructor
  · rintro ⟨a, pa, row'⟩
    have aa := low a (projection.output_mem_of_pairMember pa)
    have hx := it_capture_slice_domain_move_l Z hw tx ty mx my map ww dd aa
      (fun u v row => bound p hp u v ⟨a, pa, row⟩) x y' row'
    have xx := point x hx
    obtain_dep ⟨y, row⟩ := (it_capture_slice_exists_move_l Z hw tx ty mx my map ww xx aa).mpr ⟨y', row'⟩
    have yX := (it_capture_slice_mem_l tx (map.1.1.input_mem_of_pairMember ww) row).2
    obtain_dep ⟨v, _, yv⟩ := map.1.1.2.2 y yX
    have same := it_capture_slice_only_move_l Z hw tx ty mx my map ww xx yv aa
      (fun t hit => single p hp x t y ⟨a, pa, hit⟩ ⟨a, pa, row⟩) y' row'
    exact ⟨y, same.symm ▸ yv, a, pa, row⟩
  · rintro ⟨y, yy, a, pa, row⟩
    have xx := point x (bound p hp x y ⟨a, pa, row⟩)
    have aa := low a (projection.output_mem_of_pairMember pa)
    exact ⟨a, pa, (it_capture_slice_move_l Z hw tx ty mx my map ww xx yy aa).mp row⟩

/-- 源内的可数传递覆盖固定定义域。由 j 的实际图读出像表，并沿原泛型求值。 -/
theoremₛ it_capture_transport_l {A O z F P W D C e : M.Domain} {H : M.Domain → Prop}
    (projection : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F A P) (low : ∀ a, M.mem a P → Rd_entry_d a a j)
    (omega_mem : M.mem ω X) (hW : M.mem W X)
    (hC : M.mem C X) (transitive : M.TransitiveSet C) (hD : M.mem D C)
    (he : M.mem e X) (count : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C ω)
    (stronger : It_capture_monotone_d A O z F W)
    (bound : ∀ p, H p → ∀ x y, It_capture_graph_at_d F W x y p → M.mem x D)
    (single : ∀ p, H p → ∀ x y v, It_capture_graph_at_d F W x y p →
      It_capture_graph_at_d F W x v p → y = v) :
    ∃ W', M.mem W' Y ∧ Rd_entry_d W W' j ∧ It_capture_monotone_d A O z F W' ∧
      ∀ x y', (∃ p, H p ∧ It_capture_graph_at_d F W' x y' p) ↔
        ∃ y, Rd_entry_d y y' j ∧ ∃ p, H p ∧ It_capture_graph_at_d F W x y p := by
  obtain_dep ⟨_, fixed, _⟩ := map.countable_fixed_l Z hw tx ty mx my omega_mem hC transitive he count
  obtain_dep ⟨W', hW', ww⟩ := map.1.1.2.2 W hW
  have rows := it_capture_graph_move_l Z hw tx ty mx my map projection low ww (fixed D hD)
    (fun x hx => fixed x (transitive D hD x hx)) bound single
  refine ⟨W', hW', ww, (it_capture_monotone_move_l Z hw tx ty mx my map projection low ww).mp stronger, ?_⟩
  intro x y'
  constructor
  · rintro ⟨p, hp, edge⟩
    obtain_dep ⟨y, yy, row⟩ := (rows p hp x y').mp edge
    exact ⟨y, yy, p, hp, row⟩
  · rintro ⟨y, yy, p, hp, row⟩
    exact ⟨p, hp, (rows p hp x y').mpr ⟨y, yy, row⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
