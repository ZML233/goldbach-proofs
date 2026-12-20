import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import Conjectures.YesMetaSetTheory.NeemanBoundedCaptureComposition.BoundedCaptureCombine

/-! # 投影表纤维的有界公式

通过两层 Kuratowski 对在原表内界住图的输入和值。这使传递载体间的
初等图可以搬运整条纤维的存在性、定义域限制和唯一性。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

private set_predicate It_capture_slice0_d / it_capture_slice0_m (W x y a) in M :=
  ⟪∃ p ∈ W, ∃ s ∈ p, ∃ w ∈ s, kpair0_sat_l(p,w,a) ∧ kpair0_sat_l(w,x,y)⟫

private theorem it_capture_slice0_delta_l {n} (W x y a : Term n) :
    (it_capture_slice0_m W x y a).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (kpair0_delta_l ..))))

private theorem it_capture_slice0_iff_l {W x y a : M.Domain} :
    It_capture_slice0_d W x y a ↔ It_capture_graph_slice_d W x y a := by
  constructor
  · rintro ⟨p, hp, s, _, w, _, tag, pair⟩
    exact ⟨w, pair, p, tag, hp⟩
  · rintro ⟨w, pair, p, tag, hp⟩
    obtain_dep ⟨s, hs, hw⟩ := (kpair_union_l M tag w).mpr (Or.inl rfl)
    exact ⟨p, hp, s, hs, w, hw, tag, pair⟩

private set_predicate It_capture_input0_d / it_capture_input0_m (W x a) in M :=
  ⟪∃ p ∈ W, ∃ s ∈ p, ∃ w ∈ s, kpair0_sat_l(p,w,a) ∧
    ∃ t ∈ w, ∃ y ∈ t, kpair0_sat_l(w,x,y)⟫

private theorem it_capture_input0_delta_l {n} (W x a : Term n) :
    (it_capture_input0_m W x a).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))))

private theorem it_capture_input0_iff_l {W x a : M.Domain} :
    It_capture_input0_d W x a ↔ ∃ y, It_capture_graph_slice_d W x y a := by
  constructor
  · rintro ⟨p, hp, _, _, w, _, tag, _, _, y, _, pair⟩
    exact ⟨y, w, pair, p, tag, hp⟩
  · rintro ⟨y, w, pair, p, tag, hp⟩
    obtain_dep ⟨s, hs, hw⟩ := (kpair_union_l M tag w).mpr (Or.inl rfl)
    obtain_dep ⟨t, ht, hy⟩ := (kpair_union_l M pair y).mpr (Or.inr rfl)
    exact ⟨p, hp, s, hs, w, hw, tag, t, ht, y, hy, pair⟩

theoremₛ it_capture_slice_mem_l {X W x y a : M.Domain} (tr : M.TransitiveSet X)
    (hW : M.mem W X) (row : It_capture_graph_slice_d W x y a) : M.mem x X ∧ M.mem y X := by
  obtain_dep ⟨w, pair, wa⟩ := row
  exact pair.mem_l M tr (rd_entry_transitive_l tr hW wa).1

section

variable (Z : M.Models ZF)

variable {ω c d X R Y S j : M.Domain}
  (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
  (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
include Z hw tx ty mx my map

theoremₛ it_capture_slice_move_l {W W' x x' y y' a a' : M.Domain}
    (ww : Rd_entry_d W W' j) (xx : Rd_entry_d x x' j) (yy : Rd_entry_d y y' j)
    (aa : Rd_entry_d a a' j) :
    It_capture_graph_slice_d W x y a ↔ It_capture_graph_slice_d W' x' y' a' := by
  let ρ (U v z b : M.Domain) : Env M 4 :=
    ⟨Fin.cases U (Fin.cases v (Fin.cases z (fun _ => b))), fun _ => U⟩
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tx ty mx my map
    (it_capture_slice0_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3))
    (it_capture_slice0_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
    (it_capture_slice0_delta_l ..) (ρ W x y a) (ρ W' x' y' a')
    (Fin.cases ww (Fin.cases xx (Fin.cases yy (fun _ => aa))))
  simpa only [it_capture_slice0_sat_l Z.1, it_capture_slice0_iff_l] using! moved

theoremₛ it_capture_slice_exists_move_l {W W' x x' a a' : M.Domain}
    (ww : Rd_entry_d W W' j) (xx : Rd_entry_d x x' j) (aa : Rd_entry_d a a' j) :
    (∃ y, It_capture_graph_slice_d W x y a) ↔ ∃ y, It_capture_graph_slice_d W' x' y a' := by
  let ρ (U v b : M.Domain) : Env M 3 := ⟨Fin.cases U (Fin.cases v (fun _ => b)), fun _ => U⟩
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tx ty mx my map
    (it_capture_input0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2))
    (it_capture_input0_m_freeClosed _ _ _ rfl rfl rfl)
    (it_capture_input0_delta_l ..) (ρ W x a) (ρ W' x' a') (Fin.cases ww (Fin.cases xx (fun _ => aa)))
  simpa only [it_capture_input0_sat_l Z.1, it_capture_input0_iff_l] using! moved

/-- 定义域条件覆盖目标纤维的全部新点。 -/
theoremₛ it_capture_slice_domain_move_l {W W' D D' a a' : M.Domain}
    (ww : Rd_entry_d W W' j) (dd : Rd_entry_d D D' j) (aa : Rd_entry_d a a' j)
    (bound : ∀ x y, It_capture_graph_slice_d W x y a → M.mem x D) :
    ∀ x y, It_capture_graph_slice_d W' x y a' → M.mem x D' := by
  let ρ (U E b : M.Domain) : Env M 3 := ⟨Fin.cases U (Fin.cases E (fun _ => b)), fun _ => U⟩
  let φ : Formula 1 4 := .imp (it_capture_input0_m (.bound 1) .newest (.bound 3)) (.mem .newest (.bound 2))
  have sat (U E b x : M.Domain) : Formula.satisfies ((ρ U E b).push x) φ ↔
      (∃ y, It_capture_graph_slice_d U x y b) → M.mem x E := by
    simp only [φ, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, it_capture_input0_sat_l Z.1,
      it_capture_input0_iff_l] <;> rfl
  have moved := map.forall_delta_l Z hw tx ty mx my φ
    (by exact ⟨it_capture_input0_m_freeClosed _ _ _ rfl rfl rfl, ⟨rfl, rfl⟩⟩)
    (.imp (it_capture_input0_delta_l ..) (.mem ..))
    (ρ W D a) (ρ W' D' a') (Fin.cases ww (Fin.cases dd (fun _ => aa)))
  intro x y hit
  have hx := (it_capture_slice_mem_l ty (map.1.1.output_mem_of_pairMember ww) hit).1
  have src z (_ : M.mem z X) := (sat W D a z).mpr (fun ⟨v, hv⟩ => bound z v hv)
  exact (sat W' D' a' x).mp (moved.mp src x hx) ⟨y, hit⟩

/-- 逐纤维唯一性覆盖像外候选，因此同一纤维在搬运后没有新值。 -/
theoremₛ it_capture_slice_only_move_l {W W' x x' y y' a a' : M.Domain}
    (ww : Rd_entry_d W W' j) (xx : Rd_entry_d x x' j) (yy : Rd_entry_d y y' j)
    (aa : Rd_entry_d a a' j)
    (only : ∀ v, It_capture_graph_slice_d W x v a → v = y) :
    ∀ v, It_capture_graph_slice_d W' x' v a' → v = y' := by
  let ρ (U z b q : M.Domain) : Env M 4 :=
    ⟨Fin.cases U (Fin.cases z (Fin.cases b (fun _ => q))), fun _ => U⟩
  let φ : Formula 1 5 := .imp (it_capture_slice0_m (.bound 1) (.bound 2) .newest (.bound 3))
    (Formula.extensionalEq .newest (.bound 4))
  have sat (U z b q v : M.Domain) : Formula.satisfies ((ρ U z b q).push v) φ ↔
      It_capture_graph_slice_d U z v b → v = q := by
    simp only [φ, Formula.satisfies_imp_iff, Formula.satisfies_extensionalEq_iff_eq Z.1,
      it_capture_slice0_sat_l Z.1, it_capture_slice0_iff_l] <;> rfl
  have moved := map.forall_delta_l Z hw tx ty mx my φ
    (by exact ⟨it_capture_slice0_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
      (Formula.extensionalEq_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩⟩)
    (.imp (it_capture_slice0_delta_l ..) (.atom ..))
    (ρ W x a y) (ρ W' x' a' y') (Fin.cases ww (Fin.cases xx (Fin.cases aa (fun _ => yy))))
  intro v hv
  have inside := (it_capture_slice_mem_l ty (map.1.1.output_mem_of_pairMember ww) hv).2
  exact (sat W' x' a' y' v).mp (moved.mp (fun z _ => (sat W x a y z).mpr (only z)) v inside) hv

end

end YesMetaZFC.SetTheory.LargeCardinal
