import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterOrderChart
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterSingleSigns
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.DeletedGraphRegular
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.TwoLayerAxis

open scoped Classical BigOperators
open Finset StarterResearch

namespace StarterTwoLayer

variable {p : ℕ} [Fact p.Prime]

def completedWingPoint (b : Bool) (w : ZMod p) : StarterSingle.Vertex p ↪ Vert p where
  toFun
    | none => (!b,w)
    | some x => (b,x)
  inj' x y h := by
    cases b <;> cases x <;> cases y <;> simp_all

noncomputable def completedWingEdge (b : Bool) (w : ZMod p) : StarterSingle.Edge p ↪ Edge p where
  toFun e := ⟨e.val.map (completedWingPoint b w),StarterSingle.notDiag_map (completedWingPoint b w) _ e.prop⟩
  inj' x y h :=
    Subtype.ext ((Sym2.map.injective (completedWingPoint b w).injective) (congrArg Subtype.val h))

def leftChart (w : ZMod p) (i : Fin (p+1)) : Fin (p+p) :=
  Fin.lastCases (Fin.natAdd p ((ZMod.finEquiv p).symm w)) (Fin.castAdd p) i

def rightChart (w : ZMod p) (i : Fin (p+1)) : Fin (p+p) :=
  Fin.cases (Fin.castAdd p ((ZMod.finEquiv p).symm w)) (Fin.natAdd p) i

theorem leftChart_strict (w : ZMod p) : StrictMono (leftChart w) := by
  intro i j
  refine Fin.lastCases ?_ (fun x => ?_) i
  · intro h
    exact ((Fin.le_last j).not_gt h).elim
  · refine Fin.lastCases ?_ (fun y => ?_) j
    · intro h
      have hx := x.isLt
      simp only [leftChart,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.lt_def,
        Fin.val_castAdd,Fin.val_natAdd]
      omega
    · intro h
      have hxy : x.val < y.val := h
      simpa only [leftChart,Fin.lastCases_castSucc,Fin.lt_def,Fin.val_castAdd] using hxy

theorem rightChart_strict (w : ZMod p) : StrictMono (rightChart w) := by
  intro i j
  refine Fin.cases ?_ (fun x => ?_) i
  · refine Fin.cases ?_ (fun y => ?_) j
    · exact fun h => (lt_irrefl _ h).elim
    · intro h
      have hx := ((ZMod.finEquiv p).symm w).isLt
      change ((ZMod.finEquiv p).symm w).val < p + y.val
      omega
  · refine Fin.cases ?_ (fun y => ?_) j
    · exact fun h => (Fin.zero_le _).not_gt h |>.elim
    · intro h
      have hxy : x.val+1 < y.val+1 := h
      change p+x.val < p+y.val
      omega

theorem leftChart_apply (w : ZMod p) (i : Fin (p+1)) :
    completedWingPoint false w (StarterSingle.singleOrder p i) = finToLayers p (leftChart w i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [StarterSingle.singleOrder_inf,leftChart,Fin.lastCases_last,finToLayers_right]
    simp [completedWingPoint]
  · rw [StarterSingle.singleOrder_finite,leftChart,Fin.lastCases_castSucc,finToLayers_left]
    rfl

theorem rightChart_apply (w : ZMod p) (i : Fin (p+1)) :
    completedWingPoint true w (((finRotate (p+1))⁻¹.toEmbedding.trans (StarterSingle.singleOrder p)) i) =
      finToLayers p (rightChart w i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have h₀ : (finRotate (p+1))⁻¹ (0 : Fin (p+1))=Fin.last p :=
      (Equiv.symm_apply_eq _).mpr (finRotate_last.symm)
    change completedWingPoint true w (StarterSingle.singleOrder p ((finRotate (p+1))⁻¹ 0)) = _
    rw [h₀,StarterSingle.singleOrder_inf,rightChart,Fin.cases_zero,finToLayers_left]
    simp [completedWingPoint]
  · have hs : (finRotate (p+1))⁻¹ j.succ=j.castSucc :=
      (Equiv.symm_apply_eq _).mpr (by symm; exact finRotate_of_lt j.isLt)
    change completedWingPoint true w (StarterSingle.singleOrder p ((finRotate (p+1))⁻¹ j.succ)) = _
    rw [hs,StarterSingle.singleOrder_finite,rightChart,Fin.cases_succ,finToLayers_right]
    rfl

theorem wing_chart_MS (hp : Odd p) (b : Bool) (w : ZMod p)
    (M : Finset (StarterSingle.Edge p)) (hM : StarterSingle.perfect M) :
    LecCross.MS (Subtype.val : Edge p→Sym2 (Vert p)) (finToLayers p).toEmbedding
      (M.map (completedWingEdge b w)) =
    LecCross.MS (Subtype.val : StarterSingle.Edge p→Sym2 (StarterSingle.Vertex p))
      (StarterSingle.singleOrder p) M := by
  let g : StarterSingle.Edge p→Sym2 (StarterSingle.Vertex p) := Subtype.val
  let o := StarterSingle.singleOrder p
  have hl : LecCross.Loop g := fun e => e.prop
  have ho : univ.map o = LecCross.Act g univ := by
    rw [StarterSingle.complete_active]
    exact StarterSingle.singleOrder_map p
  cases b
  · apply ms_mono_chart g _ o (finToLayers p).toEmbedding (completedWingEdge false w)
      (leftChart w) (leftChart_strict w) hl ho
    intro e i j h
    change e.val.map (completedWingPoint false w) = _
    change e.val = s(StarterSingle.singleOrder p i,StarterSingle.singleOrder p j) at h
    rw [h,Sym2.map_mk,leftChart_apply,leftChart_apply]
    rfl
  · let o' := (finRotate (p+1))⁻¹.toEmbedding.trans o
    have ho' : univ.map o' = LecCross.Act g univ := by
      rw [StarterSingle.complete_active]
      ext v
      obtain ⟨i,hi⟩ := (StarterSingle.singleEquiv p).surjective v
      refine iff_of_true ?_ (mem_univ _)
      exact mem_map.mpr ⟨finRotate (p+1) i,mem_univ _,by simpa [o',o,StarterSingle.singleOrder] using hi⟩
    have hChart (e : StarterSingle.Edge p) (i j : Fin (p+1)) (he : g e = s(o' i,o' j)) :
        (completedWingEdge true w e).val =
          s(finToLayers p (rightChart w i),finToLayers p (rightChart w j)) := by
      change e.val.map (completedWingPoint true w) = _
      change e.val=s(o' i,o' j) at he
      rw [he,Sym2.map_mk,rightChart_apply,rightChart_apply]
    have hSign := ms_mono_chart g (Subtype.val : Edge p→Sym2 (Vert p)) o'
      (finToLayers p).toEmbedding (completedWingEdge true w) (rightChart w)
      (rightChart_strict w) hl ho' hChart M
    exact hSign.trans (ms_rotate_last_to_first hp g univ M o hl ho
      ((StarterSingle.perfect_iff_pm M).mp hM))


end StarterTwoLayer
