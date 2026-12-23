import Conjectures.TriangleLogSaving.Jg01.RelCorrect
namespace Conjectures.TriangleLogSaving.Jg01Data
open Finset Matrix
open scoped Matrix BigOperators
noncomputable def coordAt : RowKind → Fin 168 → ℝ
  | .pivot p => Pi.single p 1
  | .extra d => fun i => (num d i : ℝ)/(depDen d:ℝ)
noncomputable def coords (r : Fin 179) := coordAt (kind r)
theorem coords_pivot (p : Fin 168) : coords (pRow p) = Pi.single p 1 := congrArg coordAt (pivot_kind p)
theorem coords_extra (d : Fin 11) (p : Fin 168) : coords (depRow d) p=(num d p:ℝ)/(depDen d:ℝ) := congrFun (congrArg coordAt (extra_kind d)) p
def nzAny (f : Fin 11→ℤ) : Bool := (List.finRange 11).any fun d => f d != 0
private theorem nzAny_iff (f : Fin 11→ℤ) : nzAny f=true ↔ ∃d, f d≠0 := by
  simp [nzAny,List.any_eq_true]
def redAt : RowKind → Bool
  | .pivot p => nzAny fun d=>num d p
  | .extra _ => true
def redundant (r : Fin 179) := redAt (kind r)
theorem red_extra (d : Fin 11) : redundant (depRow d)=true := congrArg redAt (extra_kind d)
theorem red_pivot (p : Fin 168) : redundant (pRow p)=true ↔ ∃d, num d p≠0 := by
  change redAt (kind (pRow p))=true ↔ _
  rw [pivot_kind]
  exact nzAny_iff (fun d=>num d p)
def quickRed (r:Fin 179) : Bool := (681860480272585816368336262877013095407901834543923319:ℕ).testBit r.val
private def redChunk (b : Nat) := (List.range 9).all fun k =>
  let r := Fin.ofNat 179 (9*b+k)
  redundant r == quickRed r
private theorem redBlock0 : redChunk 0=true := by decide +kernel
private theorem redBlock1 : redChunk 1=true := by decide +kernel
private theorem redBlock2 : redChunk 2=true := by decide +kernel
private theorem redBlock3 : redChunk 3=true := by decide +kernel
private theorem redBlock4 : redChunk 4=true := by decide +kernel
private theorem redBlock5 : redChunk 5=true := by decide +kernel
private theorem redBlock6 : redChunk 6=true := by decide +kernel
private theorem redBlock7 : redChunk 7=true := by decide +kernel
private theorem redBlock8 : redChunk 8=true := by decide +kernel
private theorem redBlock9 : redChunk 9=true := by decide +kernel
private theorem redBlock10 : redChunk 10=true := by decide +kernel
private theorem redBlock11 : redChunk 11=true := by decide +kernel
private theorem redBlock12 : redChunk 12=true := by decide +kernel
private theorem redBlock13 : redChunk 13=true := by decide +kernel
private theorem redBlock14 : redChunk 14=true := by decide +kernel
private theorem redBlock15 : redChunk 15=true := by decide +kernel
private theorem redBlock16 : redChunk 16=true := by decide +kernel
private theorem redBlock17 : redChunk 17=true := by decide +kernel
private theorem redBlock18 : redChunk 18=true := by decide +kernel
private theorem redBlock19 : redChunk 19=true := by decide +kernel
private theorem redChunks (b : Fin 20) : redChunk b.val=true := by
  fin_cases b
  · exact redBlock0
  · exact redBlock1
  · exact redBlock2
  · exact redBlock3
  · exact redBlock4
  · exact redBlock5
  · exact redBlock6
  · exact redBlock7
  · exact redBlock8
  · exact redBlock9
  · exact redBlock10
  · exact redBlock11
  · exact redBlock12
  · exact redBlock13
  · exact redBlock14
  · exact redBlock15
  · exact redBlock16
  · exact redBlock17
  · exact redBlock18
  · exact redBlock19
theorem red_quick (r : Fin 179) : redundant r=quickRed r := by
  let b : Fin 20 := ⟨r.val/9,by have := r.isLt; omega⟩
  have hh : 9*b.val+r.val % 9=r.val := by dsimp [b]; omega
  have hr := List.all_eq_true.mp (redChunks b) (r.val % 9) (List.mem_range.mpr (by omega))
  simpa only [hh,Fin.ofNat_val_eq_self,beq_iff_eq] using hr
theorem card_red : (univ.filter fun r=>redundant r=true).card=79 := by
  simp_rw [red_quick]; decide +kernel
theorem card_not_red : (univ.filter fun r=>redundant r=false).card=100 := by
  simp_rw [red_quick]; decide +kernel
theorem row_expand (r : Fin 179) (x : ↥D) :
    signA r x = ∑ k, coords r k * basisM k x := by
  apply row_cases (P := fun t=>signA t x = ∑ k, coords t k*basisM k x) _ _ r
  · intro p
    change signA (pRow p) x=(coords (pRow p)) ⬝ᵥ (fun k=>basisM k x)
    rw [coords_pivot,single_one_dotProduct]; rfl
  · intro d
    have hd : (depDen d:ℝ)≠0 := by exact_mod_cast den_ne d
    have hR : (∑ k, (num d k:ℝ)*(sign (pRow k) x.val:ℝ)) =
        (depDen d:ℝ)*(sign (depRow d) x.val:ℝ) := by exact_mod_cast rel_exact d x
    apply (mul_left_cancel₀ hd)
    rw [Finset.mul_sum]
    change (depDen d:ℝ)*(sign (depRow d) x.val:ℝ)=_
    rw [← hR]
    apply Finset.sum_congr rfl; intro k _
    rw [coords_extra]; change _ = (depDen d:ℝ)*(((num d k:ℝ)/(depDen d:ℝ))*(sign (pRow k) x.val:ℝ)); field_simp
end Conjectures.TriangleLogSaving.Jg01Data
