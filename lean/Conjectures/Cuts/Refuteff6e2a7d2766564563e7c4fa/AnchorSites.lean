import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Simultaneous
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ColumnCRT

/-! Concrete coordinates of the original wide box. Each component
starts less than one lattice step past its nominal level. -/

namespace GN06.ColumnGraph

open GN06.Segments GN06.GridStep GN06.Reuse GN06.ReuseBridge GN06.ReuseRows
open GN06.GridBounds GN06.Intersections Finset
noncomputable section

variable {S : Segment} {s j k M N X a : ℕ} {c : coords s} {H : BoxSpec s}

def nominal (s X : ℕ) (i : sites s) : ℤ := ↑((level i.val + 1) * X)

def Close (s X M : ℕ) (c : coords s) : Prop :=
  ∀ i, nominal s X i ≤ c i ∧ c i < nominal s X i + M

theorem link_mem (S : Segment) (ha : a < size s) :
    link S a ∈ (diagram S s).edges :=
  mem_image.mpr ⟨a,mem_range.mpr ha,rfl⟩

theorem level_step (S : Segment) (ha : a < size s) :
    level (V S s a).val = level (U S s a).val + 1 := by
  simp only [U,V,edge,ha,↓reduceIte,link,Standard.edge]
  split <;> simp only [level] <;> split_ifs <;> omega

theorem nominal_step (S : Segment) (X : ℕ) (ha : a < size s) :
    nominal s X (V S s a) = nominal s X (U S s a) + X := by
  rw [nominal,nominal, level_step S ha, Nat.succ_mul, Nat.cast_add]

theorem link_small (hs : S.Fits (2^s) j) (ha : a < size s) :
    ((link S a).delta).natAbs ≤ Layout.bound j + 1 := by
  have h₁ := target_offset hs (link_mem S ha)
  have h₂ := GridBatch.offset_bound hs _ ((GridClash.standard_ports hs s).present _ (link_mem S ha))
  dsimp only [GridClash.source] at h₂
  unfold Edge.delta
  omega

theorem Close.covers (h : Close s X H.M H.c) (hs : S.Fits (2^s) j)
    (hN : H.side = fun _ => N) (hm : 10000*H.M ≤ X)
    (hn : 10000*H.M*N ≤ X) (ho : 10000*(Layout.bound j+1) ≤ X)
    (ha : a < size s) (t : ℤ) (ht : t ∈ H.window S a) :
    inBand X (H.initial S a + (H.M:ℤ)*t) := by
  have hu := h (U S s a)
  have hv := h (V S s a)
  rw [nominal_step S X ha] at hv
  have hd := link_small hs ha
  simp only [BoxSpec.window,hN,mem_Icc] at ht
  have hh := mul_le_mul_of_nonneg_left (show t ≤ (N:ℤ) by omega) (Int.natCast_nonneg H.M)
  have hl := mul_le_mul_of_nonneg_left (show -(N:ℤ) ≤ t by omega) (Int.natCast_nonneg H.M)
  rw [mul_neg] at hl
  rw [Nat.mul_assoc] at hn
  have hn' : 10000*((H.M:ℤ)*N) ≤ (X:ℤ) := by exact_mod_cast hn
  unfold inBand BoxSpec.initial
  omega

theorem Close.unsifted (h : Close s X M c) (hN : 10000*M*N ≤ X)
    (hm : 10000*M ≤ X) {x : coords s} (hx : x ∈ box M c (fun _ => N)) (i : sites s) :
    nominal s X i ≤ x i ∧ 5000 * (x i - nominal s X i) ≤ X := by
  obtain ⟨t,ht,he⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx i)
  have h₁ := Nat.mul_le_mul_left M (mem_range.mp ht).le
  have h₂ : (0:ℤ) ≤ (M:ℤ)*t := mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg t)
  have h₃ : 10000*((M:ℤ)*t) ≤ (X:ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_left 10000 h₁).trans (by rw [← Nat.mul_assoc]; exact hN)
  have := h i
  omega

/-- The coordinates are chosen before any analytic estimates are used. -/
structure Located (S : Segment) (s j : ℕ) (ρ : ℤ) (C : ℕ → ℤ) (c : coords s) : Prop where
  classes : ColumnCRT.Classes S (2^s) j ρ C
  fixed : ColumnCRT.InClass (baseModulus S (2^s) j) c (ColumnCRT.column s ρ C)
  close : Close s (scale (advance j)) (baseModulus S (2^s) j) c

theorem locate (hs : S.Fits (2^s) j) (hz : 5 ≤ cut (2^s) j) :
    ∃ (ρ : ℤ) (C : ℕ → ℤ) (c : coords s), Located S s j ρ C c := by
  obtain ⟨ρ,C,c,hc,hx,_,hl,_⟩ := ColumnCRT.exists_column hs hz (nominal s (scale (advance j)))
  exact ⟨ρ,C,c,hc,hx,hl⟩

variable {ρ : ℤ} {C : ℕ → ℤ}

theorem Located.reduced (h : Located S s j ρ C H.c) (hs : S.Fits (2^s) j)
    (hz : 5 ≤ cut (2^s) j) (hm : H.M = baseModulus S (2^s) j) (ha : a < size s) :
    (H.initial S a).natAbs.Coprime H.M := by
  have hl := h.classes.label_unit hs hz h.fixed (link S a) (link_mem S ha)
  rw [← value_label ha] at hl
  rw [hm,BoxSpec.initial]
  rw [value, ite_eq_left ha] at hl
  exact hl

theorem Located.residues (h : Located S s j ρ C H.c) (hs : S.Fits (2^s) j)
    (hz : 5 ≤ cut (2^s) j) (hm : H.M = baseModulus S (2^s) j) :
    Grid.ColumnResidues S s j H.M ColumnCRT.prior ρ H.c := by
  rw [hm]
  exact h.classes.residues hs hz h.fixed

end
end GN06.ColumnGraph
