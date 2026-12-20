import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointGeometryDrift
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointFreeWindows

/-! A single estimate treats all three variable labels between two free
rows. It also allows a wider choice of center when one row is fixed. -/

namespace GN06.JointGeometry

open Finset GN06.Segments GN06.GridStep GN06.Ordinary GN06.ReuseRows
open GN06.ColumnGraph GN06.ColumnGraph.Concrete GN06.ColumnCRT
open GN06.Intersections GN06.Reuse GN06.ReuseBridge GN06.GridBounds
open GN06.Translate.Supply

noncomputable section
open scoped Classical

variable {S : Segment} {s j i k : ℕ} {ρ : ℤ} {C : ℕ → ℤ} {c : coords s}
  {G : GridStep.Grid S s} {I : Finset ℕ} {X : ℕ → Anchor s} {Y : ℕ → ℤ}
  {z : ℕ → ℕ} {p : ℕ → Duo} {W : ℕ → Row.Slot → ℕ} {value : ℕ → ℕ}
  {B : AnchorBox s} {D : B.ChainFor S} {T : B.Cell D} {base : Anchor s}


open GN06.Obstruction GN06.JointFree

theorem near_shift {M N U : ℕ} {d : ℤ}
    (h : 10000*M*N ≤ U) (hd : -(N:ℤ) ≤ d ∧ d ≤ N) :
    10000*((M:ℤ)*d).natAbs ≤ U := by
  rw [Int.natAbs_mul,Int.natAbs_natCast,←Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (by omega : d.natAbs ≤ N)).trans h

theorem neighbor_gap (x : ℕ) (i : Bool) :
    ((neighbor x i:ℤ)-x).natAbs ≤ 1 := by
  unfold neighbor
  split <;> omega

theorem center_bands {U a b x y w : ℕ} {d : ℤ} (t l : Bool)
    (hw : 10000 ≤ U)
    (hs : 100*a + 198*U ≤ 100*b ∧ 100*b ≤ 100*a+202*U)
    (hl : 100*((x:ℤ)-a).natAbs ≤ U) (hr : 100*((y:ℤ)-b).natAbs ≤ U)
    (hc : 10*((w:ℤ)-a-U).natAbs ≤ U) (hd : 10000*d.natAbs ≤ U) :
    inBand U ((w:ℤ) - neighbor x t + d) ∧ inBand U ((y:ℤ) - neighbor w l + d) := by
  have := neighbor_gap x t
  have := neighbor_gap w l
  unfold inBand
  omega

theorem copy_unit {M : ℕ} {a b : ℤ} (ha : a.natAbs.Coprime M)
    (hb : b ≡ a [ZMOD (M:ℤ)]) : b.natAbs.Coprime M := by
  apply Nat.coprime_of_dvd'
  intro q _ hq hm
  have hv := (hb.of_dvd (Int.ofNat_dvd.mpr hm)).dvd_iff.mp (Int.natCast_dvd.mpr hq)
  have hu := Nat.dvd_gcd (Int.natCast_dvd.mp hv) hm
  rwa [Nat.coprime_iff_gcd_eq_one.mp ha] at hu

namespace Frame

variable (h : Frame G j ρ C I X Y z p W)
include h

theorem range_at (st : Stage S s j) {t : Row.Slot} {w : ℕ} (l : Bool)
    (hw : 10*((w:ℤ)-z i-(scale (advance j))).natAbs ≤ (scale (advance j))) {d : ℤ} (hd : -((SizeBudget.length S s j):ℤ) ≤ d ∧ d ≤ (SizeBudget.length S s j)) :
    inBand (scale (advance j)) (JointFree.incoming (p i) w t + ((baseModulus S (2^s) j):ℤ)*d) ∧
    inBand (scale (advance j)) (JointFree.outgoing (p (i+1)) w l + ((baseModulus S (2^s) j):ℤ)*d) :=
  center_bands t.2 l (wide st) (h.step i) (h.near i t.1) (h.near (i+1) l)
    hw (near_shift st.sizes.lower hd)

theorem units (st : Stage S s j) (hC : Classes S (2^s) j ρ C)
    {t : Row.Slot} {w : ℕ} (l : Bool) (hw : 10*((w:ℤ)-z i-(scale (advance j))).natAbs ≤ (scale (advance j)))
    (hc : (w:ℤ) ≡ C (slot t) [ZMOD ((baseModulus S (2^s) j):ℤ)]) :
    (JointFree.incoming (p i) w t).natAbs.Coprime (baseModulus S (2^s) j) ∧
    (JointFree.outgoing (p (i+1)) w l).natAbs.Coprime (baseModulus S (2^s) j) := by
  have hv := h.range_at st (t := t) l hw (d := 0) (by omega)
  simp only [inBand,JointFree.incoming,JointFree.outgoing,mul_zero,add_zero] at hv
  have hb : neighbor (coord (p i) t.1) t.2 < w := by omega
  have ha : neighbor w l < coord (p (i+1)) l := by omega
  have hd := hC.slot_data st.fits ((by decide : 5 ≤ 239).trans st.small_primes)
    (h.fixedClass i) (h.fixedClass (i+1)) (l,t) hc hb ha
  rw [JointFree.incoming,JointFree.outgoing,←Int.natCast_sub hb.le,←Int.natCast_sub ha.le,
    Int.natAbs_natCast,Int.natAbs_natCast]
  exact ⟨hd.1,hd.2.1⟩

theorem windows (st : Stage S s j) (hC : Classes S (2^s) j ρ C) (i : ℕ) :
    JointFree.Windows S s j C (p i) (p (i+1)) (W i) := by
  have hw (t : Row.Slot) : 10*((W i t:ℤ)-z i-(scale (advance j))).natAbs ≤ (scale (advance j)) := by
    have := h.middle_near i t
    have := st.sizes.modulus
    omega
  refine ⟨h.positive i,h.middle_pos i,h.middle_class i,?_,?_⟩
  · intro t
    refine ⟨(h.units st hC (t := t) true (hw t) (h.middle_class i t)).1,?_⟩
    intro d hd
    rw [mem_Icc] at hd
    exact (h.range_at st (t := t) true (hw t) (d := d) (by omega)).1
  · intro t l
    refine ⟨(h.units st hC (t := t) l (hw t) (h.middle_class i t)).2,?_⟩
    intro d hd
    rw [mem_Icc] at hd
    exact (h.range_at st (t := t) l (hw t) (d := d) (by omega)).2

end Frame

end
end GN06.JointGeometry
