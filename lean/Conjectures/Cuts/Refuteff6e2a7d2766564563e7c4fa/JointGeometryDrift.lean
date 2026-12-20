import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointGeometryFrame

/-! The actual shifts chosen in the small cell are much more precise
than the coarse interval used to establish positivity. -/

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


theorem tiny {M D : ℕ} (hk : 32 ≤ k) (hm : M ≤ D) (hd : D ≤ 2^(k/16)) :
    10000*(M*2^(3*k) + 4*D*(M*2^(3*k)+D)) ≤ scale k := by
  let e := 2^(k/16)
  let U := 2^(3*k)
  have hu : 0 < U := Nat.pow_pos (by decide)
  have he : 0 < e := Nat.pow_pos (by decide)
  have h₁ : M*U ≤ e*e*U :=
    Nat.mul_le_mul_right _ ((hm.trans hd).trans (Nat.le_mul_of_pos_right _ he))
  have h₂ : D*(M*U+D) ≤ e*e*U + e*e*U := by
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd (hm.trans hd)))
      ((Nat.mul_le_mul hd hd).trans (Nat.le_mul_of_pos_right _ hu))
  have h₃ : 90000*(e*e*U) ≤ scale k := by
    apply (Nat.mul_le_mul_right _ (by decide : 90000 ≤ 2^17)).trans
    unfold e U scale
    rw [←Nat.pow_add, ←Nat.pow_add, ←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mul_assoc 4]
  change 10000 * (M*U + 4*(D*(M*U+D))) ≤ _
  omega

theorem wide (st : Stage S s j) : 10000 ≤ (scale (advance j)) := by
  have h := GridScale.start_le st.large.growth
  exact (by decide : 10000 ≤ 2^14).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem rows (st : Stage S s j) : 128 ≤ 2^s :=
  Nat.pow_le_pow_right (by decide : 0 < 2) ((by decide : 7 ≤ 32).trans st.exponent)

theorem fine (st : Stage S s j) :
    10000*((baseModulus S (2^s) j)*2^(3*(advance j))+GridBounds.error (endBox S s j ρ C c)) ≤ (scale (advance j)) :=
  tiny (GridScale.start_le st.large.growth) st.control.mod_le st.control.limit

theorem merge {r x y a v t : ℤ} {e E w h : ℕ}
    (hx : (h:ℤ)+w ≤ x ∧ 5000*(x-((h:ℤ)+w)) ≤ w)
    (hy : (w:ℤ) ≤ y ∧ 5000*(y-w) ≤ w)
    (ht : (t+y-a).natAbs ≤ e) (hv : (v-(t+x+r)).natAbs ≤ E)
    (he : 10000*(e+E) ≤ w) :
    10000*(v - (a+r+h)).natAbs ≤ 3*w := by omega

theorem from_box {N : ℕ} (hB : B.Ready S k)
    (hside : B.side = fun _ => N) (hc : Close s (scale k) B.M B.c)
    (hn : 10000*B.M*N ≤ scale k) (hm : 10000*B.M ≤ scale k)
    {x : Anchor s} (hx : x ∈ T.points) {l n : ℕ} (hl : l ≤ 2^s) (hn' : n < 2) :
    ↑(l*(2*scale k)) + (scale k:ℤ) ≤ extendZero x (6*l+n) ∧
    5000*(extendZero x (6*l+n) - (↑(l*(2*scale k)) + (scale k:ℤ))) ≤ scale k := by
  have hu : 6*l+n < dimension s := by unfold dimension; omega
  have hb := hB.subset (D.subset le_rfl (T.subset hx))
  rw [hside] at hb
  let u : sites s := ⟨6*l+n,hu⟩
  have he : level u.val = 2*l := by
    unfold level u
    simp only
    split <;> omega
  have h := hc.unsifted hn hm hb u
  have hv : 2*l*scale k = l*(2*scale k) := by ac_rfl
  rw [ColumnGraph.nominal,he,Nat.succ_mul,hv,Nat.cast_add,←extendZero_apply x u] at h
  exact h

theorem actual {N a l n δ : ℕ}
    (hB : B.Ready S (advance j)) (hy : base ∈ T.points)
    (hside : B.side = fun _ => N) (hclose : Close s (scale (advance j)) B.M B.c)
    (hn : 10000*B.M*N ≤ (scale (advance j))) (hm : 10000*B.M ≤ (scale (advance j)))
    (herr : 10000*(B.M*2^(3*(advance j))+GridBounds.error B) ≤ (scale (advance j)))
    (hc : Translate.Grid.Picked T base j δ ∅ value I X Y)
    (ha : a ∈ I) (ω : Bits) (hl : l ≤ 2^s) (hn' : n < 2) :
    10000*(vertices (diagram S s) D.weights (extendZero (X a)) (Y a) ω (6*l+n) -
      (↑(startAt (B.grid D base) a ω + l*(2*(scale (advance j)))):ℤ)).natAbs ≤ 3*(scale (advance j)) := by
  have hx := from_box hB hside hclose hn hm (hc.member a ha) hl hn'
  have hy' := from_box hB hside hclose hn hm hy (Nat.zero_le (2^s)) (by decide : 0 < 2)
  simp only [Nat.mul_zero, Nat.zero_mul, Nat.cast_zero, zero_add] at hy'
  have ht : (Y a + extendZero base 0 - a).natAbs ≤ B.M*2^(3*(advance j)) := by
    obtain ⟨v,hv,he⟩ := hc.step a ha
    rw [he]
    exact Translate.Grid.shifted_near hB.m le_rfl _ _ hv
  have hv := cell_drift ω hB hy (hc.member a ha) (Y a)
    (by unfold dimension; omega : 6*l+n < dimension s)
  rw [startAt,Nat.cast_add,Nat.cast_add]
  exact merge hx hy' ht hv herr

end
end GN06.JointGeometry
