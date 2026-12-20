import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Cover
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Land
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Separated

namespace Drift.Geom
open Finset

theorem cover_card {W n : ℕ} {S B : Finset ℕ} (hw : 1 ≤ W) (hb : B.card * 101 ≤ n)
    (h : ∀ y ∈ S, ∃ b ∈ B, b ≤ y ∧ y ≤ b + 100*W) : S.card ≤ W*n := by
  let f (b : ℕ) := Icc b (b + 100*W)
  have hs : S ⊆ B.biUnion f := by
    intro y hy
    obtain ⟨b, hB, hyb⟩ := h y hy
    exact mem_biUnion.mpr ⟨b, hB, mem_Icc.mpr hyb⟩
  have hi : ∀ b ∈ B, (f b).card ≤ 101*W := by
    intro b _
    unfold f
    rw [Nat.card_Icc]
    omega
  refine (card_le_card hs).trans ((card_biUnion_le_card_mul _ f _ hi).trans ?_)
  rw [← Nat.mul_assoc, Nat.mul_comm _ W]
  exact Nat.mul_le_mul_left _ hb

/-- Keep the admissible offsets in the disjoint bands. Their prime windows
    are chosen independently of the later sieve and matching. -/
theorem bands {t : ℕ} {X : ℤ} {C : ℕ → ℤ} (h : Scale t X C) : Bands t := by
  classical
  let W := 2^(t^2)
  let L := 64*t^2
  obtain ⟨B,hB,hcover⟩ := cover h
  let box := B.biUnion (fun b => Icc b (b+100*W))
  let S := box.filter (fun y => Source y ∧ ∃ i < L, band W X C i y)
  have inS (y : ℕ) (hy : y ∈ S) := (mem_filter.mp hy).2
  have gets (y : ℕ) (hy : y ∈ S) : ∃ i < L, band W X C i y := (inS y hy).2
  choose! level hlt hband using gets
  have hs (i x : ℕ) (hi : i < L) (hx : Source x) (ha : band W X C i x) :
      x ∈ S ∧ level x = i := by
    obtain ⟨b,hb,hz⟩ := hcover i hi x ha
    have hxS : x ∈ S := mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨b,hb,mem_Icc.mpr hz⟩,hx,i,hi,ha⟩
    exact ⟨hxS,separate h (hlt x hxS) hi (hband x hxS) ha⟩
  have hplace (y : ℕ) (hy : y ∈ S) :=
    natural_place h (inS y hy).1 (hlt y hy)
      (margins h (hlt y hy) (hband y hy)).1 (hband y hy) hs
  choose! a hwin hland using hplace
  have hc (y : ℕ) (hy : y ∈ S) := hcover (level y) (hlt y hy) y (hband y hy)
  obtain ⟨z,hz,hzb⟩ := level_one h
  refine ⟨S,level,a,⟨z,hs 1 z h.depth hz hzb⟩,
    cover_card (le_trans (by decide : 1 ≤ 100) h.width) hB hc,
    ⟨B, by omega, hc⟩,?_,hwin,hland⟩
  intro y hy
  exact ⟨(inS y hy).1,(margins h (hlt y hy) (hband y hy)).2,hlt y hy⟩

end Drift.Geom
