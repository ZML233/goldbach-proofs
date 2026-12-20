import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.GridBounds
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Render

/-! Integer row coordinates for a collection of packed columns.
Inside a column keep the exact remainder of its physical origin.
At a row outside that column decrease its contribution by the allowed
slope times distance. Taking the maximum leaves all fixed rows exact. -/

namespace GN06.JointGeometry

open Finset GN06.Packing GN06.Segments GN06.GridStep GN06.Reuse
open GN06.ReuseBridge GN06.ReuseRows
noncomputable section
open scoped Classical

variable {w b m i l p q : ℕ} {P : Finset ℕ}

def away (w b p i : ℕ) := p/w - i + (i - (p/w+b))

def contribution (w b p i : ℕ) := p % w - w/100 * away w b p i

def correction (w b : ℕ) (P : Finset ℕ) (i : ℕ) :=
  P.sup fun p => contribution w b p i

def row (w b : ℕ) (P : Finset ℕ) (i : ℕ) := i*w + correction w b P i

theorem change_one (h : i ≤ l+1) (h' : l ≤ i+1) (w b p : ℕ) :
    contribution w b p i ≤ contribution w b p l + w/100 := by
  have ha : away w b p l ≤ away w b p i + 1 := by unfold away; omega
  have hb := Nat.mul_le_mul_left (w/100) ha
  rw [Nat.mul_add,Nat.mul_one] at hb
  unfold contribution
  omega

theorem change_all (h : i ≤ l+1) (h' : l ≤ i+1) (w b : ℕ) (P : Finset ℕ) :
    correction w b P i ≤ correction w b P l + w/100 := by
  unfold correction
  apply Finset.sup_le
  intro p hp
  exact (change_one h h' w b p).trans
    (Nat.add_le_add_right (Finset.le_sup (f := fun q => contribution w b q l) hp) _)

theorem row_step (w b : ℕ) (P : Finset ℕ) (i : ℕ) :
    100*row w b P i + 99*w ≤ 100*row w b P (i+1) ∧
      100*row w b P (i+1) ≤ 100*row w b P i + 101*w := by
  have h₁ := change_all (i := i) (l := i+1) (by omega) le_rfl w b P
  have h₂ := change_all (i := i+1) (l := i) le_rfl (by omega) w b P
  simp only [row,Nat.succ_mul]
  omega

theorem far_zero (hw : 512 ≤ w) (hf : 128 ≤ away w b p i) :
    contribution w b p i = 0 := by
  have h := Nat.mul_le_mul_left (w/100) hf
  have hd := Nat.mod_lt p (by omega : 0 < w)
  unfold contribution
  omega

/-- A sufficiently narrow gap is a whole multiple of w, so the two
remainders agree. In a long gap each point of one column lies at
least b+6 rows away from the other. -/
theorem remainder_or_far (hw : 512 ≤ w) (hb : 128 ≤ b)
    (h : Apart ((b+3)*w) p q) (hl : l ≤ b) :
    p % w = q % w ∨ 128 ≤ away w b q (p/w+l) := by
  have hw' : 0 < w := by omega
  rcases h with (he | he) | (he | he)
  · left
    rw [← he, Nat.add_mul_mod_self_right]
  · right
    rw [← Nat.mul_assoc] at he
    have hh := div_shift_le hw' he
    unfold away
    omega
  · left
    rw [← he, Nat.add_mul_mod_self_right]
  · right
    rw [← Nat.mul_assoc] at he
    have hh := div_shift_le hw' he
    unfold away
    omega

structure Packed (w b m : ℕ) (P : Finset ℕ) : Prop where
  wide : 512 ≤ w
  long : 128 ≤ b
  room : ∀ p ∈ P, (b+3)*w ≤ p ∧ p + 2*((b+3)*w) ≤ m*w
  gaps : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Apart ((b+3)*w) p q

namespace Packed
variable (h : Packed w b m P)
include h

theorem first : row w b P 0 = 0 := by
  have hw : 0 < w := by have := h.wide; omega
  simp only [row,zero_mul,zero_add]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro p hp
  have hh := Nat.div_le_div_right (c := w) (h.room p hp).1
  rw [Nat.mul_div_cancel _ hw] at hh
  exact (far_zero h.wide (by have := h.long; unfold away; omega)).le

theorem last : row w b P m = m*w := by
  have hw : 0 < w := by have := h.wide; omega
  suffices correction w b P m = 0 by rw [row,this,Nat.add_zero]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro p hp
  have htop := (h.room p hp).2
  rw [← Nat.mul_assoc] at htop
  have hh := div_shift_le hw htop
  rw [Nat.mul_div_cancel _ hw] at hh
  exact (far_zero h.wide (by have := h.long; unfold away; omega)).le

theorem fixed (hp : p ∈ P) (hl : l ≤ b) : row w b P (p/w+l) = p + l*w := by
  have he : correction w b P (p/w+l) = p % w := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q hq
      by_cases ht : p = q
      · subst q
        exact Nat.sub_le _ _
      rcases remainder_or_far h.wide h.long (h.gaps p hp q hq ht) hl with hh | hh
      · rw [hh]
        exact Nat.sub_le _ _
      · rw [far_zero h.wide hh]
        exact Nat.zero_le _
    · have ht : away w b p (p/w+l) = 0 := by unfold away; omega
      have he := Finset.le_sup (f := fun q => contribution w b q (p/w+l)) hp
      exact (show contribution w b p (p/w+l) = p % w by simp [contribution,ht]).symm.le.trans he
  have hd := Nat.mod_add_div p w
  rw [row,he,Nat.add_mul,Nat.mul_comm (p/w)]
  omega

end Packed

section Grid

variable {S : Segment} {s k : ℕ} {G : GridStep.Grid S s} {I : Finset ℕ}
  {a : ℕ} {ω : Bits} {z : ℕ → ℕ}

def startAt (G : GridStep.Grid S s) (a : ℕ) (ω : Bits) :=
  a + Packing.offset G.steps (bits s) ω

def origins (G : GridStep.Grid S s) (I : Finset ℕ) :=
  I.biUnion fun a => (words (bits s)).image (startAt G a)

theorem origin_mem (G : GridStep.Grid S s) (ha : a ∈ I) (hω : ω ∈ words (bits s)) :
    startAt G a ω ∈ origins G I :=
  mem_biUnion.mpr ⟨a,ha,mem_image_of_mem _ hω⟩

theorem packed_origins (hg : G.Good k) (hi : I ⊆ G.positions k)
    (hb : 128 ≤ 2^s) (hw : 512 ≤ 2*scale k) :
    Packed (2*scale k) (2^s) (copies k) (origins G I) := by
  refine ⟨hw,hb,?_,?_⟩
  · intro p hp
    obtain ⟨a,ha,hp⟩ := mem_biUnion.mp hp
    obtain ⟨ω,hω,rfl⟩ := mem_image.mp hp
    exact GridBounds.pool_bounds ω hg (hi ha) hω
  · intro p hp q hq hn
    obtain ⟨a,ha,hp⟩ := mem_biUnion.mp hp
    obtain ⟨ω,hω,rfl⟩ := mem_image.mp hp
    obtain ⟨a',ha',hq⟩ := mem_biUnion.mp hq
    obtain ⟨ω',hω',rfl⟩ := mem_image.mp hq
    apply pool_apart (by omega : 0 < 2*scale k) (by omega : 0 < 2^s)
      hg.long_steps (hi ha) hω (hi ha') hω'
    by_cases h : a = a'
    · exact Or.inr (fun he => hn (by rw [he,h]))
    · exact Or.inl h

structure Schedule (G : GridStep.Grid S s) (k : ℕ) (I : Finset ℕ) (z : ℕ → ℕ) : Prop where
  first : z 0 = 0
  last : z (copies k) = 2*copies k*scale k
  step : ∀ i, 100*z i + 198*scale k ≤ 100*z (i+1) ∧
    100*z (i+1) ≤ 100*z i + 202*scale k
  fixed : ∀ a ∈ I, ∀ ω ∈ words (bits s), ∀ l ≤ 2^s,
    z (G.t k a ω + l) = startAt G a ω + l*(2*scale k)

theorem schedule (h : Packed (2*scale k) (2^s) (copies k) (origins G I)) :
    ∃ z, Schedule G k I z := by
  let z := row (2*scale k) (2^s) (origins G I)
  refine ⟨z,h.first,h.last.trans (by ac_rfl),?_,?_⟩
  · intro i
    have := row_step (2*scale k) (2^s) (origins G I) i
    unfold z
    omega
  · intro a ha ω hω l hl
    exact h.fixed (origin_mem G ha hω) hl

theorem Schedule.mono (h : Schedule G k I z) : Monotone z := by
  apply monotone_nat_of_le_succ
  intro i
  have := (h.step i).1
  omega

theorem Schedule.inside (h : Schedule G k I z) (hi : i ≤ copies k) :
    z i ≤ 2*copies k*scale k := (h.mono hi).trans_eq h.last

theorem Schedule.after (h : Schedule G k I z) (hi : 0 < i) : scale k ≤ z i := by
  have hh : 100*z 0 + 198*scale k ≤ 100*z 1 := (h.step 0).1
  have := h.mono (show 1 ≤ i from hi)
  omega

theorem adjacent (h : Packed (2*scale k) (2^s) (copies k) (origins G I))
    (hi : i ∈ G.ordinary k I)
    (h₀ : i ∈ windows I (G.t k) s (2^s+1))
    (h₁ : i+1 ∈ windows I (G.t k) s (2^s+1)) : False := by
  obtain ⟨a,ha,ω,hω,d,hd,he⟩ := mem_windows_iff.mp h₀
  obtain ⟨a',ha',ω',hω',d',hd',he'⟩ := mem_windows_iff.mp h₁
  have hh : ¬d < 2^s := fun ht => (mem_sdiff.mp hi).2
    (mem_windows_iff.mpr ⟨a,ha,ω,hω,d,ht,he⟩)
  change startAt G a ω / (2*scale k) + d = i at he
  change startAt G a' ω' / (2*scale k) + d' = i+1 at he'
  have hne : startAt G a ω ≠ startAt G a' ω' := by
    intro heq
    rw [heq] at he
    omega
  have hw : 0 < 2*scale k := by have := h.wide; omega
  rcases h.gaps _ (origin_mem G ha hω) _ (origin_mem G ha' hω') hne with hl | hl
  · have := hl.indices hw
    omega
  · have := hl.indices hw
    omega

end Grid

end
end GN06.JointGeometry
