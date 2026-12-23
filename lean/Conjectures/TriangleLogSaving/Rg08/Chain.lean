import Mathlib
import Conjectures.TriangleLogSaving.Rg08.Num

/- RG08, the chain. Fifteen cherries are fixed one after the other. Each
step keeps at most the fraction B / (w (w-1) (w-2)) of the labelings. -/
noncomputable section
namespace RG8
open Finset PhaseRows JR11Code JG11

/-- A labeling with a full encoding inside both budgets. -/
def Good (a : Lab) : Prop := ∃ m, EncM (fn a) m ∧
  (∀ i ∈ range 175, (m i).card ≤ 80) ∧ ∑ i ∈ range 175, (m i).card ≤ 13000

def St (P0 G Pt : Finset Lab) (U : Finset (Fin 171)) (A C : ℕ) : Prop :=
  (∀ a ∈ Pt, Enc (fn a)) ∧
  (∀ κ : Equiv.Perm (Fin 171), (∀ x ∈ U, κ x = x) →
    (∀ x, RGTwo.code (κ x).val = RGTwo.code x.val) → ∀ a ∈ Pt, a ∘ ⇑κ ∈ Pt) ∧
  A * Pt.card ≤ C * P0.card ∧ G ⊆ Pt

open scoped Classical in
lemma chainStep {P0 G Pt : Finset Lab} {U : Finset (Fin 171)} {A C : ℕ}
    (hG : ∀ a ∈ G, Good a) (h : St P0 G Pt U A C) (k B w : ℕ) (c l l' : Fin 171) (i1 i2 : ℕ)
    (hs : Side U k w c l l' i1 i2) (hB : max (chs k).card (chs (swp k)).card ≤ B) :
    St P0 G (Pt.filter fun a => g3 (a c) (a l) (a l')) (insert c (insert l (insert l' U)))
      (A * (w * ((w - 1) * (w - 2)))) (C * B) := by
  obtain ⟨hi1, hi2, hr1, hr2, hc, hl, hl', hcl, hcl', hll', hcU, hlU, hl'U, hw⟩ := hs
  obtain ⟨hE, hinv, hAC, hGP⟩ := h
  have hstep := step Pt U (fun x : Fin 171 => RGTwo.code x.val) k c l l' g3 B hinv hc hl hl'
    hcl hcl' hll' hcU hlU hl'U w hw (fun b hb => (countB (hE b hb) k _ (fun x hx =>
      (mem_filter.mp (mem_sdiff.mp hx).1).2)).trans hB)
  refine ⟨fun a ha => hE a (mem_filter.mp ha).1, hstep.2, acc hAC hstep.1, fun a ha => ?_⟩
  obtain ⟨m, hm, hcap, -⟩ := hG a ha
  exact mem_filter.mpr ⟨hGP ha, good_g3 hm hcap hi1 hi2 hr1 hr2 hcl hcl'⟩

lemma row_sub (i : ℕ) : row i ⊆ D := filter_subset _ _

lemma enc_congr {f f' : ℕ → ℕ} (h : ∀ x ∈ D, f x = f' x) (he : Enc f) : Enc f' := by
  obtain ⟨m, hb, hrows, hcard⟩ := he
  have hD : D.image f' = D.image f := image_congr (fun x hx => (h x (mem_coe.mp hx)).symm)
  have hr : ∀ i, (row i).image f' = (row i).image f := fun i =>
    image_congr (fun x hx => (h x (row_sub i (mem_coe.mp hx))).symm)
  refine ⟨m, ⟨hD.trans hb.1, ?_⟩, ?_, hcard⟩
  · intro x hx x' hx' e
    rw [← h x (mem_coe.mp hx), ← h x' (mem_coe.mp hx')] at e
    exact hb.2 hx hx' e
  · intro i hi
    rw [hr i]
    exact hrows i hi

lemma q_lt {x : ℕ} (hx : x ∈ D) : q x < 16814 := by
  have h := (points x hx).2
  unfold rowset at h
  exact mem_range.mp (mem_filter.mp h).1

/-- The reference labeling. -/
def a0 : Lab := fun x => ⟨q x.val, q_lt (mem_D_val x)⟩

lemma enc_a0 : Enc (fn a0) := by
  have hq : Enc q := (enc_iff ⟨imageQ, distinct⟩).mpr rfl
  refine enc_congr (fun x hx => ?_) hq
  have h : x < 171 := lt_of_mem_D hx
  simp only [fn, h, ↓reduceDIte, a0]

open scoped Classical in
theorem main (P G : Finset (Fin 171 → Fin 16814)) (hP : ∀ a, a ∈ P ↔ Enc (fn a))
    (hG : ∀ a, a ∈ G ↔ a ∈ P ∧ Good a) :
    0 < P.card ∧ 1000000 * G.card ≤ P.card := by
  have hG' : ∀ a ∈ G, Good a := fun a ha => ((hG a).mp ha).2
  have s0 : St P G P ∅ 1 1 := ⟨fun a ha => (hP a).mp ha,
    fun κ _ hκ a ha => (hP _).mpr (pop_inv κ hκ a ((hP a).mp ha)), le_refl _,
    fun a ha => ((hG a).mp ha).1⟩
  have s1 := chainStep hG' s0 0 23814 48 0 1 2 32 33 side1 hB0
  have s2 := chainStep hG' s1 0 23814 45 3 8 17 34 35 side2 hB0
  have s3 := chainStep hG' s2 0 23814 42 25 28 31 36 37 side3 hB0
  have s4 := chainStep hG' s3 0 23814 39 32 40 48 50 51 side4 hB0
  have s5 := chainStep hG' s4 0 23814 36 49 51 64 60 61 side5 hB0
  have s6 := chainStep hG' s5 1 17142 43 4 7 9 40 41 side6 hB1
  have s7 := chainStep hG' s6 1 17142 40 10 13 15 44 45 side7 hB1
  have s8 := chainStep hG' s7 1 17142 37 21 23 30 46 47 side8 hB1
  have s9 := chainStep hG' s8 1 17142 34 42 44 57 56 57 side9 hB1
  have s10 := chainStep hG' s9 1 17142 31 58 59 60 58 59 side10 hB1
  have s11 := chainStep hG' s10 3 17142 43 5 11 12 28 29 side11 hB3
  have s12 := chainStep hG' s11 3 17142 40 14 16 19 42 43 side12 hB3
  have s13 := chainStep hG' s12 3 17142 37 26 27 33 48 49 side13 hB3
  have s14 := chainStep hG' s13 3 17142 34 36 38 39 64 65 side14 hB3
  have s15 := chainStep hG' s14 3 17142 31 41 45 46 68 69 side15 hB3
  obtain ⟨-, -, hfin, hsub⟩ := s15
  exact ⟨card_pos.mpr ⟨a0, (hP a0).mpr enc_a0⟩,
    fin (by norm_num) (by norm_num) hfin (card_le_card hsub)⟩

end RG8
end
