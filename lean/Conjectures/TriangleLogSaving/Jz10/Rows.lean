import Conjectures.TriangleLogSaving.Jz10.Lanes

open Finset Puncture
namespace TwoHoles

def reading (U : Finset ℕ) (w : ℕ → ℝ) := ∑ x ∈ D, if x ∈ U then -w x else w x
def sq (U : Finset ℕ) (w : ℕ → ℝ) := (reading U w)^2
def clashAt (e : ℕ) := ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x ∧ 0 < v x) ∧
  (∃ x ∈ D, w x ≠ v x) ∧ ∀ U ∈ H.erase (row e), sq U w = sq U v

lemma subD : D ⊆ I := sdiff_subset
lemma dcard : D.card = 171 := by decide +kernel
lemma row_sub (i : ℕ) : row i ⊆ D := inter_subset_right
lemma raw_sub (i : ℕ) : row i ⊆ R i := inter_subset_left

def bitrow (i : ℕ) := mask ((rows i).filter (fun x => decide (x ∉ deleted)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma bitrows : (I.image bitrow).card = I.card := by decide +kernel

lemma encode {i : ℕ} (hi : i ∈ I) (x : ℕ) :
    (bitrow i).testBit x = true ↔ x ∈ row i := by
  have eq : x ∈ rows i ↔ x ∈ R i := by rw [← tab hi,List.mem_toFinset]
  rw [bitrow,mark,List.mem_filter,eq,decide_eq_true_eq,row,mem_inter,D,mem_sdiff]
  exact ⟨fun h => ⟨h.1,inside i h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

lemma inject : Set.InjOn row (I : Set ℕ) := by
  intro i hi j hj eq
  apply injOn_of_card_image_eq bitrows hi hj
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [encode hi,encode hj,eq]

lemma hcard : H.card = 175 := by rw [H,card_image_iff.mpr inject,I,card_range]

lemma small_row {i : ℕ} (hi : i ∈ I) : (row i).card ≤ 15 := by
  apply (card_le_card (raw_sub i)).trans
  rw [← tab hi]
  have lim : ∀ j : Fin 175, (rows j).toFinset.card ≤ 15 := by decide +kernel
  exact lim ⟨i,mem_range.mp hi⟩

lemma exists_erasure {E : Finset ℕ} (he : E ∈ H) :
    ∃ e ∈ I, row e = E := mem_image.mp he

lemma survives {e i : ℕ} (he : e ∈ I) (hi : i ∈ I) (ne : i ≠ e) :
    row i ∈ H.erase (row e) :=
  mem_erase.mpr ⟨fun h => ne (inject hi he h),mem_image_of_mem _ hi⟩

lemma reading_eq (f : ℕ → ℝ) (i : ℕ) (hz : ∀ x ∈ I, x ∉ D → f x = 0) :
    reading (row i) f = score f i := by
  unfold reading score
  have ler : (∑ x ∈ D, f x) = ∑ x ∈ I, f x := sum_subset subD hz
  have sub : (∑ x ∈ row i, f x) = ∑ x ∈ R i, f x := by
    refine sum_subset (raw_sub i) ?_
    intro x hx hn
    exact hz x (inside i hx) (fun h => hn (mem_inter.mpr ⟨hx,h⟩))
  rw [← ler,← sub]
  rw [← sum_sdiff (row_sub i),← sum_sdiff (row_sub i) (f := f)]
  have left : (∑ x ∈ D \ row i, if x ∈ row i then -f x else f x) = ∑ x ∈ D \ row i, f x :=
    sum_congr rfl fun _ h => ite_eq_right (mem_sdiff.mp h).2
  have right : (∑ x ∈ row i, if x ∈ row i then -f x else f x) = -∑ x ∈ row i, f x := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ h => ite_eq_left h
  rw [left,right]; ring

def liftD (f : ℕ → ℝ) (x : ℕ) := if x ∈ D then f x else 0

lemma lift_kept {x : ℕ} (hx : x ∈ D) (f : ℕ → ℝ) : liftD f x = f x :=
  ite_eq_left hx
lemma lift_drop {x : ℕ} (hx : x ∉ D) (f : ℕ → ℝ) : liftD f x = 0 :=
  ite_eq_right hx

lemma score_eq (f : ℕ → ℝ) (i : ℕ) : score (liftD f) i = reading (row i) f := by
  rw [← reading_eq _ _ (fun _ _ h => lift_drop h f)]
  exact sum_congr rfl fun x hx => by rw [lift_kept hx]

end TwoHoles
