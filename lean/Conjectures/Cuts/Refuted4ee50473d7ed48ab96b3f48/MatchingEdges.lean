import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.MatchingLikely

namespace Drift.Matching

open Finset GN06.Translate GN06.Translate.Bounded
open scoped Classical
noncomputable section

variable {S : Finset ℕ} {m r t y p : ℕ} {d : ℝ}
    {C : ℕ → Finset ℕ} {T F : ℕ → ℕ → Finset ℕ}

def edgeSet (C : ℕ → Finset ℕ) (T F : ℕ → ℕ → Finset ℕ) (A : Finset ℕ)
    (y : ℕ) : Finset ℕ :=
  (C y).filter fun p => eligible (T y p) (F y p) A

/-- The weight cancels the probability of requesting all the targets.
Thus a left incidence has mass at least 1/2; a right incidence costs 1/m. -/
def weight (m : ℕ) (T : ℕ → ℕ → Finset ℕ) (y p : ℕ) := m ^ (T y p).card

def goodLeft (C : ℕ → Finset ℕ) (T F : ℕ → ℕ → Finset ℕ) (S : Finset ℕ) (m : ℕ)
    (d : ℝ) (y : ℕ) (v : ℕ → ℕ) : Prop :=
  2*d ≤ ((∑ p ∈ edgeSet C T F (active S v) y, weight m T y p : ℕ) : ℝ)

def goodRight (C : ℕ → Finset ℕ) (T F : ℕ → ℕ → Finset ℕ) (S : Finset ℕ) (m : ℕ)
    (d : ℝ) (p : ℕ) (v : ℕ → ℕ) : Prop :=
  ((∑ y ∈ active S v with p ∈ edgeSet C T F (active S v) y,
    weight m T y p : ℕ) : ℝ) ≤ 2*d

theorem left_edge (hd : 0 < d) (hm : 0 < m) (hready : Ready S m r d)
    (hn : 8*d ≤ (C y).card)
    (h : ∀ p ∈ C y, T y p ⊆ S ∧ (T y p).card ≤ 7 ∧
      2*(F y p).card ≤ m ∧ Disjoint (T y p) (F y p))
    (hc : ∀ q, ((C y).filter fun p => q ∈ T y p ∪ F y p).card ≤ 100) :
    Likely S (levels m) (fun _ => 0) (goodLeft C T F S m d y) r := by
  let A := trials (C y) (weight m T y) (T y) (F y)
  have hw : ∀ p ∈ C y, weight m T y p ≤ m^7 :=
    fun p hp => Nat.pow_le_pow_right hm (h p hp).2.1
  have hc' : ∀ q ∈ S, ∀ u ∈ levels m q, ((A.bad q u).card:ℝ) ≤ cost m :=
    fun q _ u _ => trials_cost hw (fun q => (hc q).trans (by decide)) q u
  have he : 4*d * (cube S (levels m)).card ≤
      ∑ θ ∈ cube S (levels m), A.score (fun _ => 0) θ := by
    unfold A
    rw [mean_trials hm (fun p hp => ⟨(h p hp).1, (h p hp).2.2.2⟩)]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply le_trans _ (sum_le_sum (s := C y) (fun p hp =>
      mass_ge (S := S) (U := T y p) hm (h p hp).2.2.1))
    rw [sum_const, nsmul_eq_mul]
    linarith
  apply (lower_tail hd hc' hready he).weaken
  intro θ _ hh
  dsimp only [A] at hh
  rw [trials_pass (fun p hp => (h p hp).1)] at hh
  exact hh

def corridor (S : Finset ℕ) (C : ℕ → Finset ℕ) (p : ℕ) :=
  S.filter fun y => p ∈ C y

def dest (T : ℕ → ℕ → Finset ℕ) (p y : ℕ) := insert y (T y p)

theorem right_overlap (hc : ∀ q, (S.filter fun y => p ∈ C y ∧ q ∈ T y p).card ≤ 100)
    (q : ℕ) : ((corridor S C p).filter fun y => q ∈ dest T p y ∪ (∅:Finset ℕ)).card ≤ 101 := by
  have sub : ((corridor S C p).filter fun y => q ∈ dest T p y ∪ (∅:Finset ℕ)) ⊆
      insert q (S.filter fun y => p ∈ C y ∧ q ∈ T y p) := by
    intro y hy
    obtain ⟨hm, ht⟩ := mem_filter.mp hy
    obtain ⟨hs, hpy⟩ := mem_filter.mp hm
    rw [union_empty, dest, mem_insert] at ht
    rcases ht with rfl | hq
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨hs,hpy,hq⟩)
  exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.succ_le_succ (hc q)))

theorem right_edge (F : ℕ → ℕ → Finset ℕ)
    (hd : 0 < d) (hm : 0 < m) (hready : Ready S m r d)
    (hn : (S.card:ℝ) ≤ d*m)
    (h : ∀ y ∈ S, p ∈ C y → T y p ⊆ S ∧ (T y p).card ≤ 7 ∧ y ∉ T y p)
    (hc : ∀ q, (S.filter fun y => p ∈ C y ∧ q ∈ T y p).card ≤ 100) :
    Likely S (levels m) (fun _ => 0) (goodRight C T F S m d p) r := by
  let X := corridor S C p
  let w := fun y => weight m T y p
  let A := trials X w (dest T p) (fun _ => ∅)
  have key (y : ℕ) (hy : y ∈ X) := h y (mem_filter.mp hy).1 (mem_filter.mp hy).2
  have hs : ∀ y ∈ X, dest T p y ⊆ S :=
    fun y hy => insert_subset (mem_filter.mp hy).1 (key y hy).1
  have hw : ∀ y ∈ X, w y ≤ m^7 :=
    fun y hy => Nat.pow_le_pow_right hm (key y hy).2.1
  have hc' : ∀ q ∈ S, ∀ u ∈ levels m q, ((A.bad q u).card:ℝ) ≤ cost m :=
    fun q _ u _ => trials_cost hw (right_overlap hc) q u
  have he : (∑ θ ∈ cube S (levels m), A.score (fun _ => 0) θ) ≤
      d * (cube S (levels m)).card := by
    unfold A
    rw [mean_trials (F := fun _ => ∅) hm (fun y hy => ⟨hs y hy,disjoint_empty_right _⟩)]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _ = ∑ _y ∈ X, (m:ℝ)⁻¹ := sum_congr rfl fun y hy => mass_insert hm (key y hy).2.2
      _ ≤ d := by
        rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hm)]
        exact (Nat.cast_le.mpr (card_filter_le S _)).trans hn
  apply (upper_tail hd hc' hready he).weaken
  intro θ _ hh
  dsimp only [A] at hh
  rw [trials_pass hs] at hh
  apply le_trans _ hh
  apply Nat.cast_le.mpr
  apply sum_le_sum_of_subset
  intro y hy
  obtain ⟨ha,hedge⟩ := mem_filter.mp hy
  obtain ⟨hpy, hok⟩ := mem_filter.mp hedge
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ha).1,hpy⟩,
    insert_subset ha hok.1, disjoint_empty_right _⟩

end
end Drift.Matching
