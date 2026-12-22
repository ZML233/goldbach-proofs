import Conjectures.TriangleLogSaving.J05.Certified
import Conjectures.TriangleLogSaving.J05.AllBands

namespace JFive
open Filter Finset

def works (t : Three) (s l : ℕ) :=
  (∀ u : ℤ, totalVol t s l u (signedV s l direction 0) ≠ 0) ∧
  ∀ j : ℕ, j < 915 → Context t j → ready t j s l

lemma ev_one (t : Three) (s : ℕ) :
    ∀ᶠ l : ℕ in atTop, t.test = true → works t s l := by
  by_cases ht : t.test = true
  · have b : ∀ᶠ l : ℕ in atTop, ∀ j ∈ range 915, Context t j → ready t j s l := by
      apply (eventually_all_finset _).2
      intro j hj
      by_cases c : Context t j
      · filter_upwards [cert_rank (mem_range.mp hj) c ht s] with l hl _
        exact hl
      exact Eventually.of_forall fun _ h => False.elim (c h)
    filter_upwards [b,direction_eventually t s (sample_direction ht)] with l full dir _
    exact ⟨dir,fun j hj => full j (mem_range.mpr hj)⟩
  exact Eventually.of_forall fun _ h => False.elim (ht h)

def doneAt (l : ℕ) : Prop := ∀ s ∈ range 20,
  ∀ i ∈ range 915, ∀ j ∈ range 915, ∀ k ∈ range 915,
  ∀ x y z : Bool, let t : Three := ⟨⟨i,x⟩,⟨j,y⟩,⟨k,z⟩⟩
                  t.test = true → works t s l

theorem ev_done : ∀ᶠ l : ℕ in atTop, doneAt l := by
  unfold doneAt
  apply (eventually_all_finset _).2
  intro s _
  apply (eventually_all_finset _).2
  intro i _
  apply (eventually_all_finset _).2
  intro j _
  apply (eventually_all_finset _).2
  intro k _
  apply eventually_all.mpr
  intro x
  apply eventually_all.mpr
  intro y
  apply eventually_all.mpr
  intro z
  exact ev_one _ _

lemma mode_ok {i : ℕ} {b : Bool} {f : Item → Bool}
    (hb : b = true → 179 ≤ i) (h : chooseMode i f = true) :
    f ⟨i,b⟩ = true := by
  simp only [chooseMode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  cases b with
  | false => exact h.1
  | true => exact h.2.resolve_left (hb rfl).not_gt

def trio (i j k : ℕ) (x y z : Bool) : Three :=
  ⟨realItem i x,realItem j y,realItem k z⟩

lemma tri_checks {i j k n : ℕ} {x y z : Bool} (ij : kind i < kind j) (jk : kind j < kind k)
    (a : matched n i j) (b : matched n i k) (c : matched n j k)
    (hx : x = true → 179 ≤ i) (hy : y = true → 179 ≤ j) (hz : z = true → 179 ≤ k) :
    (trio i j k x y z).test = true := by
  have c1 := all_bands _ (kind_lt i)
  unfold checkAt at c1
  have c2 := scan_true c1 (edge_meet a.2 a.1)
  rw [Bool.or_eq_true,decide_eq_true_eq] at c2
  have c3 := scan_true (c2.resolve_left ij.not_ge) (i:=kind k)
    (by rw [Nat.testBit_and,edge_meet b.2 b.1,edge_meet c.2 c.1]; rfl)
  rw [Bool.or_eq_true,decide_eq_true_eq] at c3
  have help (i) (d : Bool) (hp : d = true → 179 ≤ i) : d = true → 179 ≤ kind i := by
    unfold kind
    split <;> omega
  have m1 := mode_ok (help _ _ hx) (c3.resolve_left jk.not_ge)
  have m2 := mode_ok (help _ _ hy) m1
  exact mode_ok (help _ _ hz) m2

end JFive
