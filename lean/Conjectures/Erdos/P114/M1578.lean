import Conjectures.Erdos.P114.M1436
import Mathlib.Data.List.Pairwise
namespace EHP
instance : Std.Symm GridRectangle.separated where
  symm r s h := by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
theorem rectangleList_valid (rs : List GridRectangle) (hv : ∀ r ∈ rs, r.valid) :
    ∀ r ∈ rs.toFinset, r.valid := by
  intro r hr
  exact hv r (List.mem_toFinset.mp hr)
theorem rectangleList_separated (rs : List GridRectangle) (hp : rs.Pairwise GridRectangle.separated) :
    ∀ r ∈ rs.toFinset, ∀ s ∈ rs.toFinset, r ≠ s → r.separated s := by
  intro r hr s hs hne
  exact hp.forall (List.mem_toFinset.mp hr) (List.mem_toFinset.mp hs) hne
theorem rectangleList_checked (T : ℕ → Inclusion.Interval Dyadic × Inclusion.Interval Dyadic)
    (a : QuarticInput) (rs : List GridRectangle)
    (hc : ∀ r ∈ rs, quarticRectangleCheck T a r = true) :
    ∀ r ∈ rs.toFinset, quarticRectangleCheck T a r = true := by
  intro r hr
  exact hc r (List.mem_toFinset.mp hr)
theorem rectangleList_sum (rs : List GridRectangle) (hn : rs.Nodup) :
    ∑ r ∈ rs.toFinset, r.areaUnits = (rs.map GridRectangle.areaUnits).sum :=
  List.sum_toFinset _ hn
end EHP


/- For Teng Zhang's EHP quartic certificates, f40d41fa. -/
namespace EHP
inductive GridPartition where
  | leaf (r : GridRectangle)
  | vertical (x : ℕ) (a b : GridPartition)
  | horizontal (x : ℕ) (a b : GridPartition)

namespace GridPartition
def boxes : GridPartition → List GridRectangle
  | .leaf r => [r]
  | .vertical _ a b => a.boxes ++ b.boxes
  | .horizontal _ a b => a.boxes ++ b.boxes

def inside (l u v w : ℕ) (r : GridRectangle) : Prop :=
  l ≤ r.k₀ ∧ r.k₁ ≤ u ∧ v ≤ r.j₀ ∧ r.j₁ ≤ w

def check (l u v w : ℕ) : GridPartition → Bool
  | .leaf r => decide (l ≤ r.k₀ ∧ r.k₀ < r.k₁ ∧ r.k₁ ≤ u ∧ v ≤ r.j₀ ∧ r.j₀ < r.j₁ ∧ r.j₁ ≤ w)
  | .vertical x a b => decide (l ≤ x ∧ x ≤ u) && check l x v w a && check x u v w b
  | .horizontal x a b => decide (v ≤ x ∧ x ≤ w) && check l u v x a && check l u x w b

theorem sound (t : GridPartition) (l u v w : ℕ) (hu : u ≤ 256) (hw : w ≤ 256)
    (h : check l u v w t = true) :
    (∀ r ∈ t.boxes, r.valid ∧ inside l u v w r) ∧ t.boxes.Pairwise GridRectangle.separated := by
  induction t generalizing l u v w with
  | leaf r =>
    simp only [check, decide_eq_true_eq] at h
    simp only [boxes, List.mem_singleton, forall_eq, List.pairwise_singleton, and_true,
      GridRectangle.valid, inside]
    omega
  | vertical x a b ha hb =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨aa,ap⟩ := ha l x v w (h.1.1.2.trans hu) hw h.1.2
    obtain ⟨ba,bp⟩ := hb x u v w hu hw h.2
    simp only [boxes, List.pairwise_append]
    refine ⟨?_,ap,bp,?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with ra|rb
      · obtain ⟨ok,lo,hi,bot,top⟩ := aa r ra
        exact ⟨ok,lo,hi.trans h.1.1.2,bot,top⟩
      · obtain ⟨ok,lo,hi,bot,top⟩ := ba r rb
        exact ⟨ok,h.1.1.1.trans lo,hi,bot,top⟩
    · intro r hr s hs
      exact Or.inl ((aa r hr).2.2.1.trans (ba s hs).2.1)
  | horizontal x a b ha hb =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨aa,ap⟩ := ha l u v x hu (h.1.1.2.trans hw) h.1.2
    obtain ⟨ba,bp⟩ := hb l u x w hu hw h.2
    simp only [boxes, List.pairwise_append]
    refine ⟨?_,ap,bp,?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with ra|rb
      · obtain ⟨ok,lo,hi,bot,top⟩ := aa r ra
        exact ⟨ok,lo,hi,bot,top.trans h.1.1.2⟩
      · obtain ⟨ok,lo,hi,bot,top⟩ := ba r rb
        exact ⟨ok,lo,hi,h.1.1.1.trans bot,top⟩
    · intro r hr s hs
      exact Or.inr (Or.inr (Or.inl ((aa r hr).2.2.2.2.trans (ba s hs).2.2.2.1)))

theorem certify (t : GridPartition) (h : check 0 256 0 256 t = true) :
    (∀ r ∈ t.boxes, r.valid) ∧ t.boxes.Pairwise GridRectangle.separated ∧ t.boxes.Nodup := by
  obtain ⟨ok,sep⟩ := t.sound 0 256 0 256 le_rfl le_rfl h
  refine ⟨fun r hr => (ok r hr).1,sep,sep.imp_of_mem ?_⟩
  intro a b ha _ hab he
  subst b
  have hv := (ok a ha).1
  unfold GridRectangle.valid at hv
  unfold GridRectangle.separated at hab
  omega
end GridPartition
end EHP
