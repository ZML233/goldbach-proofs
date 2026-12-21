import Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0.Cuts

/- SPDX-License-Identifier: Apache-2.0

An auxiliary space of labels. Its countably many numerical entries and
countably many increasing sequences of cuts will encode all channel parameters.
-/

open Set Filter Function
open scoped Classical
noncomputable section
namespace CellBound

structure Label where
  runs : ℕ → Run
  nums : ℕ → ℕ

instance : Inhabited Label := ⟨⟨fun _ => default, fun _ => 0⟩⟩

def Converges (u : ℕ → Label) (t : Label) : Prop :=
  (∀ i, Run.Conv (fun n => (u n).runs i) (t.runs i)) ∧
  ∀ i, ∀ᶠ n in atTop, (u n).nums i = t.nums i

theorem converges_const (t : Label) : Converges (fun _ => t) t :=
  ⟨fun _ => Run.conv_const _, fun _ => Eventually.of_forall fun _ => rfl⟩

theorem Converges.comp {u : ℕ → Label} {t : Label} (h : Converges u t)
    {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) : Converges (u ∘ v) t :=
  ⟨fun i k b => hv.eventually (h.1 i k b), fun i => hv.eventually (h.2 i)⟩

theorem Converges.unique {u : ℕ → Label} {t x : Label} (h : Converges u t)
    (k : Converges u x) : t = x := by
  have e : t.runs = x.runs :=
    funext fun i => Run.ext fun j => ((h.1 i).val j).unique ((k.1 i).val j)
  have f : t.nums = x.nums := by
    funext i
    obtain ⟨_, a, b⟩ := ((h.2 i).and (k.2 i)).exists
    exact a.symm.trans b
  cases t
  cases x
  congr

/-- Locally constant in the topology of the labels. -/
def Steady {α : Type} (F : Label → α) : Prop :=
  ∀ ⦃u t⦄, Converges u t → ∀ᶠ n in atTop, F (u n) = F t

def Carries (f : Label → Label) : Prop :=
  ∀ ⦃u t⦄, Converges u t → Converges (f ∘ u) (f t)

theorem steady_const {α : Type} (a : α) : Steady (fun _ => a) :=
  fun _ _ _ => Eventually.of_forall fun _ => rfl

theorem Steady.comp {α : Type} {F : Label → α} {g : Label → Label}
    (hf : Steady F) (hg : Carries g) : Steady (fun x => F (g x)) :=
  fun _ _ h => hf (hg h)

theorem Steady.map {α β : Type} {F : Label → α} (hf : Steady F) (k : α → β) :
    Steady (fun x => k (F x)) := by
  intro u t h
  filter_upwards [hf h] with i hi using congrArg k hi

theorem Steady.map₂ {α β γ : Type} {F : Label → α} {G : Label → β}
    (hf : Steady F) (hg : Steady G) (k : α → β → γ) :
    Steady (fun x => k (F x) (G x)) := by
  intro u t h
  filter_upwards [hf h, hg h] with i hi ki
  rw [hi, ki]

theorem Steady.and {A B : Label → Prop} (ha : Steady A) (hb : Steady B) :
    Steady (fun x => A x ∧ B x) := ha.map₂ hb And

theorem Steady.or {A B : Label → Prop} (ha : Steady A) (hb : Steady B) :
    Steady (fun x => A x ∨ B x) := ha.map₂ hb Or

theorem Steady.neg {A : Label → Prop} (ha : Steady A) :
    Steady (fun x => ¬ A x) := ha.map Not

theorem Steady.eventually_true {A : Label → Prop} {u : ℕ → Label} {t : Label}
    (ha : Steady A) (h : Converges u t) (ht : A t) : ∀ᶠ i in atTop, A (u i) :=
  (ha h).mono fun _ e => e.symm ▸ ht

theorem steady_num (j : ℕ) : Steady (fun x => x.nums j) := fun _ _ h => h.2 j

/-- A test is an integer coordinate or a membership question at one cut.
The slot none denotes the union of a run. -/
abbrev Test := ℕ ⊕ (ℕ × Option ℕ × Letter)

def readout (t : Label) : Test → ℕ
  | .inl i => t.nums i
  | .inr (i, k, b) => if b ∈ (t.runs i).valAt k then 1 else 0

theorem readout_eq (t x : Label) (i : ℕ) (k : Option ℕ) (b : Letter) :
    readout t (.inr (i,k,b)) = readout x (.inr (i,k,b)) ↔
    (b ∈ (t.runs i).valAt k ↔ b ∈ (x.runs i).valAt k) := by
  simp only [readout]
  split_ifs <;> simp_all

theorem steady_readout (a : Test) : Steady (fun x => readout x a) := by
  intro u t h
  rcases a with j|⟨i,k,b⟩
  · exact h.2 j
  · exact (h.1 i k b).mono fun _ hi => (readout_eq _ _ _ _ _).mpr hi

theorem converges_of_readout {u : ℕ → Label} {t : Label}
    (h : ∀ a, ∀ᶠ n in atTop, readout (u n) a = readout t a) : Converges u t :=
  ⟨fun i k b => (h (.inr (i,k,b))).mono fun _ hi => (readout_eq _ _ _ _ _).mp hi,
    fun j => h (.inl j)⟩

namespace Cut

theorem local_test (x : Cut) : ∃ D : Set Letter, D.Countable ∧
    ∀ u : ℕ → Cut, (∀ b ∈ D, ∀ᶠ n in atTop, (b ∈ u n ↔ b ∈ x)) → Conv u x := by
  have main : ∀ (D : Set Letter), x.gen ⊆ D → (∀ b : Letter, b ∉ x → ∃ a ∈ D, a ∉ x ∧ a ≤ b) →
      ∀ u : ℕ → Cut, (∀ b ∈ D, ∀ᶠ n in atTop, (b ∈ u n ↔ b ∈ x)) → Conv u x := by
    intro D hg hc u h b
    by_cases hb : b ∈ x
    · obtain ⟨a, ha, hba⟩ := x.gen_cover hb
      filter_upwards [h a (hg ha)] with i hi
      exact iff_of_true ((u i).down hba (hi.mpr (x.gen_subset ha))) hb
    · obtain ⟨a, ha, na, hab⟩ := hc b hb
      filter_upwards [h a ha] with i hi
      exact iff_of_false (fun he => na (hi.mp ((u i).down hab he))) hb
  by_cases h : {b : Letter | b ∉ x}.Nonempty
  · obtain ⟨a, ha, amin⟩ := letter_min _ h
    exact ⟨insert a x.gen, x.gen_countable.insert _, main _ (subset_insert _ _)
      (fun b hb => ⟨a, mem_insert _ _, ha, amin b hb⟩)⟩
  · exact ⟨x.gen, x.gen_countable, main _ Subset.rfl fun b hb => (h ⟨b,hb⟩).elim⟩

end Cut

theorem local_test (t : Label) : ∃ D : Set Test, D.Countable ∧ D.Nonempty ∧
    ∀ u : ℕ → Label, (∀ b ∈ D, ∀ᶠ n in atTop, readout (u n) b = readout t b) →
      Converges u t := by
  choose A hA ha using Cut.local_test
  let D : Set Test := range Sum.inl ∪
    ⋃ i, ⋃ k, (fun b => Sum.inr (i,k,b)) '' A ((t.runs i).valAt k)
  refine ⟨D, (countable_range _).union (countable_iUnion fun i =>
    countable_iUnion fun k => (hA _).image _), ⟨.inl 0, Or.inl ⟨0,rfl⟩⟩, ?_⟩
  intro u hu
  refine ⟨fun i k => ha _ _ ?_, fun j => hu _ (Or.inl ⟨j,rfl⟩)⟩
  intro b hb
  have hm : Sum.inr (i,k,b) ∈ D :=
    Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨k, ⟨b, hb, rfl⟩⟩⟩)
  exact (hu _ hm).mono fun _ hi => (readout_eq _ _ _ _ _).mp hi

theorem enum_exists (t : Label) : ∃ e : ℕ → Test,
    ∀ u : ℕ → Label, (∀ i, ∀ᶠ n in atTop, readout (u n) (e i) = readout t (e i)) →
      Converges u t := by
  obtain ⟨D, hc, hn, h⟩ := local_test t
  obtain ⟨e, rfl⟩ := hc.exists_eq_range hn
  refine ⟨e, fun u hu => h u ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hu i

def probes (t : Label) := (enum_exists t).choose

def hood (t : Label) (k : ℕ) (x : Label) : Prop :=
  ∀ i < k, readout x (probes t i) = readout t (probes t i)

theorem hood_self (t : Label) (k : ℕ) : hood t k t := fun _ _ => rfl

theorem hood_zero (t x : Label) : hood t 0 x := fun _ hi => (Nat.not_lt_zero _ hi).elim

theorem hood_mono {t x : Label} {j k : ℕ} (hj : j ≤ k) (h : hood t k x) :
    hood t j x := fun i hi => h i (lt_of_lt_of_le hi hj)

theorem steady_hood (t : Label) (k : ℕ) : Steady (hood t k) := by
  induction k with
  | zero =>
    intro u x _
    exact Eventually.of_forall fun n => propext (iff_of_true (hood_zero _ _) (hood_zero _ _))
  | succ k ih =>
    have e : hood t (k+1) = fun x =>
        hood t k x ∧ readout x (probes t k) = readout t (probes t k) := by
      funext x
      apply propext
      constructor
      · exact fun h => ⟨hood_mono (Nat.le_succ _) h, h _ (Nat.lt_succ_self k)⟩
      · rintro ⟨h,e⟩ i hi
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hlt
        · exact e
        · exact h i hlt
    rw [e]
    exact ih.and ((steady_readout _).map (fun m => m = _))

theorem Converges.hood {u : ℕ → Label} {t : Label} (h : Converges u t)
    (k : ℕ) : ∀ᶠ n in atTop, CellBound.hood t k (u n) :=
  (steady_hood t k).eventually_true h (hood_self t k)

theorem converges_of_hood {u : ℕ → Label} {t : Label}
    (h : ∀ k, ∀ᶠ n in atTop, hood t k (u n)) : Converges u t := by
  apply (enum_exists t).choose_spec
  intro i
  exact (h (i+1)).mono fun _ hi => hi _ (Nat.lt_succ_self i)

theorem converges_diag {u : ℕ → Label} {t : Label}
    (h : ∀ k, hood t k (u k)) : Converges u t :=
  converges_of_hood fun k => (eventually_ge_atTop k).mono fun n hn => hood_mono hn (h n)

end CellBound
