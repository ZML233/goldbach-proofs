import Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0.Labels

/- SPDX-License-Identifier: Apache-2.0

Shrinking a sequence of eventual conditions on labels to clopen conditions.
A countable set of coordinates is closed under chosen failure witnesses.
No countability assumption on the alphabet of letters is used.
-/

open Set Filter Function
open scoped Classical
noncomputable section
namespace CellBound

/-- An eventual test along every convergent sequence and any diverging ranks. -/
def TailTest (A : ℕ → Label → Prop) : Prop :=
  ∀ ⦃u t⦄, Converges u t → ∀ ⦃r : ℕ → ℕ⦄, Tendsto r atTop atTop →
    ∀ᶠ n in atTop, A (r n) (u n)

namespace Threshold

def hull (D : Set Letter) (hd : D.Countable) (x : Cut) : Cut where
  mem := {b | ∃ a ∈ D, a ∈ x ∧ b ≤ a}
  down h hb := by
    obtain ⟨a, ha, e, k⟩ := hb
    exact ⟨a, ha, e, le_trans h k⟩
  small := by
    refine ⟨D ∩ x.mem, hd.mono inter_subset_left, ?_, ?_⟩
    · intro a ha
      exact ⟨a, ha.1, ha.2, le_rfl⟩
    · rintro b ⟨a, ha, e, k⟩
      exact ⟨a, ⟨ha,e⟩, k⟩

theorem hull_mem {D : Set Letter} {hd : D.Countable} {x : Cut} {b : Letter} :
    b ∈ hull D hd x ↔ ∃ a ∈ D, a ∈ x ∧ b ≤ a := Iff.rfl

def project (D : Set Letter) (hd : D.Countable) (x : Label) : Label where
  nums := x.nums
  runs i :=
    { val := fun j => hull D hd ((x.runs i).val j)
      mono := by
        intro j k hjk
        apply Cut.below
        intro b hb
        obtain ⟨a, ha, e, hba⟩ := hull_mem.mp hb
        exact hull_mem.mpr ⟨a, ha, Cut.incl ((x.runs i).mono hjk) e, hba⟩ }

theorem project_mem {D : Set Letter} {hd : D.Countable} {x : Label}
    {i : ℕ} {k : Option ℕ} {b : Letter} :
    b ∈ ((project D hd x).runs i).valAt k ↔
      ∃ a ∈ D, a ∈ (x.runs i).valAt k ∧ b ≤ a := by
  cases k with
  | some j => exact Iff.rfl
  | none =>
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Run.mem_lim.mp h
      obtain ⟨a, ha, e, hba⟩ := (hull_mem (hd := hd)).mp hk
      exact ⟨a, ha, Run.mem_lim.mpr ⟨k,e⟩, hba⟩
    · rintro ⟨a, ha, e, hba⟩
      obtain ⟨k, hk⟩ := Run.mem_lim.mp e
      exact Run.mem_lim.mpr ⟨k, (hull_mem (hd := hd)).mpr ⟨a, ha, hk, hba⟩⟩

def support (x : Label) : Set Letter :=
  ⋃ i, ⋃ k, ((x.runs i).valAt k).gen

theorem countable_support (x : Label) : (support x).Countable :=
  countable_iUnion fun _ => countable_iUnion fun _ => Cut.gen_countable _

theorem supported {D : Set Letter} {x : Label} (h : support x ⊆ D)
    {i : ℕ} {k : Option ℕ} {b : Letter} (hb : b ∈ (x.runs i).valAt k) :
    ∃ a ∈ D, a ∈ (x.runs i).valAt k ∧ b ≤ a := by
  obtain ⟨a, ha, e⟩ := Cut.gen_cover _ hb
  exact ⟨a, h (mem_iUnion₂.mpr ⟨i,k,ha⟩), Cut.gen_subset _ ha, e⟩

abbrev SmallTest (D : Set Letter) := ℕ ⊕ (ℕ × Option ℕ × D)

def liftTest (D : Set Letter) : SmallTest D → Test
  | .inl i => .inl i
  | .inr (i,k,a) => .inr (i,k,a.val)

theorem conv_project {D : Set Letter} (hd : D.Countable) {x : Label} {u : ℕ → Label}
    (hs : ∀ n, support (u n) ⊆ D)
    (hr : ∀ a : SmallTest D, ∀ᶠ n in atTop,
      readout (u n) (liftTest D a) = readout x (liftTest D a)) :
    Converges u (project D hd x) := by
  refine ⟨fun i k b => ?_, fun j => hr (.inl j)⟩
  by_cases h : {a | a ∈ D ∧ b ≤ a}.Nonempty
  · obtain ⟨a, ⟨ha, hba⟩, amin⟩ := letter_min _ h
    filter_upwards [hr (.inr (i,k,⟨a, ha⟩))] with n hn
    have hi := (readout_eq (u n) x i k a).mp hn
    constructor
    · intro hb
      obtain ⟨c, hc, he, hbc⟩ := supported (hs n) hb
      exact project_mem.mpr ⟨a, ha, hi.mp (Cut.down _ (amin c ⟨hc,hbc⟩) he), hba⟩
    · intro hb
      obtain ⟨c, hc, he, hbc⟩ := project_mem.mp hb
      exact Cut.down _ hba (hi.mpr (Cut.down _ (amin c ⟨hc,hbc⟩) he))
  · refine Eventually.of_forall fun n => ?_
    constructor
    · intro hb
      obtain ⟨a, ha, _, hba⟩ := supported (hs n) hb
      exact (h ⟨a, ha, hba⟩).elim
    · intro hb
      obtain ⟨a, ha, _, hba⟩ := project_mem.mp hb
      exact (h ⟨a, ha, hba⟩).elim

def Pattern {m : ℕ} (q : Fin m → Test) (a : Fin m → ℕ) (x : Label) : Prop :=
  ∀ i, readout x (q i) = a i

variable (A : ℕ → Label → Prop)

def witness {m : ℕ} (q : Fin m → Test) (a : Fin m → ℕ) (r : ℕ) : Label :=
  if h : ∃ x, Pattern q a x ∧ ¬ A r x then h.choose else default

theorem witness_spec {m : ℕ} {q : Fin m → Test} {a : Fin m → ℕ} {r : ℕ}
    (h : ∃ x, Pattern q a x ∧ ¬ A r x) :
    Pattern q a (witness A q a r) ∧ ¬ A r (witness A q a r) := by
  rw [witness, dite_eq_left h]
  exact h.choose_spec

def grow (D : Set Letter) : Set Letter :=
  D ∪ ⋃ (m : ℕ) (q : Fin m → SmallTest D) (a : Fin m → ℕ) (r : ℕ),
    support (witness A (liftTest D ∘ q) a r)

theorem grow_countable {D : Set Letter} (hc : D.Countable) : (grow A D).Countable := by
  let _ := hc.to_subtype
  exact hc.union (countable_iUnion fun _ => countable_iUnion fun _ =>
    countable_iUnion fun _ => countable_iUnion fun _ => countable_support _)

def stages : ℕ → Set Letter
  | 0 => ∅
  | j+1 => grow A (stages j)

theorem stages_countable (j : ℕ) : (stages A j).Countable := by
  induction j with
  | zero => exact countable_empty
  | succ j ih => exact grow_countable A ih

theorem stages_mono : Monotone (stages A) :=
  monotone_nat_of_le_succ fun _ _ hb => Or.inl hb

def letters := ⋃ j, stages A j

theorem letters_countable : (letters A).Countable :=
  countable_iUnion (stages_countable A)

theorem small_stage (s : SmallTest (letters A)) :
    ∃ j, ∀ l, j ≤ l → ∃ q, liftTest (stages A l) q = liftTest (letters A) s := by
  rcases s with i | ⟨i,k,b⟩
  · exact ⟨0, fun _ _ => ⟨.inl i,rfl⟩⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.mp b.property
    exact ⟨j, fun _ hl => ⟨.inr (i,k,⟨b.val, stages_mono A hl hj⟩),rfl⟩⟩

theorem closed_support {m : ℕ} (q : Fin m → SmallTest (letters A))
    (a : Fin m → ℕ) (r : ℕ) :
    support (witness A (liftTest (letters A) ∘ q) a r) ⊆ letters A := by
  choose j hj using fun i => small_stage A (q i)
  let l := Finset.univ.sup j
  have h (i : Fin m) := hj i l (Finset.le_sup (Finset.mem_univ i))
  choose t ht using h
  have e : liftTest (letters A) ∘ q = liftTest (stages A l) ∘ t :=
    funext fun i => (ht i).symm
  rw [e]
  intro b hb
  refine mem_iUnion.mpr ⟨l+1, ?_⟩
  exact Or.inr (mem_iUnion₂.mpr ⟨m, t, mem_iUnion₂.mpr ⟨a,r,hb⟩⟩)

def safe (e : ℕ → Test) (r : ℕ) (x : Label) : Prop :=
  ∀ y, (∀ i < r, readout y (e i) = readout x (e i)) → A r y

theorem safe_steady (e : ℕ → Test) (r : ℕ) : Steady (safe A e r) := by
  intro u t h
  have ht : ∀ᶠ n in atTop, ∀ i ∈ Iio r, readout (u n) (e i) = readout t (e i) :=
    (eventually_all_finite (finite_Iio r)).mpr fun i _ => steady_readout (e i) h
  filter_upwards [ht] with n hn
  apply propext
  exact ⟨fun hv y hy => hv y fun i hi => (hy i hi).trans (hn i hi).symm,
    fun hv y hy => hv y fun i hi => (hy i hi).trans (hn i hi)⟩

theorem safe_tail (hA : TailTest A) {e : ℕ → SmallTest (letters A)}
    (he : Surjective e) : TailTest (safe A (liftTest (letters A) ∘ e)) := by
  intro u t h r hr
  let f := liftTest (letters A) ∘ e
  let q (n : ℕ) (j : Fin (r n)) := e j.val
  let a (n : ℕ) (j : Fin (r n)) := readout (u n) (f j.val)
  let v (n : ℕ) := witness A (liftTest (letters A) ∘ q n) (a n) (r n)
  let bad (n : ℕ) := ∃ x, Pattern (liftTest (letters A) ∘ q n) (a n) x ∧ ¬ A (r n) x
  by_contra hc
  have hb : ∃ᶠ n in atTop, bad n := by
    apply Frequently.mono (show ∃ᶠ n in atTop, ¬safe A f (r n) (u n)
      from not_eventually.mp hc)
    intro n hn
    unfold safe at hn
    push Not at hn
    obtain ⟨x,hx,hf⟩ := hn
    exact ⟨x, fun j => hx j.val j.isLt, hf⟩
  have ho (i : ℕ) : ∃ n, i ≤ n ∧ bad n := frequently_atTop.mp hb i
  choose w hw using ho
  have hwtop : Tendsto w atTop atTop := tendsto_atTop_mono (fun i => (hw i).1) tendsto_id
  have cv : Converges (v ∘ w) (project _ (letters_countable A) t) := by
    apply conv_project
    · exact fun i => closed_support A (q (w i)) (a (w i)) (r (w i))
    · intro p
      obtain ⟨j,rfl⟩ := he p
      filter_upwards [(hr.comp hwtop).eventually (eventually_gt_atTop j),
        steady_readout (f j) (h.comp hwtop)] with i hj hi
      have hv := (witness_spec A (hw i).2).1 ⟨j,hj⟩
      exact hv.trans hi
  obtain ⟨i, hi⟩ := (hA cv (hr.comp hwtop)).exists
  exact (witness_spec A (hw i).2).2 hi

end Threshold

theorem TailTest.shrink {A : ℕ → Label → Prop} (hA : TailTest A) :
    ∃ S : ℕ → Label → Prop, (∀ r, Steady (S r)) ∧ TailTest S ∧
      ∀ r x, S r x → A r x := by
  let _ := (Threshold.letters_countable A).to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (Threshold.SmallTest (Threshold.letters A))
  exact ⟨_, Threshold.safe_steady A (Threshold.liftTest _ ∘ e),
    Threshold.safe_tail A hA he, fun r x h => h x fun _ _ => rfl⟩

end CellBound
