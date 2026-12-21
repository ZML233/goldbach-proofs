import Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0.Control
import Conjectures.Cuts.Refutef791760f0c49074db6c6cfb0.Dense

/- SPDX-License-Identifier: Apache-2.0

Encoding the two meeting parameters. A private label carries an original label,
an extra track, an integer sequence and a slot. A joint label specifies two
consecutive jumps that share an endpoint.
-/

open Set Filter Function
open scoped Classical
noncomputable section
namespace CellBound

def weave {α : Type} (f g : ℕ → α) (i : ℕ) : α :=
  if i % 2 = 0 then f (i/2) else g (i/2)

theorem weave_even {α : Type} (f g : ℕ → α) (i : ℕ) : weave f g (2*i) = f i := by
  rw [weave, ite_eq_left (by omega), show 2*i/2 = i by omega]

theorem weave_odd {α : Type} (f g : ℕ → α) (i : ℕ) : weave f g (2*i+1) = g i := by
  rw [weave, ite_eq_right (by omega), show (2*i+1)/2 = i by omega]

def pack (t : Label) (f : Track) (g : ℕ → ℕ) (n : ℕ) : Label where
  runs := weave t.runs f
  nums := fun j => Nat.casesOn j n (weave g t.nums)

def original (u : Label) : Label where
  runs i := u.runs (2*i)
  nums i := u.nums (2*i+2)

def extra (u : Label) : Track := fun i => u.runs (2*i+1)

theorem original_pack (t : Label) (f : Track) (g : ℕ → ℕ) (n : ℕ) :
    original (pack t f g n) = t := by
  cases t
  simp only [original, pack, weave_even, weave_odd]

theorem extra_pack (t : Label) (f : Track) (g : ℕ → ℕ) (n : ℕ) :
    extra (pack t f g n) = f :=
  funext fun i => weave_odd _ _ i

theorem budget_pack (t : Label) (f : Track) (g : ℕ → ℕ) (n r : ℕ) :
    budget (pack t f g n) r = g r := weave_even _ _ _

theorem slot_pack (t : Label) (f : Track) (g : ℕ → ℕ) (n : ℕ) :
    slot (pack t f g n) = n := rfl

theorem carries_original : Carries original :=
  fun _ _ h => ⟨fun i => h.1 (2*i), fun i => h.2 (2*i+2)⟩

theorem Converges.extra {u : ℕ → Label} {t : Label} (h : Converges u t) :
    TConv (CellBound.extra ∘ u) (CellBound.extra t) := fun i => h.1 (2*i+1)

theorem pack_conv {u : ℕ → Label} {t : Label} {f : ℕ → Track} {h : Track}
    {g : ℕ → ℕ → ℕ} {g' : ℕ → ℕ} (n : ℕ) (hu : Converges u t) (hf : TConv f h)
    (hg : ∀ k, ∀ᶠ i in atTop, g i k = g' k) :
    Converges (fun i => pack (u i) (f i) (g i) n) (pack t h g' n) := by
  constructor
  · intro k
    by_cases e : k % 2 = 0
    · simp only [pack, weave, ite_eq_left e]
      exact hu.1 _
    · simp only [pack, weave, ite_eq_right e]
      exact hf _
  · rintro (_|k)
    · exact Eventually.of_forall fun _ => rfl
    · by_cases e : k % 2 = 0
      · simp only [pack, weave, ite_eq_left e]
        exact hg _
      · simp only [pack, weave, ite_eq_right e]
        exact hu.2 _

namespace Run

/-- Insert the prescribed cut x at position s while keeping the run increasing. -/
def adjustValue (v : Run) (s : ℕ) (x : Cut) (k : ℕ) : Cut :=
  if k < s then min (v.val k) x else if k = s then x else max (v.val k) x

theorem adjust_mono (v : Run) (s : ℕ) (x : Cut) : Monotone (adjustValue v s x) := by
  intro i j hij
  have h := v.mono hij
  unfold adjustValue
  split_ifs
  all_goals
    first
    | omega
    | exact min_le_min h le_rfl
    | exact max_le_max h le_rfl
    | exact le_rfl
    | exact min_le_right _ _
    | exact le_max_right _ _
    | exact le_trans (min_le_right _ _) (le_max_right _ _)

def adjust (v : Run) (s : ℕ) (x : Cut) : Run :=
  ⟨adjustValue v s x, adjust_mono v s x⟩

theorem adjust_here (v : Run) (s : ℕ) (x : Cut) : (adjust v s x).val s = x := by
  simp [adjust, adjustValue]

theorem adjust_self (v : Run) (s : ℕ) : adjust v s (v.val s) = v := by
  apply ext
  intro k
  change adjustValue v s _ _ = _
  unfold adjustValue
  split_ifs with h e
  · exact min_eq_left (v.mono h.le)
  · rw [e]
  · exact max_eq_left (v.mono (le_of_not_gt h))

theorem adjust_after (v : Run) {s k : ℕ} (h : s < k) (x : Cut) :
    (adjust v s x).val k = max (v.val k) x := by
  change adjustValue v s x k = _
  rw [adjustValue, ite_eq_right (not_lt.mpr h.le), ite_eq_right h.ne']

theorem adjust_lim (v : Run) (s : ℕ) (x : Cut) :
    (adjust v s x).lim = max v.lim x := by
  apply le_antisymm
  · apply Cut.below
    intro b hb
    obtain ⟨j,hj⟩ := mem_lim.mp hb
    let k := max j (s+1)
    have hk : s < k := lt_of_lt_of_le (Nat.lt_succ_self s) (le_max_right _ _)
    have h := Cut.incl ((adjust v s x).mono (show j ≤ k from le_max_left _ _)) hj
    rw [adjust_after v hk x] at h
    exact Cut.incl (max_le_max_right _ (v.le_lim k)) h
  · apply max_le
    · apply Cut.below
      intro b hb
      obtain ⟨j,hj⟩ := mem_lim.mp hb
      let k := max j (s+1)
      have hk : s < k := lt_of_lt_of_le (Nat.lt_succ_self s) (le_max_right _ _)
      apply mem_lim.mpr
      refine ⟨k, ?_⟩
      rw [adjust_after v hk x]
      exact Cut.incl (le_max_left _ _) (Cut.incl (v.mono (le_max_left _ _)) hj)
    · exact (v.adjust_here s x).ge.trans ((v.adjust s x).le_lim s)

theorem Conv.adjust {u : ℕ → Run} {v : Run} {a : ℕ → Cut} {x : Cut}
    (h : Conv u v) (ha : Cut.Conv a x) (s : ℕ) :
    Conv (fun i => Run.adjust (u i) s (a i)) (Run.adjust v s x) := by
  rintro (_|k)
  · simp only [valAt, adjust_lim]
    exact h.lim.max ha
  · by_cases e : k < s
    · simp only [valAt, Run.adjust, adjustValue, ite_eq_left e]
      exact (h.val _).min ha
    · by_cases j : k = s
      · subst k
        simp only [valAt, adjust_here]
        exact ha
      · simp only [valAt, Run.adjust, adjustValue, ite_eq_right e, ite_eq_right j]
        exact (h.val _).max ha

end Run

def leftParam (d : Code) (x : VectorC) (f : Track) (g : ℕ → ℕ) : Label :=
  pack (render d x) f g 0

def rightParam (d : Code) (y : VectorC) (h : Track) (n : ℕ) : Label :=
  pack (render d y) h (fun _ => 0) n

namespace Meeting

def first (w : Label) : Track := (original w).runs
def middle (r : ℕ) (w : Label) : VectorC := sample (first w) (r+1)
def second (r s : ℕ) (w : Label) : Track :=
  fun j => (extra w j).adjust s (middle r w j)

def allowance (r s : ℕ) (w : Label) (k : ℕ) : ℕ :=
  if k = r then max ((original w).nums k) s else (original w).nums k

def left (d : Code) (r s : ℕ) (w : Label) : Label :=
  leftParam d (sample (second r s w) (s+1)) (first w) (allowance r s w)

def right (d : Code) (r s : ℕ) (w : Label) : Label :=
  rightParam d (sample (first w) r) (second r s w) r

theorem upper (d : Code) (r s : ℕ) (w : Label) : s ≤ budget (left d r s w) r := by
  rw [left, leftParam, budget_pack, allowance, ite_eq_left rfl]
  exact le_max_right _ _

theorem index (d : Code) (r s : ℕ) (w : Label) : slot (right d r s w) = r := rfl

theorem first_conv {u : ℕ → Label} {t : Label} (h : Converges u t) :
    TConv (first ∘ u) (first t) := (carries_original h).1

theorem second_conv (r s : ℕ) {u : ℕ → Label} {t : Label} (h : Converges u t) :
    TConv (second r s ∘ u) (second r s t) :=
  fun j => (h.extra j).adjust ((first_conv h).sample (r+1) j) s

theorem carries_left (d : Code) (r s : ℕ) : Carries (left d r s) := by
  intro u t h
  apply pack_conv 0 (((second_conv r s h).sample (s+1)).render d) (first_conv h)
  intro k
  filter_upwards [(carries_original h).2 k] with i hi
  simp only [allowance, comp_apply] at hi ⊢
  rw [hi]

theorem carries_right (d : Code) (r s : ℕ) : Carries (right d r s) := by
  intro u t h
  exact pack_conv r (((first_conv h).sample r).render d) (second_conv r s h)
    (fun _ => Eventually.of_forall fun _ => rfl)

theorem carries_middle (d : Code) (r : ℕ) :
    Carries (fun w => render d (middle r w)) :=
  fun _ _ h => ((first_conv h).sample (r+1)).render d

theorem left_next (d : Code) (r s : ℕ) (w : Label) :
    sample (extra (left d r s w)) (r+1) = middle r w := by
  rw [left, leftParam, extra_pack]
  rfl

theorem right_next (d : Code) (r s : ℕ) (w : Label) :
    render d (sample (extra (right d r s w)) (s+1)) = original (left d r s w) := by
  rw [right, rightParam, extra_pack, left, leftParam, original_pack]

theorem left_now (d : Code) (r s : ℕ) (w : Label) :
    render d (sample (extra (left d r s w)) r) = original (right d r s w) := by
  rw [left, leftParam, extra_pack, right, rightParam, original_pack]

theorem right_now (d : Code) (r s : ℕ) (w : Label) :
    sample (extra (right d r s w)) s = middle r w := by
  rw [right, rightParam, extra_pack]
  exact funext fun _ => Run.adjust_here _ _ _

theorem realize (d : Code) {f h : Track} {g : ℕ → ℕ} {r s : ℕ}
    (e : sample f (r+1) = sample h s) (l : s ≤ g r) :
    ∃ w, left d r s w = leftParam d (sample h (s+1)) f g ∧
      right d r s w = rightParam d (sample f r) h r := by
  let w := pack ⟨f,g⟩ h (fun _ => 0) 0
  have h0 : original w = ⟨f,g⟩ := original_pack _ _ _ _
  have h1 : first w = f := by rw [first, h0]
  have h2 : second r s w = h := by
    funext j
    have h3 : extra w = h := extra_pack _ _ _ _
    rw [second, h3, middle, h1, e]
    exact Run.adjust_self _ _
  have h3 : allowance r s w = g := by
    funext k
    rw [allowance, h0]
    by_cases b : k = r
    · subst k
      exact (ite_eq_left rfl).trans (max_eq_left l)
    · exact ite_eq_right b
  refine ⟨w, ?_, ?_⟩
  · rw [left, h1, h2, h3]
  · rw [right, h1, h2]

end Meeting

end CellBound
