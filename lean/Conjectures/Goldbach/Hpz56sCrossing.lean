import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Set
open scoped BigOperators

private noncomputable def raw (a b t : ℝ) : ℝ := (a*(1+t)-b*t)/(a+b)
private noncomputable def clip (a b t : ℝ) : ℝ := max 0 (min 1 (raw a b t))
private noncomputable def den (a b t : ℝ) : ℝ := max t (min (t+1) (a*(2*t+1)/(a+b)))

private theorem rawComplement {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    raw b a t = 1 - raw a b t := by
  unfold raw
  have h : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  rw [add_comm b a]
  field_simp
  ring

private theorem clipComplement {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    clip b a t = 1 - clip a b t := by
  unfold clip
  rw [rawComplement ha hb]
  generalize raw a b t = x
  by_cases hx : x ≤ 0
  · rw [min_eq_left (by linarith : 1 ≤ 1-x), min_eq_right (by linarith : x ≤ 1),
      max_eq_left hx, max_eq_right zero_le_one, sub_zero]
  by_cases hx' : 1 ≤ x
  · rw [min_eq_right (by linarith : 1-x ≤ 1), min_eq_left hx',
      max_eq_right zero_le_one, max_eq_left (by linarith : 1-x ≤ 0), sub_self]
  rw [min_eq_right (by linarith : 1-x ≤ 1), min_eq_right (le_of_not_ge hx'),
    max_eq_right (by linarith : 0 ≤ 1-x), max_eq_right (le_of_not_ge hx)]

private theorem denFirst {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    t + clip a b t = den a b t := by
  unfold clip den
  rw [← max_add_add_left, ← min_add_add_left, add_zero]
  have h : t + raw a b t = a * (2*t+1)/(a+b) := by
    unfold raw
    have hne : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
    field_simp
    ring
  rw [h]

private theorem denSecond {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    t + 1 - clip a b t = den b a t := by
  rw [← denFirst hb ha, clipComplement ha hb]
  ring

private theorem denStrict {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : StrictMono (den a b) := by
  intro x y h
  unfold den
  refine max_lt_max h (min_lt_min (by linarith) ?_)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) ha) (add_pos ha hb)

private theorem denZero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    den a b 0 = a/(a+b) := by
  have h := add_pos ha hb
  have h₁ : a/(a+b) ≤ 1 := (div_le_one h).mpr (by linarith)
  have h₂ : 0 ≤ a/(a+b) := (div_pos ha h).le
  unfold den
  simp only [zero_add, mul_zero, zero_add, mul_one, min_eq_right h₁, max_eq_right h₂]

private theorem denPos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    0 < den a b t := by
  have haz : 0 < den a b 0 := by rw [denZero ha hb]; exact div_pos ha (add_pos ha hb)
  exact haz.trans_le ((denStrict ha hb).monotone ht)

private theorem denContinuous (a b : ℝ) : Continuous (den a b) := by
  unfold den
  refine continuous_id.max ((continuous_id.add continuous_const).min ?_)
  exact (continuous_const.mul ((continuous_const.mul continuous_id).add continuous_const)).div_const _

private noncomputable def row (a b t : ℝ) : ℝ := a^2 / den a b t + b^2 / den b a t
private noncomputable def profile (I : Finset ℕ) (a b : ℕ → ℝ) (h t : ℝ) : ℝ :=
  h/(1+t) + ∑ i ∈ I, row (a i) (b i) t

private theorem rowStrict {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hxy : x < y) :
    row a b y < row a b x := by
  unfold row
  exact add_lt_add
    (div_lt_div_of_pos_left (pow_pos ha _) (denPos ha hb hx) (denStrict ha hb hxy))
    (div_lt_div_of_pos_left (pow_pos hb _) (denPos hb ha hx) (denStrict hb ha hxy))

private theorem profileStrict {I : Finset ℕ} {a b : ℕ → ℝ} {h : ℝ}
    (hI : I.Nonempty) (hh : 0 ≤ h) (hp : ∀ i ∈ I, 0 < a i ∧ 0 < b i) :
    StrictAntiOn (profile I a b h) (Ici 0) := by
  intro x hx y _ hxy
  have hx₀ : 0 ≤ x := hx
  exact add_lt_add_of_le_of_lt
    (div_le_div_of_nonneg_left hh (by linarith) (by linarith))
    (sum_lt_sum_of_nonempty hI (fun i hi => rowStrict (hp i hi).1 (hp i hi).2 hx₀ hxy))

private theorem rowZero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    row a b 0 = (a+b)^2 := by
  rw [row, denZero ha hb, denZero hb ha, add_comm b a]
  have h₀ : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  have h₁ : a ≠ 0 := ne_of_gt ha
  have h₂ : b ≠ 0 := ne_of_gt hb
  field_simp <;> ring

private theorem aboveAtZero {I : Finset ℕ} {a b : ℕ → ℝ} {h : ℝ}
    (hI : I.Nonempty) (hp : ∀ i ∈ I, 0 < a i ∧ 0 < b i) :
    h + (∑ i ∈ I, ((a i)^2 + (b i)^2)) < profile I a b h 0 := by
  rw [profile, add_zero, div_one]
  apply add_lt_add_of_le_of_lt (le_refl h)
  refine sum_lt_sum_of_nonempty hI fun i hi => ?_
  rw [rowZero (hp i hi).1 (hp i hi).2]
  nlinarith only [mul_pos (hp i hi).1 (hp i hi).2]

private theorem rowAtTwo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    row a b 2 < a^2+b^2 := by
  have hpa : 1 < den a b 2 := (by norm_num : (1:ℝ) < 2).trans_le (le_max_left _ _)
  have hpb : 1 < den b a 2 := (by norm_num : (1:ℝ) < 2).trans_le (le_max_left _ _)
  unfold row
  simpa only [div_one] using add_lt_add
    (div_lt_div_of_pos_left (pow_pos ha 2) zero_lt_one hpa)
    (div_lt_div_of_pos_left (pow_pos hb 2) zero_lt_one hpb)

private theorem belowAtTwo {I : Finset ℕ} {a b : ℕ → ℝ} {h : ℝ}
    (hI : I.Nonempty) (hh : 0 ≤ h) (hp : ∀ i ∈ I, 0 < a i ∧ 0 < b i) :
    profile I a b h 2 < h + (∑ i ∈ I, ((a i)^2 + (b i)^2)) := by
  unfold profile
  have hh' : h/(1+2) ≤ h := (div_le_iff₀ (by norm_num : (0:ℝ) < 1+2)).mpr (by linarith)
  exact add_lt_add_of_le_of_lt hh' (sum_lt_sum_of_nonempty hI fun i hi => rowAtTwo (hp i hi).1 (hp i hi).2)

private theorem profileContinuous {I : Finset ℕ} {a b : ℕ → ℝ} {h : ℝ}
    (hp : ∀ i ∈ I, 0 < a i ∧ 0 < b i) :
    ContinuousOn (profile I a b h) (Set.Icc 0 2) := by
  unfold profile
  refine (continuousOn_const.div ((continuous_const.add continuous_id).continuousOn) ?_).add ?_
  · intro t ht
    have ht0 : 0 ≤ t := ht.1
    change (1:ℝ)+t ≠ 0
    linarith
  refine continuousOn_finsetSum I fun i hi => ?_
  unfold row
  refine (continuousOn_const.div (denContinuous _ _).continuousOn ?_).add
    (continuousOn_const.div (denContinuous _ _).continuousOn ?_)
  · exact fun _ ht => ne_of_gt (denPos (hp i hi).1 (hp i hi).2 ht.1)
  · exact fun _ ht => ne_of_gt (denPos (hp i hi).2 (hp i hi).1 ht.1)

private theorem crossingCore {I : Finset ℕ} {a b : ℕ → ℝ} {h : ℝ}
    (hI : I.Nonempty) (hh : 0 ≤ h) (hp : ∀ i ∈ I, 0 < a i ∧ 0 < b i) :
    ∃! t : ℝ, 0 < t ∧ profile I a b h t = h + (∑ i ∈ I, ((a i)^2 + (b i)^2)) := by
  let target := h + (∑ i ∈ I, ((a i)^2 + (b i)^2))
  have hl : profile I a b h 2 < target := belowAtTwo hI hh hp
  have hu : target < profile I a b h 0 := aboveAtZero hI hp
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 2)
    (profileContinuous hp) (show target ∈ Set.Icc _ _ from ⟨hl.le, hu.le⟩)
  have htpos : 0 < t := by
    have ht0 : 0 ≤ t := ht.1
    by_contra hnt
    have htz : t = 0 := le_antisymm (le_of_not_gt hnt) ht0
    rw [htz] at hte
    linarith
  refine ⟨t, ⟨htpos, hte⟩, ?_⟩
  intro s hs
  exact (profileStrict hI hh hp).injOn hs.1.le htpos.le (hs.2.trans hte.symm)


theorem Conjectures.Goldbach.Hpz56sCrossing : (by
  classical
  exact
    ∀ (I : Finset ℕ) (a b : ℕ → ℝ) (h : ℝ), I.Nonempty → 0 ≤ h →
      (∀ i ∈ I, 0 < a i ∧ 0 < b i) →
      let u := fun (i : ℕ) (t : ℝ) => max 0 (min 1 ((a i*(1+t)-b i*t)/(a i+b i)))
      ∃! t : ℝ, 0 < t ∧
        h/(1+t) + (∑ i ∈ I, ((a i)^2/(t+u i t) + (b i)^2/(t+1-u i t))) =
          h + (∑ i ∈ I, ((a i)^2 + (b i)^2))) := by
  intro I a b h hI hh hp
  change ∃! t : ℝ, 0 < t ∧
    h/(1+t) + (∑ i ∈ I, ((a i)^2/(t+clip (a i) (b i) t) +
      (b i)^2/(t+1-clip (a i) (b i) t))) =
    h + (∑ i ∈ I, ((a i)^2 + (b i)^2))
  have heq (t : ℝ) : h/(1+t) + (∑ i ∈ I, ((a i)^2/(t+clip (a i) (b i) t) +
      (b i)^2/(t+1-clip (a i) (b i) t))) = profile I a b h t := by
    unfold profile row
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [denFirst (hp i hi).1 (hp i hi).2, denSecond (hp i hi).1 (hp i hi).2]
  obtain ⟨t, ht, hu⟩ := crossingCore hI hh hp
  refine ⟨t, ⟨ht.1, (heq t).trans ht.2⟩, ?_⟩
  intro y hy
  exact hu y ⟨hy.1, (heq y).symm.trans hy.2⟩
