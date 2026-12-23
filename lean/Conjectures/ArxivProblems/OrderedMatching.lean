import Mathlib

/-!
# The two-colour nonnested ordered matching theorem

This proof is finite: signed lattice sums and a Boolean subset convolution.
The final declaration uses the statement in frozen/expected.txt verbatim.
-/

/-! ## OMBase -/

/- The slot labels are arbitrary natural numbers; subsets retain their order.
   Vertices in the matching problem are numbered starting at zero. -/
noncomputable section
namespace OMV
open Finset
abbrev Pt := ℕ → ℕ
abbrev FieldFn := ℕ → Pt → ℤ
abbrev Color := ℕ → ℕ → Bool

def res (s : Finset ℕ) (x : Pt) : Pt := fun i => if i ∈ s then x i else 0
def bump (x : Pt) (j : ℕ) : Pt := fun i => if i = j then x i + 1 else x i
def Near (s : Finset ℕ) (x y : Pt) : Prop :=
  ∀ i ∈ s, x i ≤ y i ∧ y i ≤ x i + 1

open Classical in
def box (s D : Finset ℕ) : Finset Pt :=
  (s.pi fun _ => D).image fun x i => if h : i ∈ s then x i h else 0

def sgn (D : Finset ℕ) (j : ℕ) : ℤ := (-1) ^ (D.filter (· < j)).card

def w (f : FieldFn) : List ℕ → Finset ℕ → Pt → ℤ
  | [], _, _ => 1
  | i :: l, D, x => ∑ j ∈ D, sgn D j * (f i (bump x j) - f i x) *
      w f l (D.erase j) (bump x j)

def weight (f : FieldFn) (s : Finset ℕ) (x : Pt) : ℤ :=
  w f (s.sort (· ≤ ·)) s x

def Wins (c : Color) (k d : ℕ) (b : Bool) : Prop :=
  ∃ M : Finset (ℕ × ℕ), M.card = d ∧
    (∀ e ∈ M, 3*k ≤ e.1 ∧ e.1 < e.2 ∧ e.2+1 < 3*(k+d) ∧ c e.1 e.2 = b) ∧
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
    (∀ e ∈ M, ∀ f ∈ M, e.1 < f.1 → e.2 ≤ f.2)

def Factors (c : Color) (n : ℕ) : Prop :=
  ∃ a b : ℕ → Finset ℕ → ℤ,
    (∀ k, a k ∅ = 1) ∧ (∀ k, b k ∅ = 1) ∧
    (∀ k (s : Finset ℕ), k + s.card ≤ n → a k s ≠ 0 → Wins c k s.card true) ∧
    (∀ k (s : Finset ℕ), k + s.card ≤ n → b k s ≠ 0 → Wins c k s.card false) ∧
    (∀ k (s : Finset ℕ), k + s.card ≤ n →
      (∑ t ∈ s.powerset, a k t * b (k + t.card) (s \ t)) = 1)

end OMV
end

/-! ## Boxes -/

noncomputable section
namespace OMV
open Finset
open scoped Classical

theorem mem_box {s D : Finset ℕ} {x : Pt} :
    x ∈ box s D ↔ (∀ i ∈ s, x i ∈ D) ∧ (∀ i ∉ s, x i = 0) := by
  rw [box, mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [mem_pi] at hf
    exact ⟨fun i hi => by simpa [hi] using hf i hi,
           fun i hi => by simp [hi]⟩
  · rintro ⟨h, h'⟩
    refine ⟨fun i _ => x i, mem_pi.mpr (fun i hi => h i hi), ?_⟩
    funext i
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi, h' i hi]

@[simp] theorem box_empty (D : Finset ℕ) : box ∅ D = {fun _ => 0} := by
  ext x
  simp [mem_box, funext_iff]

theorem sum_box_erase {i : ℕ} {s : Finset ℕ} (hi : i ∈ s) (D : Finset ℕ) (F : Pt → ℤ) :
    (∑ x ∈ box s D, F x) =
      ∑ y ∈ box (s.erase i) D, ∑ a ∈ D, F (Function.update y i a) := by
  symm
  trans ∑ p ∈ box (s.erase i) D ×ˢ D, F (Function.update p.1 i p.2)
  · rw [sum_product]
  refine sum_bij' (fun p _ => Function.update p.1 i p.2)
    (fun x _ => (Function.update x i 0, x i)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨y,a⟩ hp
    obtain ⟨hy, ha⟩ := mem_product.mp hp
    obtain ⟨h, h'⟩ := mem_box.mp hy
    apply mem_box.mpr
    constructor
    · intro j hj
      by_cases he : j = i
      · simpa [he] using ha
      · rw [Function.update_of_ne he]
        exact h _ (mem_erase.mpr ⟨he,hj⟩)
    · intro j hj
      have hne : j ≠ i := fun e => hj (e.symm ▸ hi)
      rw [Function.update_of_ne hne]
      exact h' _ (fun hmem => hj (mem_of_mem_erase hmem))
  · intro x hx
    obtain ⟨h, h'⟩ := mem_box.mp hx
    refine mem_product.mpr ⟨mem_box.mpr ⟨?_,?_⟩, h i hi⟩
    · intro j hj
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      simp only [Function.update_of_ne hne]
      exact h _ hj
    · intro j hj
      by_cases he : j = i
      · simp [he]
      · simp only [Function.update_of_ne he]
        exact h' _ (fun hj' => hj (mem_erase.mpr ⟨he,hj'⟩))
  · rintro ⟨y,a⟩ hp
    have hy := (mem_box.mp (mem_product.mp hp).1).2 i (notMem_erase _ _)
    change y i = 0 at hy
    apply Prod.ext
    · funext j
      by_cases e : j = i <;> simp [e, hy]
    · simp
  · intro x hx
    funext j
    by_cases e : j = i <;> simp [e]

end OMV
end

/-! ## Defs -/

noncomputable section
namespace OMV
open Finset
open scoped Classical

def P (n : ℕ) : ℤ := 20 * (n + 1 : ℤ)
def pad (n : ℕ) : ℤ := 1000 * (n + 1 : ℤ)^3
def step (n : ℕ) : ℤ := 4 * (n + 1 : ℤ) * pad n
def gap (n : ℕ) : ℤ := 10 * step n
def top (n : ℕ) : ℕ := (gap n * (2*n+4 : ℤ)).toNat

def base (n k d : ℕ) : ℤ := (d : ℤ) * (gap n * (2*k+d : ℤ) + pad n)
def cost (n k : ℕ) (x : Pt) (t : ℤ) (u : Finset ℕ) : ℤ :=
  (∑ i ∈ u, (x i : ℤ)) - base n k u.card - t * u.card

def Low (n k : ℕ) (s : Finset ℕ) (x : Pt) (t : ℤ) (u : Finset ℕ) : Prop :=
  u ⊆ s ∧ ∀ v ⊆ s, cost n k x t u ≤ cost n k x t v

def tol (n r : ℕ) : ℤ := 2 * (n + 1 : ℤ) * r
def Good (n k : ℕ) (s : Finset ℕ) (x : Pt) (r : ℕ) (u : Finset ℕ) : Prop :=
  u ⊆ s ∧ ∃ t : ℤ, -(P n+2) ≤ t ∧ t ≤ P n + 2 ∧
    ∀ v ⊆ s, cost n k x t u ≤ cost n k x t v + tol n r

def Red (n k : ℕ) (s : Finset ℕ) (x : Pt) : Prop :=
  Low n k s x (-5) s
def Blue (n k : ℕ) (s : Finset ℕ) (x : Pt) : Prop :=
  Low n k s x 5 ∅

def Small (n k : ℕ) (s : Finset ℕ) : Prop := k+s.card ≤ n

def below (n k : ℕ) (s : Finset ℕ) (x : Pt) (i : ℕ) : Prop :=
  ∃ u, Low n k s x (-(P n)) u ∧ i ∈ u
def above (n k : ℕ) (s : Finset ℕ) (x : Pt) (i : ℕ) : Prop :=
  ∃ u, Low n k s x (P n) u ∧ i ∉ u

def Visible (n k : ℕ) (s : Finset ℕ) (x : Pt) : Prop :=
  Low n k s x (-(P n+2)) ∅ ∧ Low n k s x (P n+2) s

def Splits (n k : ℕ) (s : Finset ℕ) (x : Pt) (a : Finset ℕ) : Prop :=
  a ⊆ s ∧ ∃ t : ℤ, -(P n)+3 ≤ t ∧ t ≤ P n-3 ∧
    ∀ y, Near s x y → Low n k s y t a

def Both (n k : ℕ) (s : Finset ℕ) (x : Pt) (a : Finset ℕ) : Prop :=
  a ⊆ s ∧ Red n k a (res a x) ∧ Blue n (k+a.card) (s \ a) (res (s \ a) x)

def Mixed (n k : ℕ) (s : Finset ℕ) (x : Pt) : Prop :=
  ∀ i ∈ s, ∀ y, Near s x y → ¬below n k s y i ∧ ¬above n k s y i

end OMV
end

/-! ## Events -/

noncomputable section
namespace OMV
open Finset
open scoped Classical

abbrev Ev := ℕ ×ₗ ℕ
def lv (n v : ℕ) : ℕ := v / (step n).toNat
def ev (n : ℕ) (x : Pt) (i b : ℕ) : Ev := toLex (lv n (x i) + b,i)
def strip (n : ℕ) (x : Pt) (r i : ℕ) : Finset Ev :=
  (Icc (lv n (x i - r)) (lv n (x i + r) + 1)).image fun z => toLex (z,i)
def events (n : ℕ) (s : Finset ℕ) (x : Pt) (r : ℕ) : Finset Ev :=
  s.biUnion (strip n x r)

def count (n : ℕ) (s : Finset ℕ) (x : Pt) (r : ℕ) (e : Ev) : ℕ :=
  ((events n s x r).filter (· < e)).card

def Close (s : Finset ℕ) (x y : Pt) : Prop :=
  ∀ i ∈ s, x i ≤ y i + 1 ∧ y i ≤ x i + 1

def Feas (n k : ℕ) (s : Finset ℕ) (x : Pt) (i b r : ℕ) : Prop :=
  ∃ u, Good n k s x r u ∧ i ∉ u ∧
    r ≤ 3*(k+u.card) + count n (s \ u) x r (ev n x i b)

def pos (n k : ℕ) (s : Finset ℕ) (x : Pt) (i b : ℕ) : ℕ :=
  ((range (3*n+1)).filter (Feas n k s x i b)).sup id

def field (c : Color) (n k : ℕ) (s : Finset ℕ) : FieldFn := fun i x =>
  if below n k s x i then 0 else if above n k s x i then 1 else
    if c (pos n k s x i 0) (pos n k s x i 1) then 1 else 0

end OMV
end

/-! ## CutsBase -/

noncomputable section
namespace OMV
open Finset
open scoped Classical

variable {n k r i : ℕ} {s a u b : Finset ℕ} {x y : Pt} {t z : ℤ}

theorem low_exists (n k : ℕ) (s : Finset ℕ) (x : Pt) (t : ℤ) : ∃ u, Low n k s x t u := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s.powerset (cost n k x t) s.powerset_nonempty
  exact ⟨a, mem_powerset.mp ha, fun v hv => hmin v (mem_powerset.mpr hv)⟩

namespace Cut

theorem pos_gap (n : ℕ) : 0 < gap n := by
  unfold gap step pad
  positivity

theorem restrict (h : u ⊆ s) : cost n k (res s x) t u = cost n k x t u := by
  have eq : (∑ i ∈ u, (res s x i : ℤ)) = ∑ i ∈ u, (x i : ℤ) :=
    sum_congr rfl (fun i hi => by simp [res, h hi])
  unfold cost
  rw [eq]

@[simp] theorem empty : cost n k x t ∅ = 0 := by
  simp [cost, base]

theorem join (h : Disjoint a u) :
    cost n k x t (a ∪ u) = cost n k x t a + cost n (k + a.card) x t u := by
  unfold cost base
  rw [sum_union h, card_union_of_disjoint h]
  push_cast
  ring

theorem shift (i j : ℕ) :
    cost n (k + i) x t u =
      cost n (k + (i+j)) x t u + 2 * gap n * j * u.card := by
  unfold cost base
  push_cast
  ring

/-- The cost of crossing a cut has an exact, nonnegative defect. -/
theorem partition (a u : Finset ℕ) :
    cost n k x t u = cost n k x t (a ∩ u) + cost n (k+a.card) x t (u \ a)
      + 2 * gap n * (a \ u).card * (u \ a).card := by
  have dis : Disjoint (a ∩ u) (u \ a) :=
    Finset.disjoint_sdiff.mono_left Finset.inter_subset_left
  have un : (a ∩ u) ∪ (u \ a) = u := by
    ext i
    simp only [mem_union, mem_inter, mem_sdiff]
    by_cases h : i ∈ a <;> simp [h]
  have h := join (n := n) (k := k) (x := x) (t := t) dis
  rw [un, shift (a ∩ u).card (a \ u).card, card_inter_add_card_sdiff] at h
  rwa [add_assoc]

theorem lower (a u : Finset ℕ) :
    cost n k x t (a ∩ u) + cost n (k+a.card) x t (u \ a) ≤ cost n k x t u := by
  have := pos_gap n
  rw [partition a u]
  exact le_add_of_nonneg_right (by positivity)

theorem strict (hne : u.Nonempty) (h : ∀ j ∈ u, (y j : ℤ) - z < (x j : ℤ) - t) :
    cost n k y z u < cost n k x t u := by
  have hsum : (∑ j ∈ u, ((y j : ℤ) - z)) < ∑ j ∈ u, ((x j : ℤ) - t) :=
    Finset.sum_lt_sum_of_nonempty hne h
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  unfold cost
  rw [mul_comm z, mul_comm t]
  omega

end Cut

theorem low_mono (hx : Low n k s x t a) (hy : Low n k s y z b) (h : ∀ j ∈ s, (y j : ℤ) - z < (x j : ℤ) - t) : a ⊆ b := by
  by_contra hn
  have hdiff := Cut.strict (n := n) (k := k+b.card) (Finset.sdiff_nonempty.mpr hn)
    (fun j hj => h j (hx.1 (mem_sdiff.mp hj).1))
  have hleft := hx.2 (b ∩ a) (Finset.inter_subset_left.trans hy.1)
  have hright := hy.2 (b ∪ (a \ b)) (union_subset hy.1 (Finset.sdiff_subset.trans hx.1))
  rw [Cut.join Finset.disjoint_sdiff] at hright
  have hs := Cut.lower (n := n) (k := k) (x := x) (t := t) b a
  omega

theorem low_split (ha : a ⊆ s) : Low n k s x t a ↔ Low n k a (res a x) t a ∧ Low n (k+a.card) (s \ a) (res (s \ a) x) t ∅ := by
  constructor
  · intro h
    constructor
    · refine ⟨Finset.Subset.refl _, fun v hv => ?_⟩
      rw [Cut.restrict (Finset.Subset.refl a), Cut.restrict hv]
      exact h.2 v (hv.trans ha)
    · refine ⟨Finset.empty_subset _, fun v hv => ?_⟩
      have hjoin := h.2 (a ∪ v) (union_subset ha (hv.trans Finset.sdiff_subset))
      rw [Cut.join (Finset.disjoint_sdiff.mono_right hv)] at hjoin
      rw [Cut.empty, Cut.restrict hv]
      omega
  · rintro ⟨h₁, h₂⟩
    refine ⟨ha, fun v hv => ?_⟩
    have hl := h₁.2 (a ∩ v) Finset.inter_subset_left
    have hd : v \ a ⊆ s \ a := Finset.sdiff_subset_sdiff hv (Finset.Subset.refl _)
    have hr := h₂.2 _ hd
    rw [Cut.restrict (Finset.Subset.refl a), Cut.restrict Finset.inter_subset_left] at hl
    rw [Cut.empty, Cut.restrict hd] at hr
    have hs := Cut.lower (n := n) (k := k) (x := x) (t := t) a v
    omega

end OMV
end

/-! ## EventBase -/

noncomputable section
namespace OMV
open Finset
open scoped Classical

variable {n k r i j b : ℕ} {s u a : Finset ℕ} {x y : Pt} {t : ℤ}

theorem lv_mono {a b : ℕ} (n : ℕ) (h : a ≤ b) : lv n a ≤ lv n b :=
  Nat.div_le_div_right h

theorem ev_mem (n : ℕ) (x : Pt) (r i b : ℕ) (hb : b ≤ 1) : ev n x i b ∈ strip n x r i := by
  refine mem_image.mpr ⟨lv n (x i)+b, mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
  · exact le_trans (lv_mono n (Nat.sub_le _ _)) (Nat.le_add_right ..)
  · exact Nat.add_le_add (lv_mono n (Nat.le_add_right ..)) hb

theorem low_good (h : Low n k s x t a) (ht : -(P n + 2) ≤ t)
    (hz : t ≤ P n + 2) (r : ℕ) : Good n k s x r a :=
  ⟨h.1,t,ht,hz,fun v hv => le_trans (h.2 v hv)
    (le_add_of_nonneg_right (by unfold tol; positivity))⟩

theorem strip_next (n r i : ℕ) (h₁ : x i ≤ y i + 1) (h₂ : y i ≤ x i + 1) :
    strip n x r i ⊆ strip n y (r+1) i := by
  intro e he
  obtain ⟨l,hl,rfl⟩ := mem_image.mp he
  obtain ⟨lo,hi⟩ := mem_Icc.mp hl
  refine mem_image.mpr ⟨l, mem_Icc.mpr ⟨?_,?_⟩, rfl⟩
  · exact le_trans (lv_mono n (by omega)) lo
  · exact le_trans hi (Nat.add_le_add_right (lv_mono n (by omega)) 1)

theorem good_next (hs : Small n k s) (h : Close s x y) (hg : Good n k s x r u) :
    Good n k s y (r+1) u := by
  obtain ⟨hu,t,ht,hz,hc⟩ := hg
  have bound : ∀ v ⊆ s, ∀ z w : Pt, Close s z w →
      cost n k z t v ≤ cost n k w t v + n := by
    intro v hv z w hw
    have hh := Finset.sum_le_sum (s := v) (f := fun j => (z j : ℤ))
      (g := fun j => (w j : ℤ) + 1) (fun j hj => by have := hw j (hv hj); omega)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hh
    have := card_le_card hv
    unfold Small at hs
    unfold cost
    omega
  refine ⟨hu,t,ht,hz,?_⟩
  intro v hv
  have hu' := bound u hu y x (fun j hj => (h j hj).symm)
  have hv' := bound v hv x y h
  have htol : tol n (r+1) = tol n r + 2 * (n+1 : ℤ) := by
    unfold tol
    push_cast
    ring
  rw [htol]
  have := hc v hv
  omega

end OMV
end

/-! ## CapacityBase -/

/-! Uniform bounds on event strips and the order imposed by a good cut. -/
noncomputable section
namespace OMV
open Finset

variable {n k r i j : ℕ} {s u : Finset ℕ} {y : Pt}

namespace Capacity

/-- All errors from one cell, including rounding to whole periods, are
smaller than the offset of even a single slot. -/
theorem error_lt_pad (hr : r ≤ 3*n) :
    (P n + 3) * n + tol n r + (n : ℤ) * r + 6*n + 10 < pad n := by
  have hr' : (r : ℤ) ≤ 3*n := by omega
  have e := mul_le_mul_of_nonneg_left hr' (by positivity : (0 : ℤ) ≤ 3*n + 2)
  unfold P tol pad
  apply sub_pos.mp
  have id : 1000 * ((n : ℤ) + 1)^3 -
      ((20 * (n + 1 : ℤ) + 3) * n + 2 * (n + 1 : ℤ) * r + (n : ℤ) * r + 6*n + 10) =
      (1000 * (n : ℤ)^3 + 2971 * (n : ℤ)^2 + 2965 * n + 990) +
      ((3 * (n : ℤ) + 2) * (3*n) - (3 * (n : ℤ) + 2) * r) := by ring
  rw [id]
  exact add_pos_of_pos_of_nonneg (by positivity) (sub_nonneg.mpr e)

theorem pad_le_step (n : ℕ) : pad n ≤ step n := by
  unfold step
  have h : 0 < pad n := by unfold pad; positivity
  exact le_mul_of_one_le_left h.le (by omega)

theorem width (n : ℕ) : 6*(n : ℤ)+10 ≤ step n := by
  have h := error_lt_pad (n := n) (r := 0) (by omega)
  have p : 0 ≤ (P n + 3) * n := by unfold P; positivity
  simp only [tol, Nat.cast_zero, mul_zero] at h
  exact le_trans (by omega : 6*(n : ℤ)+10 ≤ pad n) (pad_le_step n)

private theorem tol_lt_step (hr : r ≤ 3*n) : tol n r < step n := by
  have h := error_lt_pad hr
  have p : 0 ≤ (P n + 3) * n := by unfold P; positivity
  have q : 0 ≤ (n : ℤ) * r := by positivity
  exact lt_of_lt_of_le (by omega : tol n r < pad n) (pad_le_step n)

theorem strip_card (hr : r ≤ 3*n) (y : Pt) (i : ℕ) :
    (strip n y r i).card ≤ 3 := by
  apply le_trans card_image_le
  rw [Nat.card_Icc]
  have hw := width n
  have hp : 0 < (step n).toNat := by omega
  have hlt : lv n (y i + r) < lv n (y i - r) + 2 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have lo := Nat.lt_mul_div_succ (y i - r) hp
    rw [Nat.mul_comm, Nat.add_mul] at lo
    rw [lv, Nat.add_mul]
    omega
  omega

end Capacity

theorem step_big (n : ℕ) : 3*(n : ℤ)+10 ≤ step n := by
  have := Capacity.width n
  omega

theorem events_card (n : ℕ) (s : Finset ℕ) (y : Pt) (r : ℕ) (hr : r ≤ 3*n) :
    (events n s y r).card ≤ 3*s.card := by
  calc
    _ ≤ ∑ i ∈ s, (strip n y r i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ s, 3 := sum_le_sum fun i _ => Capacity.strip_card hr y i
    _ = _ := by simp [mul_comm]

/-- Erasing one index on the left and inserting one on the right gives
the second difference 2·gap of the quadratic rank term. -/
theorem good_gap (hr : r ≤ 3*n) (hu : Good n k s y r u) (hi : i ∈ u)
    (hj : j ∈ s \ u) : (y i : ℤ) + 5 * step n < (y j : ℤ) := by
  obtain ⟨hus, t, _, _, hmin⟩ := hu
  obtain ⟨hjs, hju⟩ := mem_sdiff.mp hj
  have h₁ := hmin (u.erase i) ((erase_subset i u).trans hus)
  have h₂ := hmin (insert j u) (insert_subset hjs hus)
  unfold cost base gap at h₁ h₂
  rw [sum_insert hju, card_insert_of_notMem hju] at h₂
  rw [← add_sum_erase u (fun a => (y a : ℤ)) hi, ← card_erase_add_one hi] at h₁ h₂
  push_cast at h₁ h₂
  linarith only [h₁, h₂, Capacity.tol_lt_step hr, step_big n, (by positivity : (0 : ℤ) ≤ n)]

theorem strip_lt {e f : Ev} (hr : r ≤ 3*n)
    (hg : (y i : ℤ) + 5 * step n < (y j : ℤ))
    (he : e ∈ strip n y r i) (hf : f ∈ strip n y r j) : e < f := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp he
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hf
  have ha' := (mem_Icc.mp ha).2
  have hb' := (mem_Icc.mp hb).1
  have hw := Capacity.width n
  have hp : 0 < (step n).toNat := by omega
  have h : lv n (y i + r) + 2 ≤ lv n (y j - r) := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [lv, Nat.add_mul]
    have hm := Nat.div_mul_le_self (y i + r) (step n).toNat
    omega
  exact Prod.Lex.left _ _ (by omega : a < b)

end OMV
end

/-! ## Cuts -/

noncomputable section
namespace OMV
open Finset
open scoped Classical

variable {n k r i : ℕ} {s a u b : Finset ℕ} {x y : Pt} {t z : ℤ}

namespace Cut

theorem tol_small (hr : r ≤ 3*n) : tol n r < 2 * gap n := by
  have hnr : (r : ℤ) ≤ 3 * (n : ℤ) := by omega
  have hn : 0 ≤ (n : ℤ) := by omega
  have hpad : (r : ℤ) < pad n := by
    unfold pad
    linarith only [hnr, hn, pow_nonneg hn 2, pow_nonneg hn 3]
  have hmul := mul_lt_mul_of_pos_left hpad (show 0 < 2 * ((n : ℤ)+1) by omega)
  have hnonneg : 0 ≤ 2 * ((n : ℤ)+1) * (r : ℤ) := by positivity
  unfold tol gap step
  linarith only [hmul, hnonneg]

theorem decreasing (h : z ≤ t) :
    cost n k x t u ≤ cost n k x z u := by
  have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ (u.card : ℤ) by omega)
  unfold cost
  omega

/-- If U and A cross, the gain from replacing them by their intersection
and union is at least twice the gap, even at ordered distinct parameters. -/
theorem comparable {e f : ℤ} (hzt : z ≤ t)
    (hu : cost n k x z u ≤ cost n k x z (a ∩ u) + e)
    (ha : cost n k x t a ≤ cost n k x t (a ∪ (u \ a)) + f)
    (hef : e + f < 2 * gap n) : u ⊆ a ∨ a ⊆ u := by
  by_contra hn
  obtain ⟨h₁, h₂⟩ := not_or.mp hn
  have hd := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr h₁)
  have hc := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr h₂)
  have hg := pos_gap n
  have h₃ := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ (a \ u).card by omega)
    (show 0 ≤ 2 * gap n by omega)
  have h₄ := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ (u \ a).card by omega)
    (show 0 ≤ 2 * gap n * ((a \ u).card : ℤ) by positivity)
  simp only [mul_one] at h₃ h₄
  have hdec := decreasing (n := n) (k := k+a.card) (x := x) (u := u \ a) hzt
  rw [partition a u] at hu
  rw [join Finset.disjoint_sdiff] at ha
  omega

end Cut

theorem good_chain (hr : r ≤ 3*n) (hl : Low n k s x t a) (hg : Good n k s x r u) : u ⊆ a ∨ a ⊆ u := by
  obtain ⟨hus, z, _, _, hmin⟩ := hg
  rcases le_total z t with h | h
  · refine Cut.comparable (e := tol n r) (f := 0) (n := n) (k := k) (x := x) h
      (hmin _ (Finset.inter_subset_left.trans hl.1)) ?_ ?_
    · rw [add_zero]
      exact hl.2 _ (union_subset hl.1 (Finset.sdiff_subset.trans hus))
    · simpa using Cut.tol_small hr
  · apply Or.symm
    refine Cut.comparable (e := 0) (f := tol n r) (n := n) (k := k) (x := x) h ?_
      (hmin _ (union_subset hus (Finset.sdiff_subset.trans hl.1))) ?_
    · rw [add_zero]
      exact hl.2 _ (Finset.inter_subset_left.trans hus)
    · simpa using Cut.tol_small hr

namespace Cut

theorem mono (ha : Low n k s x t a) (hb : Low n k s x z b) (h : t < z) : a ⊆ b :=
  low_mono ha hb (fun _ _ => by omega)

theorem right (hu : a ⊆ u) (hs : u ⊆ s) :
    cost n k x t u =
      cost n k x t a + cost n (k+a.card) (res (s \ a) x) t (u \ a) := by
  have hd : u \ a ⊆ s \ a := Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _)
  rw [restrict hd]
  have h := join (n := n) (x := x) (k := k) (t := t)
    (show Disjoint a (u \ a) from Finset.disjoint_sdiff)
  rwa [Finset.union_sdiff_of_subset hu] at h

/-- Comparing with a larger set only gets easier as the parameter decreases. -/
theorem truncate {e : ℤ} (hu : u ⊆ a) (h : t ≤ z)
    (he : cost n k x z u ≤ cost n k x z a + e) :
    cost n k x t u ≤ cost n k x t a + e := by
  have hsub : (u.card : ℤ) ≤ a.card := Int.ofNat_le.mpr (card_le_card hu)
  have hmul := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hsub)
  unfold cost at he ⊢
  linarith only [hmul, he]

end Cut

theorem good_left_iff (hl : Low n k s x t a) (ht : -(P n+2) ≤ t) (hz : t ≤ P n+2) (hu : u ⊆ a) : Good n k s x r u ↔ Good n k a (res a x) r u := by
  constructor
  · rintro ⟨_, z, h₁, h₂, hmin⟩
    refine ⟨hu, z, h₁, h₂, fun v hv => ?_⟩
    rw [Cut.restrict hu, Cut.restrict hv]
    exact hmin v (hv.trans hl.1)
  · rintro ⟨_, z, h₁, h₂, hmin⟩
    refine ⟨hu.trans hl.1, ?_⟩
    rcases lt_or_ge z t with h | h
    · obtain ⟨b, hb⟩ := low_exists n k s x z
      have hb' := Cut.mono hb hl h
      have he := hmin b hb'
      rw [Cut.restrict hu, Cut.restrict hb'] at he
      refine ⟨z, h₁, h₂, fun v hv => ?_⟩
      exact he.trans (add_le_add (hb.2 v hv) le_rfl)
    · have he := hmin a (Finset.Subset.refl a)
      rw [Cut.restrict hu, Cut.restrict (Finset.Subset.refl a)] at he
      refine ⟨t, ht, hz, fun v hv => ?_⟩
      exact (Cut.truncate hu h he).trans (add_le_add (hl.2 v hv) le_rfl)

theorem good_right_iff (hl : Low n k s x t a) (ht : -(P n+2) ≤ t) (hz : t ≤ P n+2) (hu : a ⊆ u) : Good n k s x r u ↔ Good n (k+a.card) (s \ a) (res (s \ a) x) r (u \ a) := by
  constructor
  · rintro ⟨hus, z, h₁, h₂, hmin⟩
    have hd : u \ a ⊆ s \ a := Finset.sdiff_subset_sdiff hus (Finset.Subset.refl _)
    refine ⟨hd, z, h₁, h₂, fun v hv => ?_⟩
    have h := hmin (a ∪ v) (union_subset hl.1 (hv.trans Finset.sdiff_subset))
    rw [Cut.right hu hus, Cut.join (Finset.disjoint_sdiff.mono_right hv)] at h
    rw [Cut.restrict hv]
    omega
  · rintro ⟨hd, z, h₁, h₂, hmin⟩
    have hus := union_subset hl.1 (hd.trans Finset.sdiff_subset)
    rw [Finset.union_sdiff_of_subset hu] at hus
    refine ⟨hus, ?_⟩
    rcases lt_or_ge t z with h | h
    · obtain ⟨b, hb⟩ := low_exists n k s x z
      have hb' := Cut.mono hl hb h
      have he := hmin (b \ a) (Finset.sdiff_subset_sdiff hb.1 (Finset.Subset.refl _))
      refine ⟨z, h₁, h₂, fun v hv => ?_⟩
      have hm := hb.2 v hv
      rw [Cut.right hb' hb.1] at hm
      rw [Cut.right hu hus]
      omega
    · have he := hmin ∅ (Finset.empty_subset _)
      rw [Cut.empty, zero_add] at he
      have he' := (Cut.decreasing h).trans he
      refine ⟨t, ht, hz, fun v hv => ?_⟩
      have hm := hl.2 v hv
      rw [Cut.right hu hus]
      omega

namespace Cut

theorem left_min (hl : Low n k s x t a) (h : z < t) :
    Low n k s x z u ↔ Low n k a (res a x) z u := by
  constructor
  · intro hm
    have hu := mono hm hl h
    refine ⟨hu, fun v hv => ?_⟩
    rw [restrict hu, restrict hv]
    exact hm.2 v (hv.trans hl.1)
  · intro hm
    obtain ⟨b, hb⟩ := low_exists n k s x z
    have hab := mono hb hl h
    have he := hm.2 b hab
    rw [restrict hm.1, restrict hab] at he
    exact ⟨hm.1.trans hl.1, fun v hv => he.trans (hb.2 v hv)⟩

theorem right_min (hl : Low n k s x t a) (h : t < z) (hu : a ⊆ u) :
    Low n k s x z u ↔ Low n (k+a.card) (s \ a) (res (s \ a) x) z (u \ a) := by
  constructor
  · intro hm
    refine ⟨Finset.sdiff_subset_sdiff hm.1 (Finset.Subset.refl _), fun v hv => ?_⟩
    have he := hm.2 (a ∪ v) (union_subset hl.1 (hv.trans Finset.sdiff_subset))
    rw [right hu hm.1, join (Finset.disjoint_sdiff.mono_right hv)] at he
    rw [restrict hv]
    omega
  · intro hm
    have hus := union_subset hl.1 (hm.1.trans Finset.sdiff_subset)
    rw [Finset.union_sdiff_of_subset hu] at hus
    obtain ⟨b, hb⟩ := low_exists n k s x z
    have hab := mono hl hb h
    have he := hm.2 (b \ a) (Finset.sdiff_subset_sdiff hb.1 (Finset.Subset.refl _))
    refine ⟨hus, fun v hv => ?_⟩
    have hbv := hb.2 v hv
    rw [right hab hb.1] at hbv
    rw [right hu hus]
    omega

end Cut

theorem clip_left (hl : Low n k s x t a) (ht : -(P n) < t) (hz : t < P n) (hi : i ∈ a) : (below n k s x i ↔ below n k a (res a x) i) ∧ (above n k s x i ↔ above n k a (res a x) i) := by
  have hleft := ((low_split hl.1).mp hl).1
  constructor
  · constructor
    · rintro ⟨u, hu, him⟩
      exact ⟨u, (Cut.left_min hl ht).mp hu, him⟩
    · rintro ⟨u, hu, him⟩
      exact ⟨u, (Cut.left_min hl ht).mpr hu, him⟩
  · constructor
    · rintro ⟨u, hu, him⟩
      exact (him (Cut.mono hl hu hz hi)).elim
    · rintro ⟨u, hu, him⟩
      exact (him (Cut.mono hleft hu hz hi)).elim

theorem clip_right (hl : Low n k s x t a) (ht : -(P n) < t) (hz : t < P n) (hi : i ∈ s \ a) : (below n k s x i ↔ below n (k+a.card) (s \ a) (res (s \ a) x) i) ∧ (above n k s x i ↔ above n (k+a.card) (s \ a) (res (s \ a) x) i) := by
  have hright := ((low_split hl.1).mp hl).2
  have hnot := (mem_sdiff.mp hi).2
  constructor
  · constructor
    · rintro ⟨u, hu, him⟩
      exact (hnot (Cut.mono hu hl ht him)).elim
    · rintro ⟨u, hu, him⟩
      exact (Finset.notMem_empty i (Cut.mono hu hright ht him)).elim
  · constructor
    · rintro ⟨u, hu, him⟩
      have ha := Cut.mono hl hu hz
      exact ⟨u \ a, (Cut.right_min hl hz ha).mp hu,
        fun h => him (mem_sdiff.mp h).1⟩
    · rintro ⟨u, hu, him⟩
      refine ⟨a ∪ u, (Cut.right_min hl hz Finset.subset_union_left).mpr ?_, ?_⟩
      · rwa [Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right hu.1)]
      · exact fun h => (mem_union.mp h).elim hnot him

end OMV
end

/-! ## SplitField -/

/-! Restriction of the field along an exact separating cut. -/
noncomputable section
namespace OMV
open Finset
open scoped Classical

variable {n k r i b : ℕ} {s a u : Finset ℕ} {x : Pt} {t : ℤ}

namespace SplitField

private theorem count_res (hu : u ⊆ a) (hi : i ∈ a) :
    count n u (res a x) r (ev n (res a x) i b) = count n u x r (ev n x i b) := by
  have hev : ev n (res a x) i b = ev n x i b := by simp [ev, res, hi]
  have hall : events n u (res a x) r = events n u x r := by
    ext e
    simp only [events, mem_biUnion]
    constructor <;> rintro ⟨j, hj, he⟩ <;>
      exact ⟨j, hj, by simpa only [strip, res, ite_eq_left (hu hj)] using he⟩
  rw [count, count, hev, hall]

/-- Enlarging a cut by one slot removes at most three events. -/
private theorem budget_mono (hu : u ⊆ a) (hr : r ≤ 3*n) (s : Finset ℕ)
    (x : Pt) (k : ℕ) (e : Ev) :
    3*(k+u.card) + count n (s \ u) x r e ≤
    3*(k+a.card) + count n (s \ a) x r e := by
  have hsub : ((events n (s \ u) x r).filter (· < e)) ⊆
      (events n (a \ u) x r) ∪ ((events n (s \ a) x r).filter (· < e)) := by
    intro f hf
    obtain ⟨hm, hlt⟩ := mem_filter.mp hf
    obtain ⟨j, hj, hstrip⟩ := mem_biUnion.mp hm
    obtain ⟨hjs, hju⟩ := mem_sdiff.mp hj
    apply mem_union.mpr
    by_cases hja : j ∈ a
    · exact Or.inl (mem_biUnion.mpr ⟨j, mem_sdiff.mpr ⟨hja,hju⟩, hstrip⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_biUnion.mpr
        ⟨j, mem_sdiff.mpr ⟨hjs,hja⟩, hstrip⟩, hlt⟩)
  have hsize := (card_le_card hsub).trans (card_union_le _ _)
  have hc := events_card n (a \ u) x r hr
  have ha := card_sdiff_add_card_eq_card hu
  unfold count
  omega

/-- Every event preceding an event of the left block is also in that block. -/
private theorem count_left (ha : Good n k s x r a) (hi : i ∈ a)
    (hb : b ≤ 1) (hr : r ≤ 3*n) (u : Finset ℕ) :
    count n (s \ u) x r (ev n x i b) =
    count n (a \ u) (res a x) r (ev n (res a x) i b) := by
  rw [count_res sdiff_subset hi]
  unfold count
  apply congrArg Finset.card
  ext e
  simp only [mem_filter, events, mem_biUnion]
  constructor
  · rintro ⟨⟨j,hj,he⟩,hlt⟩
    obtain ⟨hjs,hju⟩ := mem_sdiff.mp hj
    have hja : j ∈ a := by
      by_contra hn
      have hgap := good_gap hr ha hi (mem_sdiff.mpr ⟨hjs,hn⟩)
      exact (not_lt_of_ge (strip_lt hr hgap (ev_mem n x r i b hb) he).le) hlt
    exact ⟨⟨j,mem_sdiff.mpr ⟨hja,hju⟩,he⟩,hlt⟩
  · rintro ⟨⟨j,hj,he⟩,hlt⟩
    obtain ⟨hja,hju⟩ := mem_sdiff.mp hj
    exact ⟨⟨j,mem_sdiff.mpr ⟨ha.1 hja,hju⟩,he⟩,hlt⟩

private theorem feas_left (hl : Low n k s x t a)
    (ht : -(P n+2) ≤ t) (hz : t ≤ P n+2) (hi : i ∈ a)
    (hb : b ≤ 1) (hr : r ≤ 3*n) :
    Feas n k s x i b r ↔ Feas n k a (res a x) i b r := by
  have ha := low_good hl ht hz r
  constructor
  · rintro ⟨u,hu,hnot,hbound⟩
    have hua := (good_chain hr hl hu).resolve_right (fun h => hnot (h hi))
    rw [count_left ha hi hb hr u] at hbound
    exact ⟨u,(good_left_iff hl ht hz hua).mp hu,hnot,hbound⟩
  · rintro ⟨u,hu,hnot,hbound⟩
    rw [← count_left ha hi hb hr u] at hbound
    exact ⟨u,(good_left_iff hl ht hz hu.1).mpr hu,hnot,hbound⟩

/-- Once the cut contains a, its full budget is exactly the translated one. -/
private theorem budget_right (hau : a ⊆ u) (hi : i ∈ s \ a) (n k r b : ℕ) (x : Pt) :
    3*(k+u.card) + count n (s \ u) x r (ev n x i b) =
    3*(k+a.card+(u \ a).card) +
      count n ((s \ a) \ (u \ a)) (res (s \ a) x) r (ev n (res (s \ a) x) i b) := by
  have hdiff : (s \ a) \ (u \ a) = s \ u := by
    ext j
    simp only [mem_sdiff]
    constructor
    · rintro ⟨⟨hjs,hja⟩,hn⟩
      exact ⟨hjs,fun hju => hn ⟨hju,hja⟩⟩
    · rintro ⟨hjs,hju⟩
      exact ⟨⟨hjs,fun hja => hju (hau hja)⟩,fun h => hju h.1⟩
  rw [count_res sdiff_subset hi, hdiff]
  have := card_sdiff_add_card_eq_card hau
  omega

private theorem feas_right (hl : Low n k s x t a)
    (ht : -(P n+2) ≤ t) (hz : t ≤ P n+2) (hi : i ∈ s \ a)
    (hr : r ≤ 3*n) :
    Feas n k s x i b r ↔ Feas n (k+a.card) (s \ a) (res (s \ a) x) i b r := by
  constructor
  · rintro ⟨u,hu,hnot,hbound⟩
    have hex : ∃ v, a ⊆ v ∧ Good n k s x r v ∧ i ∉ v ∧
        r ≤ 3*(k+v.card) + count n (s \ v) x r (ev n x i b) := by
      rcases good_chain hr hl hu with hua | hau
      · exact ⟨a,Subset.rfl,low_good hl ht hz r,(mem_sdiff.mp hi).2,
          hbound.trans (budget_mono hua hr s x k _)⟩
      · exact ⟨u,hau,hu,hnot,hbound⟩
    obtain ⟨v,hav,hv,hiv,hvbound⟩ := hex
    rw [budget_right hav hi] at hvbound
    exact ⟨v \ a,(good_right_iff hl ht hz hav).mp hv,
      fun h => hiv (mem_sdiff.mp h).1,hvbound⟩
  · rintro ⟨u,hu,hnot,hbound⟩
    have hdis : Disjoint a u := disjoint_left.mpr (fun _ hja hju => (mem_sdiff.mp (hu.1 hju)).2 hja)
    have hau : a ⊆ a ∪ u := subset_union_left
    refine ⟨a ∪ u, (good_right_iff hl ht hz hau).mpr ?_, ?_, ?_⟩
    · rwa [union_sdiff_cancel_left hdis]
    · exact fun h => (mem_union.mp h).elim (mem_sdiff.mp hi).2 hnot
    · rwa [budget_right hau hi, union_sdiff_cancel_left hdis]

private theorem pos_eq {k' : ℕ} {s' : Finset ℕ} {y : Pt}
    (h : ∀ r, r ≤ 3*n → (Feas n k s x i b r ↔ Feas n k' s' y i b r)) :
    pos n k s x i b = pos n k' s' y i b := by
  unfold pos
  refine sup_congr (filter_congr ?_) (fun _ _ => rfl)
  intro r hr
  exact h r (Nat.le_of_lt_succ (mem_range.mp hr))

end SplitField

open SplitField

theorem field_left (c : Color) (hl : Low n k s x t a)
    (ht : -(P n) < t) (hz : t < P n) (hi : i ∈ a) :
    field c n k s i x = field c n k a i (res a x) := by
  have heq : ∀ b, b ≤ 1 → pos n k s x i b = pos n k a (res a x) i b :=
    fun _ hb => pos_eq fun _ hr => feas_left hl (by omega) (by omega) hi hb hr
  obtain ⟨h₀,h₁⟩ := clip_left hl ht hz hi
  simp only [field, h₀, h₁, heq 0 (by decide), heq 1 le_rfl]

theorem field_right (c : Color) (hl : Low n k s x t a)
    (ht : -(P n) < t) (hz : t < P n) (hi : i ∈ s \ a) :
    field c n k s i x = field c n (k+a.card) (s \ a) i (res (s \ a) x) := by
  have heq : ∀ b, pos n k s x i b = pos n (k+a.card) (s \ a) (res (s \ a) x) i b :=
    fun _ => pos_eq fun _ hr => feas_right hl (by omega) (by omega) hi hr
  obtain ⟨h₀,h₁⟩ := clip_right hl ht hz hi
  simp only [field, h₀, h₁, heq]

end OMV
end

/-! ## Product -/

/-!
# Multiplication of local path weights

Permuting the axes into two blocks costs one sign for the rows and one
for the columns. We track the two signs separately at every recursive
step, so no explicit enumeration or quotient of permutations is needed.
-/

noncomputable section
namespace OMV
open Finset

namespace Product

/-- Sign of stably moving the members of A before the members of B. -/
private def sh (A B : Finset ℕ) : ℤ := ∏ i ∈ A, sgn B i

private lemma sgn_prod (D : Finset ℕ) (j : ℕ) :
    sgn D j = ∏ i ∈ D, if i < j then (-1 : ℤ) else 1 := by
  rw [sgn, ← prod_const, prod_filter]

private lemma sgn_sq (D : Finset ℕ) (j : ℕ) : sgn D j * sgn D j = 1 := by
  rw [sgn, ← mul_pow]
  simp

private lemma sh_sq (A B : Finset ℕ) : sh A B * sh A B = 1 := by
  unfold sh
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i _ => sgn_sq B i

private lemma sgn_union {A B : Finset ℕ} (hd : Disjoint A B) (j : ℕ) :
    sgn (A ∪ B) j = sgn A j * sgn B j := by
  simp only [sgn_prod, prod_union hd]

private lemma sh_step_left {A B : Finset ℕ} (hd : Disjoint A B)
    {j : ℕ} (hj : j ∈ A) :
    sh A B * sgn (A ∪ B) j = sgn A j * sh (A.erase j) B := by
  have hh : sh A B = sgn B j * sh (A.erase j) B :=
    (mul_prod_erase A (sgn B) hj).symm
  rw [hh, sgn_union hd]
  calc
    _ = (sgn B j * sgn B j) * (sgn A j * sh (A.erase j) B) := by ring
    _ = _ := by rw [sgn_sq, one_mul]

private lemma sgn_step_right {B : Finset ℕ} {j i : ℕ}
    (hj : j ∈ B) (hne : i ≠ j) :
    sgn B i * (if i < j then (-1 : ℤ) else 1) = -1 * sgn (B.erase j) i := by
  rw [sgn_prod, ← mul_prod_erase B (fun a => if a < i then (-1 : ℤ) else 1) hj,
    sgn_prod]
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

private lemma sh_step_right {A B : Finset ℕ} (hd : Disjoint A B)
    {j : ℕ} (hj : j ∈ B) :
    sh A B * sgn (A ∪ B) j =
      (-1 : ℤ)^A.card * sgn B j * sh A (B.erase j) := by
  have hh : sh A B * sgn A j = (-1 : ℤ)^A.card * sh A (B.erase j) := by
    unfold sh
    rw [sgn_prod A j, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro i hi
    exact sgn_step_right hj (fun e => disjoint_left.mp hd hi (e ▸ hj))
  rw [sgn_union hd, ← mul_assoc, hh]
  ring

private def part (t : Finset ℕ) (l : List ℕ) : List ℕ :=
  l.filter fun i => decide (i ∈ t)

private lemma part_pos {i : ℕ} {t : Finset ℕ} (hi : i ∈ t) (l : List ℕ) :
    part t (i :: l) = i :: part t l := by
  simp [part, hi]

private lemma part_neg {i : ℕ} {t : Finset ℕ} (hi : i ∉ t) (l : List ℕ) :
    part t (i :: l) = part t l := by
  simp [part, hi]

private lemma part_sort {t s : Finset ℕ} (ht : t ⊆ s) :
    part t (s.sort (· ≤ ·)) = t.sort (· ≤ ·) := by
  apply List.Pairwise.eq_of_mem_iff
    (List.Pairwise.filter _ (sortedLT_sort s).pairwise) (sortedLT_sort t).pairwise
  intro i
  simp only [List.mem_filter, mem_sort, decide_eq_true_eq]
  exact and_iff_right_of_imp (@ht i)

private def row (t : Finset ℕ) : List ℕ → ℤ
  | [] => 1
  | i :: l => if i ∈ t then row t l else (-1 : ℤ)^(part t l).length * row t l

private lemma sh_first_left {i : ℕ} {A B : Finset ℕ}
    (ha : i ∉ A) (hb : ∀ j ∈ B, i < j) :
    sh (insert i A) B = sh A B := by
  have h : sgn B i = 1 := by
    rw [sgn_prod]
    exact prod_eq_one fun j hj => ite_eq_right (not_lt.mpr (hb j hj).le)
  simp [sh, prod_insert ha, h]

private lemma sh_first_right {i : ℕ} {A B : Finset ℕ}
    (ha : ∀ j ∈ A, i < j) (hb : i ∉ B) :
    sh A (insert i B) = (-1 : ℤ)^A.card * sh A B := by
  unfold sh
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro j hj
  simp only [sgn_prod, prod_insert hb, ite_eq_left (ha j hj)]

private lemma row_eq_sh {t u : Finset ℕ} (hd : Disjoint t u) (l : List ℕ)
    (hs : l.Pairwise (· < ·)) (hl : ∀ i ∈ l, i ∈ t ∪ u) :
    row t l = sh (part t l).toFinset (part u l).toFinset := by
  induction l with
  | nil => simp [row, part, sh]
  | cons i l ih =>
    obtain ⟨hle, htail⟩ := List.pairwise_cons.mp hs
    have hq (v : Finset ℕ) : ∀ j ∈ (part v l).toFinset, i < j :=
      fun j hj => hle j (List.mem_filter.mp (List.mem_toFinset.mp hj)).1
    have hn (v : Finset ℕ) : i ∉ (part v l).toFinset :=
      fun h => lt_irrefl i (hq v i h)
    have ht := ih htail (fun j hj => hl j (List.mem_cons_of_mem i hj))
    rcases mem_union.mp (hl i (List.mem_cons_self ..)) with hi | hi
    · rw [row, ite_eq_left hi, part_pos hi, part_neg (disjoint_left.mp hd hi),
        List.toFinset_cons, sh_first_left (hn t) (hq u), ht]
    · have hx := disjoint_right.mp hd hi
      have hc : (part t l).toFinset.card = (part t l).length :=
        List.toFinset_card_of_nodup (List.Nodup.filter _ htail.nodup)
      rw [row, ite_eq_right hx, part_neg hx, part_pos hi, List.toFinset_cons,
        sh_first_right (hq t) (hn u), hc, ht]

private lemma restrict_bump {v : Finset ℕ} {j : ℕ} (hj : j ∈ v) (y : Pt) :
    res v (bump y j) = bump (res v y) j := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [res, bump, hj]
  · simp [res, bump, hi]

private lemma restrict_skip {v : Finset ℕ} {j : ℕ} (hj : j ∉ v) (y : Pt) :
    res v (bump y j) = res v y := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [res, hj]
  · simp [res, bump, hi]

private lemma near_step {x y : Pt} {s : Finset ℕ} (hy : Near s x y)
    {j : ℕ} (hj : y j = x j) : Near s x (bump y j) := by
  intro i hi
  by_cases h : i = j
  · subst i
    simp [bump, hj]
  · simpa [bump, h] using hy i hi

private lemma fixed_step {x y : Pt} {D : Finset ℕ}
    (hy : ∀ i ∈ D, y i = x i) (j : ℕ) :
    ∀ i ∈ D.erase j, bump y j i = x i := by
  intro i hi
  obtain ⟨hne, hm⟩ := mem_erase.mp hi
  simp [bump, hne, hy i hm]

/-- A step in the wrong block has zero increment. In the right block
the increment agrees with that of the restricted field. -/
private lemma step {s D t A : Finset ℕ} {x y : Pt} {f g : FieldFn}
    {i : ℕ} (l : List ℕ) (hAD : A ⊆ D) (hat : A ⊆ t)
    (hout : ∀ j ∈ D, j ∉ A → j ∉ t)
    (hy : Near s x y) (hf : ∀ j ∈ D, y j = x j)
    (hg : ∀ z, Near s x z → f i z = g i (res t z)) :
    w f (i :: l) D y =
      ∑ j ∈ A, sgn D j * (g i (bump (res t y) j) - g i (res t y)) *
        w f l (D.erase j) (bump y j) := by
  rw [w]
  symm
  refine sum_subset_zero_on_sdiff hAD ?_ ?_
  · intro j hj
    obtain ⟨hjD, hjA⟩ := mem_sdiff.mp hj
    rw [hg _ (near_step hy (hf j hjD)), hg y hy, restrict_skip (hout j hjD hjA)]
    simp
  · intro j hj
    rw [hg _ (near_step hy (hf j (hAD hj))), hg y hy, restrict_bump (hat hj)]

/-- The remaining axes are A ∪ B, each still fixed at its original value.
Only the size of A is needed to compensate for rows from the second block. -/
private lemma split {s t u : Finset ℕ} (hd : Disjoint t u)
    {x : Pt} {f g h : FieldFn}
    (hg : ∀ i ∈ t, ∀ z, Near s x z → f i z = g i (res t z))
    (hh : ∀ i ∈ u, ∀ z, Near s x z → f i z = h i (res u z))
    (l : List ℕ) (A B : Finset ℕ) (y : Pt)
    (hl : ∀ i ∈ l, i ∈ t ∪ u)
    (ha : A ⊆ t) (hb : B ⊆ u) (hc : A.card = (part t l).length)
    (hy : Near s x y) (hf : ∀ j ∈ A ∪ B, y j = x j) :
    sh A B * w f l (A ∪ B) y =
      row t l * w g (part t l) A (res t y) * w h (part u l) B (res u y) := by
  induction l generalizing A B y with
  | nil =>
    have hA : A = ∅ := card_eq_zero.mp (by simpa [part] using hc)
    simp [hA, sh, row, part, w]
  | cons i l ih =>
    have d : Disjoint A B :=
      disjoint_left.mpr fun _ hj hk => disjoint_left.mp hd (ha hj) (hb hk)
    have htail : ∀ j ∈ l, j ∈ t ∪ u :=
      fun j hj => hl j (List.mem_cons_of_mem i hj)
    rcases mem_union.mp (hl i (List.mem_cons_self ..)) with hi | hi
    · have hiu := disjoint_left.mp hd hi
      have hout : ∀ j ∈ A ∪ B, j ∉ A → j ∉ t :=
        fun _ hj hn => disjoint_right.mp hd (hb ((mem_union.mp hj).resolve_left hn))
      rw [part_pos hi, List.length_cons] at hc
      rw [step l subset_union_left ha hout hy hf (hg i hi), row, ite_eq_left hi,
        part_pos hi, part_neg hiu, w, mul_sum, mul_sum, sum_mul]
      refine sum_congr rfl ?_
      intro j hj
      have hjd : j ∈ A ∪ B := mem_union.mpr (.inl hj)
      have hju := disjoint_left.mp hd (ha hj)
      have he : (A ∪ B).erase j = A.erase j ∪ B := by
        rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp d hj)]
      have hf' := fixed_step hf j
      rw [he] at hf'
      have hc' : (A.erase j).card = (part t l).length :=
        Nat.succ.inj ((card_erase_add_one hj).trans hc)
      have hp := ih (A.erase j) B (bump y j) htail ((erase_subset j A).trans ha) hb
        hc' (near_step hy (hf j hjd)) hf'
      rw [restrict_bump (ha hj), restrict_skip hju] at hp
      rw [he]
      calc
        _ = (sh A B * sgn (A ∪ B) j) * (g i (bump (res t y) j) - g i (res t y)) *
            w f l (A.erase j ∪ B) (bump y j) := by ac_rfl
        _ = sgn A j * (g i (bump (res t y) j) - g i (res t y)) *
            (sh (A.erase j) B * w f l (A.erase j ∪ B) (bump y j)) := by
          rw [sh_step_left d hj]
          ac_rfl
        _ = _ := by rw [hp]; ac_rfl
    · have hit := disjoint_right.mp hd hi
      have hout : ∀ j ∈ A ∪ B, j ∉ B → j ∉ u :=
        fun _ hj hn => disjoint_left.mp hd (ha ((mem_union.mp hj).resolve_right hn))
      rw [part_neg hit] at hc
      rw [step l subset_union_right hb hout hy hf (hh i hi), row, ite_eq_right hit,
        part_neg hit, part_pos hi, w, mul_sum, mul_sum]
      refine sum_congr rfl ?_
      intro j hj
      have hjd : j ∈ A ∪ B := mem_union.mpr (.inr hj)
      have hjt := disjoint_right.mp hd (hb hj)
      have he : (A ∪ B).erase j = A ∪ B.erase j := by
        rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.mp d hj)]
      have hf' := fixed_step hf j
      rw [he] at hf'
      have hp := ih A (B.erase j) (bump y j) htail ha ((erase_subset j B).trans hb)
        hc (near_step hy (hf j hjd)) hf'
      rw [restrict_skip hjt, restrict_bump (hb hj)] at hp
      rw [he]
      calc
        _ = (sh A B * sgn (A ∪ B) j) * (h i (bump (res u y) j) - h i (res u y)) *
            w f l (A ∪ B.erase j) (bump y j) := by ac_rfl
        _ = (-1 : ℤ)^A.card * sgn B j * (h i (bump (res u y) j) - h i (res u y)) *
            (sh A (B.erase j) * w f l (A ∪ B.erase j) (bump y j)) := by
          rw [sh_step_right d hj]
          ac_rfl
        _ = _ := by rw [hp, hc]; ac_rfl

end Product

open Product

/-- A local product of two fields has exactly the product of their weights.
The two restrictions need only agree on the closed unit cell at x. -/
theorem weight_product (s t : Finset ℕ) (ht : t ⊆ s) (x : Pt) (f g h : FieldFn)
    (hg : ∀ i ∈ t, ∀ y, Near s x y → f i y = g i (res t y))
    (hh : ∀ i ∈ s \ t, ∀ y, Near s x y → f i y = h i (res (s \ t) y)) :
    weight f s x = weight g t (res t x) * weight h (s \ t) (res (s \ t) x) := by
  have hd : Disjoint t (s \ t) := disjoint_right.mpr fun _ hi => (mem_sdiff.mp hi).2
  have hu : s \ t ⊆ s := fun _ hi => (mem_sdiff.mp hi).1
  have hl : ∀ i ∈ s.sort (· ≤ ·), i ∈ t ∪ (s \ t) := by
    rw [union_sdiff_of_subset ht]
    exact fun _ hi => (mem_sort _).mp hi
  have hc : t.card = (part t (s.sort (· ≤ ·))).length := by
    rw [part_sort ht, length_sort]
  have hp := Product.split hd hg hh _ t (s \ t) x hl (Subset.refl _) (Subset.refl _) hc
    (fun _ _ => ⟨le_rfl, Nat.le_succ _⟩) (fun _ _ => rfl)
  rw [row_eq_sh hd _ (sortedLT_sort s).pairwise hl, part_sort ht, part_sort hu,
    sort_toFinset, sort_toFinset, union_sdiff_of_subset ht] at hp
  unfold weight
  have hsq := sh_sq t (s \ t)
  calc
    _ = sh t (s \ t) * (sh t (s \ t) * w f (s.sort (· ≤ ·)) s x) := by
      rw [← mul_assoc, hsq, one_mul]
    _ = _ := by rw [hp, ← mul_assoc, ← mul_assoc, hsq, one_mul]

end OMV
end

/-! ## Levels -/

/-! A stable cut across a unit lattice cell, or one of the three unsplit cases. -/
noncomputable section
namespace OMV
open Finset

variable {n k i : ℕ} {s a b : Finset ℕ} {x y : Pt} {t z : ℤ}

private theorem low_at_larger (ha : Low n k s x t s) (ht : t < z) :
    Low n k s x z s := by
  obtain ⟨u, hu⟩ := low_exists n k s x z
  have hsub : s ⊆ u := low_mono ha hu (fun j _ => by omega)
  rwa [Subset.antisymm hu.1 hsub] at hu

private theorem low_at_smaller (ha : Low n k s x z ∅) (ht : t < z) :
    Low n k s x t ∅ := by
  obtain ⟨u, hu⟩ := low_exists n k s x t
  have hsub : u ⊆ ∅ := low_mono hu ha (fun j _ => by omega)
  rwa [Subset.antisymm hsub (empty_subset _)] at hu

theorem both_iff : Both n k s x a ↔ Low n k s x (-5) a ∧ Low n k s x 5 a := by
  constructor
  · rintro ⟨ha, hl, hr⟩
    exact ⟨(low_split ha).mpr ⟨hl, low_at_smaller hr (by decide)⟩,
           (low_split ha).mpr ⟨low_at_larger hl (by decide), hr⟩⟩
  · rintro ⟨hl, hr⟩
    exact ⟨hl.1, ((low_split hl.1).mp hl).1, ((low_split hr.1).mp hr).2⟩

private theorem low_in_cell (h : Low n k s x t a) (h' : Low n k s x z a)
    {p : ℤ} (hl : t + 1 < p) (hr : p < z) (hy : Near s x y) :
    Low n k s y p a := by
  obtain ⟨u, hu⟩ := low_exists n k s y p
  have ha : a ⊆ u := by
    apply low_mono h hu
    intro j hj
    have := hy j hj
    omega
  have hb : u ⊆ a := by
    apply low_mono hu h'
    intro j hj
    have := hy j hj
    omega
  rwa [Subset.antisymm hb ha] at hu

theorem both_splits (h : Both n k s x a) : Splits n k s x a := by
  obtain ⟨hl, hr⟩ := both_iff.mp h
  exact ⟨h.1, 0, by unfold P; omega, by unfold P; omega,
    fun _ hy => low_in_cell hl hr (by decide) (by decide) hy⟩

theorem both_unique (h : Both n k s x a) (h' : Both n k s x b) : a = b := by
  obtain ⟨ha, ha'⟩ := both_iff.mp h
  obtain ⟨hb, hb'⟩ := both_iff.mp h'
  exact Subset.antisymm (low_mono ha hb' fun _ _ => by omega)
    (low_mono hb ha' fun _ _ => by omega)

theorem red_no_above (h : Red n k s x) (hi : i ∈ s) (hy : Near s x y) :
    ¬above n k s y i := by
  rintro ⟨u, hu, hn⟩
  apply hn
  refine low_mono h hu ?_ hi
  intro j hj
  have := hy j hj
  unfold P
  omega

theorem blue_no_below (h : Blue n k s x) (_hi : i ∈ s) (hy : Near s x y) :
    ¬below n k s y i := by
  rintro ⟨u, hu, hm⟩
  apply notMem_empty i
  refine low_mono hu h ?_ hm
  intro j hj
  have := hy j hj
  unfold P
  omega

theorem visible_of_clip
    (h : ∀ i ∈ s, ∃ y, Near s x y ∧ ¬below n k s y i)
    (h' : ∀ i ∈ s, ∃ y, Near s x y ∧ ¬above n k s y i) :
    Visible n k s x := by
  constructor
  · obtain ⟨u, hu⟩ := low_exists n k s x (-(P n+2))
    have hsub : u ⊆ ∅ := by
      intro i hi
      obtain ⟨y, hy, hn⟩ := h i (hu.1 hi)
      obtain ⟨v, hv⟩ := low_exists n k s y (-(P n))
      exfalso
      refine hn ⟨v, hv, low_mono hu hv ?_ hi⟩
      intro j hj
      have := hy j hj
      omega
    rwa [Subset.antisymm hsub (empty_subset _)] at hu
  · obtain ⟨u, hu⟩ := low_exists n k s x (P n+2)
    have hsub : s ⊆ u := by
      intro i hi
      obtain ⟨y, hy, hn⟩ := h' i hi
      obtain ⟨v, hv⟩ := low_exists n k s y (P n)
      have hm : i ∈ v := by
        by_contra hnot
        exact hn ⟨v, hv, hnot⟩
      refine low_mono hv hu ?_ hm
      intro j hj
      have := hy j hj
      omega
    rwa [Subset.antisymm hu.1 hsub] at hu

/- With a spacing of three, equality of two successive minimizers forces
   the intermediate threshold two steps from the left to work throughout
   the cell. Otherwise each step costs at least one new coordinate. -/
private theorem stable_window (hs : Small n k s) (x : Pt) (c : ℤ) :
    ∃ t : ℤ, c + 2 ≤ t ∧ t ≤ c + 3 * (n+1 : ℤ) ∧
      ∃ a : Finset ℕ, a ⊆ s ∧ ∀ y, Near s x y → Low n k s y t a := by
  by_contra hn
  have grow : ∀ r : ℕ, r ≤ n+1 → ∀ u, Low n k s x (c + 3 * (r : ℤ)) u → r ≤ u.card := by
    intro r
    induction r with
    | zero => exact fun _ _ _ => Nat.zero_le _
    | succ r ih =>
      intro hr u hu
      obtain ⟨v, hv⟩ := low_exists n k s x (c + 3 * (r : ℤ))
      have hsub : v ⊆ u := low_mono hv hu (fun _ _ => by omega)
      have hne : v ≠ u := by
        intro he
        rw [← he] at hu
        refine hn ⟨c + 3 * (r : ℤ) + 2, by omega, by omega, v, hv.1, ?_⟩
        intro y hy
        exact low_in_cell hv hu (by omega) (by omega) hy
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega) v hv) hlt)
  obtain ⟨u, hu⟩ := low_exists n k s x (c + 3 * ((n+1 : ℕ) : ℤ))
  have hbound := (grow (n+1) le_rfl u hu).trans (card_le_card hu.1)
  unfold Small at hs
  omega

theorem split_or_mixed (hs : Small n k s) :
    Red n k s x ∨ Blue n k s x ∨ Mixed n k s x ∨
      ∃ a : Finset ℕ, a.Nonempty ∧ a ≠ s ∧ Splits n k s x a := by
  have hx : Near s x x := fun _ _ => ⟨le_rfl, Nat.le_succ _⟩
  obtain ⟨l, hl, hl', a, ha, left⟩ := stable_window hs x (-P n + 1)
  have hlow : -P n + 3 ≤ l := by omega
  have hneg : l < -5 := by unfold P at hl'; omega
  by_cases has : a = s
  · rw [has] at left
    exact Or.inl (low_at_larger (left x hx) hneg)
  by_cases hae : a = ∅
  case neg =>
    exact Or.inr (Or.inr (Or.inr ⟨a, nonempty_iff_ne_empty.mpr hae, has,
      ha, l, hlow, by unfold P; omega, left⟩))
  rw [hae] at left
  obtain ⟨r, hr, hr', b, hb, right⟩ := stable_window hs x 6
  have hhigh : r ≤ P n - 3 := by unfold P; omega
  have hpos : 5 < r := by omega
  by_cases hbe : b = ∅
  · rw [hbe] at right
    exact Or.inr (Or.inl (low_at_smaller (right x hx) hpos))
  by_cases hbs : b = s
  case neg =>
    exact Or.inr (Or.inr (Or.inr ⟨b, nonempty_iff_ne_empty.mpr hbe, hbs,
      hb, r, by unfold P; omega, hhigh, right⟩))
  rw [hbs] at right
  refine Or.inr (Or.inr (Or.inl ?_))
  intro i hi y hy
  constructor
  · rintro ⟨u, hu, hu'⟩
    exact notMem_empty i (low_mono hu (left y hy) (fun _ _ => by omega) hu')
  · rintro ⟨u, hu, hu'⟩
    exact hu' (low_mono (right y hy) hu (fun _ _ => by omega) hi)

end OMV
end

/-! ## Recombine -/

noncomputable section
namespace OMV
open Finset

variable {n k : ℕ} {s a b d : Finset ℕ} {x : Pt} {t : ℤ}

theorem both_red (h : Red n k s x) : Both n k s x s := by
  obtain ⟨u, hu⟩ := low_exists n k s x 5
  have hs := Cut.mono (show Low n k s x (-5) s from h) hu (by decide)
  rw [Finset.Subset.antisymm hu.1 hs] at hu
  exact both_iff.mpr ⟨h, hu⟩

theorem both_blue (h : Blue n k s x) : Both n k s x ∅ := by
  obtain ⟨u, hu⟩ := low_exists n k s x (-5)
  have hs := Cut.mono hu (show Low n k s x 5 ∅ from h) (by decide)
  rw [Finset.Subset.antisymm hs (Finset.empty_subset _)] at hu
  exact both_iff.mpr ⟨hu, h⟩

/-- Local minima glue whenever the partition defect of their union vanishes. -/
private theorem join_low (ha : a ⊆ s) (hb : Low n k a (res a x) t b)
    (hd : Low n (k+a.card) (s \ a) (res (s \ a) x) t d)
    (hzero : b = a ∨ d = ∅) : Low n k s x t (b ∪ d) := by
  refine ⟨union_subset (hb.1.trans ha) (hd.1.trans Finset.sdiff_subset), fun v hv => ?_⟩
  have hi : a ∩ v ⊆ a := Finset.inter_subset_left
  have hm : v \ a ⊆ s \ a := Finset.sdiff_subset_sdiff hv (Finset.Subset.refl _)
  have hl := hb.2 _ hi
  have hr := hd.2 _ hm
  rw [Cut.restrict hb.1, Cut.restrict hi] at hl
  rw [Cut.restrict hd.1, Cut.restrict hm] at hr
  have eq : cost n k x t (b ∪ d) = cost n k x t b + cost n (k+a.card) x t d := by
    rcases hzero with he | he
    · rw [he, Cut.join (Finset.disjoint_sdiff.mono_right hd.1)]
    · rw [he, union_empty, Cut.empty, add_zero]
  rw [eq]
  exact (add_le_add hl hr).trans (Cut.lower a v)

/-- At any split threshold below 5 the left witness is full. At any
threshold above -5 the right witness is empty. These open ranges cover
all thresholds, including the two endpoints. -/
theorem both_union (ha : Splits n k s x a)
    (hb : Both n k a (res a x) b)
    (hd : Both n (k+a.card) (s \ a) (res (s \ a) x) d) :
    Both n k s x (b ∪ d) := by
  obtain ⟨has, z, _, _, hcell⟩ := ha
  have hx := hcell x (fun _ _ => ⟨le_rfl, Nat.le_succ _⟩)
  obtain ⟨hl, hr⟩ := (low_split has).mp hx
  obtain ⟨hb₁, hb₂⟩ := both_iff.mp hb
  obtain ⟨hd₁, hd₂⟩ := both_iff.mp hd
  have hzero : b = a ∨ d = ∅ := by
    rcases lt_or_ge z 5 with hz | hz
    · exact Or.inl (Finset.Subset.antisymm hb₁.1 (Cut.mono hl hb₂ hz))
    · exact Or.inr (Finset.Subset.antisymm (Cut.mono hd₁ hr (by omega))
        (Finset.empty_subset _))
  exact both_iff.mpr ⟨join_low has hb₁ hd₁ hzero, join_low has hb₂ hd₂ hzero⟩

theorem both_join (ha : Splits n k s x a)
    (hb : Both n k a (res a x) b)
    (hd : Both n (k+a.card) (s \ a) (res (s \ a) x) d) :
    ∃ u, Both n k s x u :=
  ⟨b ∪ d, both_union ha hb hd⟩

end OMV
end

/-! ## Capacity -/

/-!
# Strict capacity of a visible residual block

If every strip contained three events, its coordinate would lie within
the strip radius of a multiple of the period. The cost bounds force the
sum strictly between consecutive multiples, even after these errors.
-/

noncomputable section
namespace OMV
open Finset

variable {n k r i : ℕ} {s u v : Finset ℕ} {x y : Pt}

namespace Capacity

private lemma strip_round (h : 3 ≤ (strip n y r i).card) :
    (y i : ℤ) - r ≤ (lv n (y i + r) : ℤ) * step n ∧
      (lv n (y i + r) : ℤ) * step n ≤ (y i : ℤ) + r := by
  have hw := width n
  have hp : 0 < (step n).toNat := by omega
  have hc : 3 ≤ (Icc (lv n (y i - r)) (lv n (y i + r) + 1)).card :=
    h.trans card_image_le
  rw [Nat.card_Icc] at hc
  have hs : lv n (y i - r) + 1 ≤ lv n (y i + r) := by omega
  have hlo : y i - r ≤ lv n (y i + r) * (step n).toNat := by
    rw [Nat.mul_comm]
    exact le_trans (Nat.lt_mul_div_succ (y i - r) hp).le (Nat.mul_le_mul_left _ hs)
  have hhi : lv n (y i + r) * (step n).toNat ≤ y i + r :=
    Nat.div_mul_le_self _ _
  rw [← Int.toNat_of_nonneg (by omega : 0 ≤ step n), ← Int.natCast_mul]
  omega

private lemma sum_round (h : ∀ i ∈ v, 3 ≤ (strip n y r i).card) :
    ∃ q : ℤ, (∑ i ∈ v, (y i : ℤ)) - (v.card : ℤ)*r ≤ q*step n ∧
      q*step n ≤ (∑ i ∈ v, (y i : ℤ)) + (v.card : ℤ)*r := by
  refine ⟨∑ i ∈ v, (lv n (y i + r) : ℤ), ?_, ?_⟩
  · rw [sum_mul]
    have hlo := sum_le_sum (s := v) (fun i hi => (strip_round (h i hi)).1)
    simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul] using hlo
  · rw [sum_mul]
    have hhi := sum_le_sum (s := v) (fun i hi => (strip_round (h i hi)).2)
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul] using hhi

private lemma cost_sdiff (hu : u ⊆ s) (n k : ℕ) (y : Pt) (t : ℤ) :
    cost n k y t s = cost n k y t u + cost n (k+u.card) y t (s \ u) := by
  have hj := Cut.join (n := n) (k := k) (x := y) (t := t)
    (show Disjoint u (s \ u) from disjoint_sdiff)
  rwa [union_sdiff_of_subset hu] at hj

/-- Comparing the two cuts directly, rather than estimating their
individual sums, leaves just one copy of the threshold error. -/
private lemma sum_window (hx : Visible n k s x) (hy : Near s x y)
    (hu : Good n k s y r u) :
    base n (k+u.card) (s \ u).card - ((P n+3)*(s \ u).card + tol n r) ≤
      (∑ i ∈ s \ u, (y i : ℤ)) ∧
    (∑ i ∈ s \ u, (y i : ℤ)) ≤
      base n (k+u.card) (s \ u).card + ((P n+3)*(s \ u).card + tol n r) := by
  obtain ⟨hus,t,ht,_,hmin⟩ := hu
  constructor
  · have hl := hmin s (Subset.refl _)
    rw [cost_sdiff hus] at hl
    have hc : -tol n r ≤ cost n (k+u.card) y t (s \ u) := by omega
    have hd : (0 : ℤ) ≤ (s \ u).card := by positivity
    have hmul := mul_le_mul_of_nonneg_right ht hd
    unfold cost at hc
    linarith only [hc, hd, hmul]
  · have hh := hx.2.2 u hus
    rw [cost_sdiff hus] at hh
    have hc : cost n (k+u.card) x (P n+2) (s \ u) ≤ 0 := by omega
    have hnear : (∑ i ∈ s \ u, (y i : ℤ)) ≤ ∑ i ∈ s \ u, ((x i : ℤ) + 1) := by
      refine sum_le_sum ?_
      intro i hi
      have := (hy i (mem_sdiff.mp hi).1).2
      omega
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hnear
    have htol : 0 ≤ tol n r := by unfold tol; positivity
    unfold cost at hc
    linarith only [hc, hnear, htol]

private lemma no_period {d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (hr : r ≤ 3*n)
    {q : ℤ}
    (hl : base n k d - ((P n+3)*d + tol n r) - (d : ℤ)*r ≤ q*step n)
    (hh : q*step n ≤ base n k d + ((P n+3)*d + tol n r) + (d : ℤ)*r) :
    False := by
  let a : ℤ := (d : ℤ) * 10 * (2*k + d : ℤ)
  have hb : base n k d = a*step n + (d : ℤ)*pad n := by
    unfold base gap a
    ring
  have he : (P n+3)*d + tol n r + (d : ℤ)*r < pad n := by
    have hd' : (d : ℤ) ≤ n := by omega
    have he' := error_lt_pad hr
    have hp := mul_le_mul_of_nonneg_left hd' (by unfold P; positivity : 0 ≤ P n+3)
    have hq := mul_le_mul_of_nonneg_right hd' (by positivity : (0 : ℤ) ≤ r)
    omega
  have pp : 0 < pad n := by unfold pad; positivity
  have off₁ : pad n ≤ (d : ℤ)*pad n := le_mul_of_one_le_left pp.le (by omega)
  have off₂ : (d : ℤ)*pad n + pad n ≤ step n := by
    rw [← add_one_mul, step]
    exact mul_le_mul_of_nonneg_right (by omega) pp.le
  rw [hb] at hl hh
  have hp : 0 ≤ step n := pp.le.trans (pad_le_step n)
  have h₁ : a < q :=
    lt_of_mul_lt_mul_right (by omega : a*step n < q*step n) hp
  have h₂ : q < a+1 := by
    refine lt_of_mul_lt_mul_right ?_ hp
    rw [add_mul, one_mul]
    omega
  omega

end Capacity

theorem events_lt (hs : Small n k s) (hx : Visible n k s x) (hy : Near s x y)
    (hr : r ≤ 3*n) (hu : Good n k s y r u) (hne : u ≠ s) :
    (events n (s \ u) y r).card < 3*(s \ u).card := by
  have hc : ∃ i ∈ s \ u, (strip n y r i).card < 3 := by
    by_contra h
    have hf : ∀ i ∈ s \ u, 3 ≤ (strip n y r i).card :=
      fun i hi => le_of_not_gt (fun hh => h ⟨i, hi, hh⟩)
    obtain ⟨q, hq, hq'⟩ := Capacity.sum_round hf
    obtain ⟨hl, hh⟩ := Capacity.sum_window hx hy hu
    have hd : 0 < (s \ u).card :=
      card_pos.mpr (sdiff_nonempty.mpr (fun hsu => hne (Subset.antisymm hu.1 hsu)))
    have hdn : (s \ u).card ≤ n := by
      unfold Small at hs
      exact (card_le_card sdiff_subset).trans (by omega)
    exact Capacity.no_period (k := k+u.card) (q := q) hd hdn hr (by omega) (by omega)
  calc
    _ ≤ ∑ i ∈ s \ u, (strip n y r i).card := card_biUnion_le
    _ < ∑ _ ∈ s \ u, 3 :=
      sum_lt_sum (fun i _ => Capacity.strip_card hr y i) hc
    _ = _ := by simp [mul_comm]

end OMV
end

/-! ## Placement -/

/-!
The rank of an event is the largest candidate r for which the radius-r
strip contains enough earlier events, with the already separated blocks
charged three vertices per slot. Moving to a neighbouring lattice point
and to a later event makes r+1 feasible. This avoids a continuous selection
or a triangulation of the permutohedron.
-/
noncomputable section
namespace OMV
open Finset
open scoped Classical
variable {n k r i j b d : ℕ} {s u : Finset ℕ} {x y z : Pt}

theorem near_close (hy : Near s x y) (hz : Near s x z) : Close s y z := by
  intro i hi
  have := hy i hi
  have := hz i hi
  omega

private theorem empty_good (hx : Visible n k s x) (hy : Near s x y) (r : ℕ) :
    Good n k s y r ∅ := by
  refine low_good (t := -(P n+2)) ⟨empty_subset _,?_⟩ le_rfl (by unfold P; omega) r
  intro v hv
  have h := hx.1.2 v hv
  rw [Cut.empty] at h ⊢
  have hsum : (∑ i ∈ v, (x i : ℤ)) ≤ ∑ i ∈ v, (y i : ℤ) :=
    sum_le_sum (fun i hi => by have := hy i (hv hi); omega)
  unfold cost at h ⊢
  omega

private theorem pos_feasible (hx : Visible n k s x) (hy : Near s x y) (i b : ℕ) :
    pos n k s y i b ≤ 3*n ∧ Feas n k s y i b (pos n k s y i b) := by
  let D := (range (3*n+1)).filter (Feas n k s y i b)
  have hh : 0 ∈ D :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), ∅, empty_good hx hy 0, notMem_empty i, by omega⟩
  obtain ⟨r, hr, heq⟩ := D.exists_mem_eq_sup ⟨0, hh⟩ id
  change pos n k s y i b = r at heq
  rw [heq]
  obtain ⟨h1,h2⟩ := mem_filter.mp hr
  exact ⟨Nat.le_of_lt_succ (mem_range.mp h1),h2⟩

private theorem le_pos (hr : r ≤ 3*n) (h : Feas n k s y i b r) :
    r ≤ pos n k s y i b :=
  Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr),h⟩)

theorem pos_lower (hs : Small n k s) (hx : Visible n k s x) (hy : Near s x y)
    (i b : ℕ) : 3*k ≤ pos n k s y i b := by
  apply le_pos (by unfold Small at hs; omega)
  exact ⟨∅, empty_good hx hy _, notMem_empty i, by simp⟩

theorem pos_upper (hs : Small n k s) (hx : Visible n k s x) (hy : Near s x y)
    (hi : i ∈ s) (hb : b ≤ 1) : pos n k s y i b + 1 < 3*(k+s.card) := by
  obtain ⟨hr,u,hu,hiu,hfe⟩ := pos_feasible hx hy i b
  have hcap := events_lt hs hx hy hr hu (fun he => hiu (he.symm ▸ hi))
  have hmem : ev n y i b ∈ events n (s \ u) y (pos n k s y i b) :=
    mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨hi, hiu⟩, ev_mem n y _ i b hb⟩
  have hcount : count n (s \ u) y (pos n k s y i b) (ev n y i b) <
      (events n (s \ u) y (pos n k s y i b)).card :=
    card_lt_card (filter_ssubset.mpr ⟨_, hmem, lt_irrefl _⟩)
  have := card_sdiff_add_card_eq_card hu.1
  omega

private theorem count_next (hc : Close s y z) (hi : i ∈ s \ u) (hb : b ≤ 1)
    (r : ℕ) {e : Ev} (hle : ev n y i b < e) :
    count n (s \ u) y r (ev n y i b) < count n (s \ u) z (r+1) e := by
  have subset : events n (s \ u) y r ⊆ events n (s \ u) z (r+1) := by
    intro q hq
    obtain ⟨l,hl,hlq⟩ := mem_biUnion.mp hq
    obtain ⟨h₁,h₂⟩ := hc l (mem_sdiff.mp hl).1
    exact mem_biUnion.mpr ⟨l,hl,strip_next n r l h₁ h₂ hlq⟩
  apply card_lt_card
  constructor
  · intro q hq
    obtain ⟨hm,hl⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨subset hm,lt_trans hl hle⟩
  · intro hh
    have hm := subset (show ev n y i b ∈ events n (s \ u) y r from
      mem_biUnion.mpr ⟨i,hi,ev_mem n y r i b hb⟩)
    exact lt_irrefl _ (mem_filter.mp (hh (mem_filter.mpr ⟨hm,hle⟩))).2

theorem pos_strict (hs : Small n k s) (hx : Visible n k s x)
    (hy : Near s x y) (hz : Near s x z) (hi : i ∈ s) (_hj : j ∈ s)
    (hb : b ≤ 1) (hd : d ≤ 1) (hlt : ev n y i b < ev n z j d) :
    pos n k s y i b < pos n k s z j d := by
  obtain ⟨hr,u,hu,hni,hfe⟩ := pos_feasible hx hy i b
  have hlt' := pos_upper hs hx hy hi hb
  have hc := near_close hy hz
  have hu' := good_next hs hc hu
  have hi' := mem_sdiff.mpr ⟨hi,hni⟩
  have hr' : pos n k s y i b + 1 ≤ 3*n := by unfold Small at hs; omega
  have hnj : j ∉ u := by
    intro hm
    have gap' := good_gap hr' hu' hm hi'
    obtain ⟨h₁,h₂⟩ := hc i hi
    have later := strip_next n (pos n k s y i b) i h₁ h₂
      (ev_mem n y _ i b hb)
    exact (not_lt_of_ge hlt.le) (strip_lt hr' gap' (ev_mem n z _ j d hd) later)
  have grow := count_next hc hi' hb (pos n k s y i b) hlt
  exact le_pos hr' ⟨u,hu',hnj,
    Nat.lt_of_le_of_lt hfe (Nat.add_lt_add_left grow _)⟩

end OMV
end

/-! ## Signs -/

/-! A nonzero path weight forces each field component to vary in the cell. -/
noncomputable section
namespace OMV
open Finset

variable {n k i : ℕ} {s : Finset ℕ} {x : Pt} {c : Color} {f : FieldFn}

/- The unused directions still have their initial coordinates. Hence no
   surviving term of the recursive expansion can leave the unit cell. -/
private theorem path_varies {l : List ℕ} {D : Finset ℕ} {p : Pt}
    (hi : i ∈ l) (hp : Near s x p) (hd : ∀ j ∈ D, p j = x j)
    (hw : w f l D p ≠ 0) :
    ∃ y z, Near s x y ∧ Near s x z ∧ f i y ≠ f i z := by
  induction l generalizing D p with
  | nil => simp at hi
  | cons a l ih =>
    rw [w] at hw
    obtain ⟨j, hj, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hb : Near s x (bump p j) := by
      intro r hr
      by_cases he : r = j
      · subst r
        simp [bump, hd j hj]
      · simpa [bump, he] using hp r hr
    rcases List.mem_cons.mp hi with he | hl
    · subst i
      refine ⟨bump p j, p, hb, hp, ?_⟩
      intro heq
      exact hn (by rw [heq]; simp)
    · refine ih hl hb (D := D.erase j) ?_ ?_
      · intro r hr
        obtain ⟨hne, hm⟩ := mem_erase.mp hr
        simp [bump, hne, hd r hm]
      · intro hz
        exact hn (by rw [hz, mul_zero])

theorem weight_varies (hw : weight f s x ≠ 0) (hi : i ∈ s) :
    ∃ y z, Near s x y ∧ Near s x z ∧ f i y ≠ f i z :=
  path_varies ((mem_sort (· ≤ ·)).mpr hi) (fun _ _ => ⟨le_rfl, Nat.le_succ _⟩)
    (fun _ _ => rfl) hw

private theorem differs_from (hw : weight f s x ≠ 0) (hi : i ∈ s) (v : ℤ) :
    ∃ y, Near s x y ∧ f i y ≠ v := by
  obtain ⟨y, z, hy, hz, hn⟩ := weight_varies hw hi
  by_cases h : f i y = v
  · exact ⟨z, hz, fun he => hn (h.trans he.symm)⟩
  · exact ⟨y, hy, h⟩

private theorem above_not_below (ha : above n k s x i) : ¬below n k s x i := by
  obtain ⟨u, hu, hn⟩ := ha
  rintro ⟨v, hv, hi⟩
  exact hn (low_mono hv hu (by intro j hj; unfold P; omega) hi)

theorem visible_weight (hw : weight (field c n k s) s x ≠ 0) : Visible n k s x := by
  apply visible_of_clip
  · intro i hi
    obtain ⟨y, hy, hn⟩ := differs_from hw hi 0
    exact ⟨y, hy, fun h => hn (by simp [field, h])⟩
  · intro i hi
    obtain ⟨y, hy, hn⟩ := differs_from hw hi 1
    exact ⟨y, hy, fun h => hn (by simp [field, above_not_below h, h])⟩

theorem red_edges (hw : weight (field c n k s) s x ≠ 0) (h : Red n k s x)
    (hi : i ∈ s) :
    ∃ y, Near s x y ∧ c (pos n k s y i 0) (pos n k s y i 1) = true := by
  obtain ⟨y, hy, hn⟩ := differs_from hw hi 0
  refine ⟨y, hy, ?_⟩
  by_contra he
  exact hn (by simp [field, red_no_above h hi hy, he])

theorem blue_edges (hw : weight (field c n k s) s x ≠ 0) (h : Blue n k s x)
    (hi : i ∈ s) :
    ∃ y, Near s x y ∧ c (pos n k s y i 0) (pos n k s y i 1) = false := by
  obtain ⟨y, hy, hn⟩ := differs_from hw hi 1
  refine ⟨y, hy, ?_⟩
  by_contra he
  have hc : c (pos n k s y i 0) (pos n k s y i 1) = true := by simpa using he
  exact hn (by simp [field, blue_no_below h hi hy, hc])

theorem mixed_edges (hw : weight (field c n k s) s x ≠ 0) (h : Mixed n k s x)
    (hi : i ∈ s) :
    ∃ y z, Near s x y ∧ Near s x z ∧
      c (pos n k s y i 0) (pos n k s y i 1) ≠ c (pos n k s z i 0) (pos n k s z i 1) := by
  obtain ⟨y, z, hy, hz, hn⟩ := weight_varies hw hi
  obtain ⟨hly, hry⟩ := h i hi y hy
  obtain ⟨hlz, hrz⟩ := h i hi z hz
  refine ⟨y, z, hy, hz, fun he => hn ?_⟩
  simp [field, hly, hry, hlz, hrz, he]

end OMV
end

/-! ## Matching -/

/-! From distinct events to actual ordered matchings on numbered vertices. -/
noncomputable section
namespace OMV
open Finset
open scoped Classical
variable {n k i j b d : ℕ} {s : Finset ℕ} {x y z : Pt} {c : Color}

theorem pos_increases (hs : Small n k s) (hx : Visible n k s x)
    (hy : Near s x y) (hi : i ∈ s) : pos n k s y i 0 < pos n k s y i 1 := by
  apply pos_strict hs hx hy hy hi hi (by decide) le_rfl
  exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

theorem pos_separate (hs : Small n k s) (hx : Visible n k s x)
    (hy : Near s x y) (hz : Near s x z) (hi : i ∈ s) (hj : j ∈ s)
    (hne : i ≠ j) (hb : b ≤ 1) (hd : d ≤ 1) :
    pos n k s y i b ≠ pos n k s z j d := by
  have h : ev n y i b ≠ ev n z j d :=
    fun he => hne (congrArg (fun e : Ev => (ofLex e).2) he)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ne_of_lt (pos_strict hs hx hy hz hi hj hb hd hlt)
  · exact ne_of_gt (pos_strict hs hx hz hy hj hi hd hb hgt)

private theorem pos_fifo (hs : Small n k s) (hx : Visible n k s x)
    (hy : Near s x y) (hz : Near s x z) (hi : i ∈ s) (hj : j ∈ s)
    (hne : i ≠ j) (h : pos n k s y i 0 < pos n k s z j 0) :
    pos n k s y i 1 < pos n k s z j 1 := by
  have he : ev n y i 0 < ev n z j 0 := by
    rcases lt_trichotomy (ev n y i 0) (ev n z j 0) with hl | he | hg
    · exact hl
    · exact (hne (congrArg (fun e : Ev => (ofLex e).2) he)).elim
    · exact (not_lt_of_ge h.le (pos_strict hs hx hz hy hj hi (by decide) (by decide) hg)).elim
  apply pos_strict hs hx hy hz hi hj le_rfl le_rfl
  simp only [ev, Prod.Lex.toLex_lt_toLex, Nat.add_zero] at he ⊢
  omega

theorem matching_of_slots {color : Bool}
    (hs : Small n k s) (hx : Visible n k s x)
    (he : ∀ i ∈ s, ∃ y, Near s x y ∧ c (pos n k s y i 0) (pos n k s y i 1) = color) :
    Wins c k s.card color := by
  choose! p hp hc using he
  let E := fun i => (pos n k s (p i) i 0, pos n k s (p i) i 1)
  have inj : Set.InjOn E ↑s := by
    intro i hi j hj heq
    by_contra hne
    exact pos_separate hs hx (hp i hi) (hp j hj) hi hj hne
      (show 0 ≤ 1 by decide) (show 0 ≤ 1 by decide) (congrArg Prod.fst heq)
  refine ⟨s.image E, card_image_of_injOn inj, ?_, ?_, ?_⟩
  · intro e he'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he'
    exact ⟨pos_lower hs hx (hp i hi) _ _, pos_increases hs hx (hp i hi) hi,
      pos_upper hs hx (hp i hi) hi le_rfl, hc i hi⟩
  · intro e he' f hf hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    have aux := fun b d (hb : b ≤ 1) (hd : d ≤ 1) =>
      pos_separate hs hx (hp i hi) (hp j hj) hi hj (fun eq => hne (congrArg E eq)) hb hd
    exact ⟨aux 0 0 (by decide) (by decide), aux 0 1 (by decide) le_rfl,
      aux 1 0 le_rfl (by decide), aux 1 1 le_rfl le_rfl⟩
  · intro e he' f hf hlt
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
    exact (pos_fifo hs hx (hp i hi) (hp j hj) hi hj hn hlt).le

end OMV
end

/-! ## NoMix -/

noncomputable section
namespace OMV
open Finset
open scoped Classical
variable {n k i : ℕ} {s : Finset ℕ} {x y : Pt} {c : Color}

private def support (n k : ℕ) (s : Finset ℕ) (x : Pt) (i : ℕ) : Finset ℕ :=
  (Ico (3*k) (3*(k+s.card)-1)).filter fun v =>
    ∃ y b, Near s x y ∧ b ≤ 1 ∧ pos n k s y i b = v

private theorem pair_sub (hs : Small n k s) (hx : Visible n k s x)
    (hi : i ∈ s) (hy : Near s x y) :
    {pos n k s y i 0,pos n k s y i 1} ⊆ support n k s x i := by
  have h : ∀ b : ℕ, b ≤ 1 → pos n k s y i b ∈ support n k s x i := by
    intro b hb
    have hu := pos_upper hs hx hy hi hb
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨pos_lower hs hx hy _ _, by omega⟩,
      y,b,hy,hb,rfl⟩
  exact insert_subset (h 0 (by decide)) (singleton_subset_iff.mpr (h 1 le_rfl))

private theorem support_three (hs : Small n k s)
    (hw : weight (field c n k s) s x ≠ 0) (hm : Mixed n k s x) (hi : i ∈ s) :
    3 ≤ (support n k s x i).card := by
  have hv := visible_weight hw
  obtain ⟨y,z,hy,hz,hne⟩ := mixed_edges hw hm hi
  have yy := pos_increases hs hv hy hi
  have zz := pos_increases hs hv hz hi
  have sub := pair_sub hs hv hi hy
  have sub' := pair_sub hs hv hi hz
  by_contra hn
  have h : {pos n k s y i 0,pos n k s y i 1} = support n k s x i :=
    eq_of_subset_of_card_le sub (by rw [card_pair yy.ne]; omega)
  rw [← h] at sub'
  have h₀ := sub' (mem_insert_self _ _)
  have h₁ := sub' (mem_insert_of_mem (mem_singleton_self _))
  simp only [mem_insert,mem_singleton] at h₀ h₁
  have he₀ : pos n k s z i 0 = pos n k s y i 0 := by omega
  have he₁ : pos n k s z i 1 = pos n k s y i 1 := by omega
  exact hne (by rw [he₀,he₁])

/-- A mixed slot needs at least three vertices. The slots have disjoint
supports, while the entire interval is one vertex short. -/
theorem no_mixed (hs : Small n k s) (hne : s.Nonempty)
    (hw : weight (field c n k s) s x ≠ 0) (hm : Mixed n k s x) : False := by
  have hv := visible_weight hw
  have hd : (↑s : Set ℕ).PairwiseDisjoint (support n k s x) := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro v hvi hvj
    obtain ⟨y,b,hy,hb,ey⟩ := (mem_filter.mp hvi).2
    obtain ⟨z,d,hz,hd,ez⟩ := (mem_filter.mp hvj).2
    exact pos_separate hs hv hy hz hi hj hij hb hd (ey.trans ez.symm)
  have sub : s.biUnion (support n k s x) ⊆ Ico (3*k) (3*(k+s.card)-1) :=
    biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hupper := card_le_card sub
  rw [card_biUnion hd, Nat.card_Ico] at hupper
  have hlower : ∑ _ ∈ s, 3 ≤ ∑ i ∈ s, (support n k s x i).card :=
    sum_le_sum (fun i hi => support_three hs hw hm hi)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at hlower
  have := card_pos.mpr hne
  omega

end OMV
end

/-! ## StokesCore -/

/-! The alternating forward difference and the discrete product rule. -/
noncomputable section
namespace OMV.Stokes
open Finset

def diff (A : Finset ℕ → Pt → ℤ) (s : Finset ℕ) (x : Pt) : ℤ :=
  ∑ j ∈ s, sgn s j * (A (s.erase j) (bump x j) - A (s.erase j) x)

theorem bumps (x : Pt) (j k : ℕ) :
    bump (bump x j) k = bump (bump x k) j := by
  funext i
  simp only [bump]
  split_ifs <;> rfl

theorem sign_lt (s : Finset ℕ) {j k : ℕ} (h : j < k) :
    sgn (s.erase k) j = sgn s j := by
  have he : (s.erase k).filter (· < j) = s.filter (· < j) := by
    ext a
    simp only [mem_filter, mem_erase]
    constructor
    · exact fun ha => ⟨ha.1.2, ha.2⟩
    · exact fun ha => ⟨⟨(ha.2.trans h).ne, ha.1⟩, ha.2⟩
  unfold sgn
  rw [he]

theorem sign_gt (s : Finset ℕ) {j k : ℕ} (hj : j ∈ s) (h : j < k) :
    sgn s k = -sgn (s.erase j) k := by
  have hc : ((s.erase j).filter (· < k)).card + 1 = (s.filter (· < k)).card := by
    rw [filter_erase]
    exact card_erase_add_one (mem_filter.mpr ⟨hj, h⟩)
  unfold sgn
  rw [← hc, pow_succ]
  ring

theorem sign_swap {s : Finset ℕ} {j k : ℕ} (hj : j ∈ s) (hk : k ∈ s) (hne : j ≠ k) :
    sgn s j * sgn (s.erase j) k = -(sgn s k * sgn (s.erase k) j) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [sign_lt s h, sign_gt s hj h]
    ring
  · rw [sign_lt s h, sign_gt s hk h]
    ring

private def pair (A : Finset ℕ → Pt → ℤ) (s : Finset ℕ) (x : Pt) (j k : ℕ) : ℤ :=
  if k = j then 0 else
    let B := A ((s.erase j).erase k)
    (sgn s j * sgn (s.erase j) k) *
      (B (bump (bump x j) k) - B (bump x j) - (B (bump x k) - B x))

private theorem diff_row (A : Finset ℕ → Pt → ℤ) (s : Finset ℕ) (x : Pt) (j : ℕ) :
    sgn s j * (diff A (s.erase j) (bump x j) - diff A (s.erase j) x)
      = ∑ k ∈ s, pair A s x j k := by
  unfold diff
  rw [← sum_sub_distrib, mul_sum]
  calc
    _ = ∑ k ∈ s.erase j, pair A s x j k := by
      refine sum_congr rfl fun k hk => ?_
      simp only [pair, ite_eq_right (mem_erase.mp hk).1]
      ring
    _ = _ := by
      refine sum_subset (erase_subset j s) ?_
      intro k hk hnot
      have he : k = j := by
        by_contra hn
        exact hnot (mem_erase.mpr ⟨hn, hk⟩)
      simp [pair, he]

theorem diff_diff (A : Finset ℕ → Pt → ℤ) (s : Finset ℕ) (x : Pt) :
    diff (diff A) s x = 0 := by
  have hswap : ∀ j ∈ s, ∀ k ∈ s, pair A s x j k = -pair A s x k j := by
    intro j hj k hk
    by_cases he : j = k
    · simp [pair, he]
    simp only [pair, ite_eq_right he, ite_eq_right (Ne.symm he)]
    rw [sign_swap hj hk he, bumps x j k, erase_right_comm (s := s) (a := j) (b := k)]
    ring
  have hneg : (∑ j ∈ s, ∑ k ∈ s, pair A s x j k) =
      -(∑ j ∈ s, ∑ k ∈ s, pair A s x j k) := by
    refine Eq.trans (Finset.sum_comm (s := s) (t := s) (f := pair A s x)) ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun k hk => hswap k hk j hj
  calc
    _ = ∑ j ∈ s, ∑ k ∈ s, pair A s x j k :=
      sum_congr rfl fun j _ => diff_row A s x j
    _ = 0 := by omega

theorem primitive (f : FieldFn) (i : ℕ) (l : List ℕ)
    (hc : ∀ s x, diff (w f l) s x = 0) :
    w f (i :: l) = diff (fun s x => f i x * w f l s x) := by
  funext s x
  have hh : w f (i :: l) s x + f i x * diff (w f l) s x =
      diff (fun t y => f i y * w f l t y) s x := by
    rw [w]
    unfold diff
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  simpa only [hc s x, mul_zero, add_zero] using hh

theorem closed_w (f : FieldFn) (l : List ℕ) : ∀ s x, diff (w f l) s x = 0 := by
  induction l with
  | nil => intro s x; simp [diff, w]
  | cons i l ih =>
    intro s x
    rw [primitive f i l ih]
    exact diff_diff _ _ _

theorem w_cons_diff (f : FieldFn) (i : ℕ) (l : List ℕ) :
    w f (i :: l) = diff (fun s x => f i x * w f l s x) :=
  primitive f i l (closed_w f l)

end OMV.Stokes
end

/-! ## StokesFaces -/

/-! Restricting the path weight to a coordinate face. -/
noncomputable section
namespace OMV.Stokes
open Finset Function

theorem bump_same (x : Pt) (j a : ℕ) :
    bump (update x j a) j = update x j (a + 1) := by
  funext k
  by_cases h : k = j
  · subst k; simp [bump]
  · simp [bump, h]

theorem bump_other (x : Pt) (a : ℕ) {j k : ℕ} (hne : k ≠ j) :
    bump (update x j a) k = update (bump x k) j a := by
  funext i
  by_cases h : i = j
  · subst i; simp [bump, Ne.symm hne]
  · simp [bump, update_of_ne h]

theorem restrict_w (f : FieldFn) (l : List ℕ) {s : Finset ℕ} {j : ℕ} (hj : j ∉ s)
    (a : ℕ) (x : Pt) :
    w (fun i y => f i (update y j a)) l s x = w f l s (update x j a) := by
  induction l generalizing s x with
  | nil => rfl
  | cons i l ih =>
    rw [w, w]
    refine sum_congr rfl fun k hk => ?_
    have hne : k ≠ j := fun h => hj (h ▸ hk)
    have ht : j ∉ s.erase k := fun h => hj (mem_of_mem_erase h)
    rw [bump_other x a hne, ih ht]

theorem side_zero (f : FieldFn) {l : List ℕ} {s : Finset ℕ} {j a : ℕ} {b : ℤ}
    (hl : j ∈ l) (hs : j ∉ s) (h : ∀ y : Pt, y j = a → f j y = b)
    (x : Pt) (hx : x j = a) : w f l s x = 0 := by
  induction l generalizing s x with
  | nil => simp at hl
  | cons i l ih =>
    rw [w]
    refine sum_eq_zero fun k hk => ?_
    have hne : j ≠ k := fun he => hs (he.symm ▸ hk)
    have hy : bump x k j = a := by simp [bump, hne, hx]
    rcases List.mem_cons.mp hl with rfl | hj
    · rw [h _ hy, h _ hx]
      simp
    · have ht : j ∉ s.erase k := fun hmem => hs (mem_of_mem_erase hmem)
      rw [ih hj ht _ hy, mul_zero]

theorem sign_first (i : ℕ) (s : Finset ℕ) (h : ∀ j ∈ s, i < j) :
    sgn (insert i s) i = 1 := by
  have hempty : (insert i s).filter (· < i) = ∅ := by
    ext j
    simp only [mem_filter, mem_insert, notMem_empty, iff_false]
    rintro ⟨rfl | hj, hlt⟩
    · exact (lt_irrefl _ hlt)
    · exact (h j hj).not_gt hlt
  simp [sgn, hempty]

end OMV.Stokes
end

/-! ## Stokes -/

/-! Discrete Stokes on a finite box, with integer coefficients. -/
noncomputable section
namespace OMV
open Finset Function
namespace Stokes

theorem total_diff (A : Finset ℕ → Pt → ℤ) (s : Finset ℕ) (M : ℕ) :
    (∑ x ∈ box s (range M), diff A s x) =
      ∑ j ∈ s, sgn s j * ∑ y ∈ box (s.erase j) (range M),
        (A (s.erase j) (update y j M) - A (s.erase j) (update y j 0)) := by
  unfold diff
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum, sum_box_erase hj]
  apply congrArg (sgn s j * ·)
  refine sum_congr rfl fun y _ => ?_
  simp_rw [bump_same]
  exact sum_range_sub (fun a => A (s.erase j) (update y j a)) M

theorem total_step (s : Finset ℕ) (i : ℕ) (hi : ∀ j ∈ s, i < j) (f : FieldFn) (M : ℕ)
    (h0 : ∀ j ∈ insert i s, ∀ x : Pt, x j = 0 → f j x = 0)
    (h1 : ∀ j ∈ insert i s, ∀ x : Pt, x j = M → f j x = 1) :
    (∑ x ∈ box (insert i s) (range M), weight f (insert i s) x) =
      ∑ y ∈ box s (range M), weight (fun j x => f j (update x i M)) s y := by
  have hn : i ∉ s := fun h => (lt_irrefl i) (hi i h)
  have hm : i ∈ insert i s := mem_insert_self _ _
  let l := s.sort (· ≤ ·)
  let A := fun t x => f i x * w f l t x
  have hw : ∀ x, weight f (insert i s) x = diff A (insert i s) x := by
    intro x
    unfold weight
    rw [sort_insert (· ≤ ·) (fun j hj => (hi j hj).le) hn, w_cons_diff]
  simp_rw [hw]
  rw [total_diff, sum_eq_single_of_mem i hm]
  · rw [sign_first i s hi, one_mul, erase_insert hn]
    refine sum_congr rfl fun y _ => ?_
    dsimp only [A]
    rw [h1 i hm _ (update_self _ _ _), h0 i hm _ (update_self _ _ _),
      one_mul, zero_mul, sub_zero]
    exact (restrict_w f l hn M y).symm
  · intro j hj hji
    have hl : j ∈ l := (mem_sort _).mpr ((mem_insert.mp hj).resolve_left hji)
    have he : j ∉ (insert i s).erase j := notMem_erase _ _
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun y _ => ?_
    dsimp only [A]
    rw [side_zero f hl he (h1 j hj) _ (update_self _ _ _),
      side_zero f hl he (h0 j hj) _ (update_self _ _ _)]
    simp

end Stokes

/-- A field taking the prescribed values on opposite faces has total weight one. -/
theorem weight_total (s : Finset ℕ) (f : FieldFn) (M : ℕ) (hM : 0 < M)
    (h0 : ∀ i ∈ s, ∀ x : Pt, x i = 0 → f i x = 0)
    (h1 : ∀ i ∈ s, ∀ x : Pt, x i = M → f i x = 1) :
    (∑ x ∈ box s (Finset.range M), weight f s x) = 1 := by
  induction s using Finset.induction_on_min generalizing f M with
  | empty => simp [weight, w]
  | insert i s hi ih =>
    rw [Stokes.total_step s i hi f M h0 h1]
    apply ih _ M hM
    · intro j hj x hx
      exact h0 j (mem_insert_of_mem hj) _ ((update_of_ne (hi j hj).ne' M x).trans hx)
    · intro j hj x hx
      exact h1 j (mem_insert_of_mem hj) _ ((update_of_ne (hi j hj).ne' M x).trans hx)

end OMV
end

/-! ## Boundary -/

/-! The field has the two prescribed boundary values on its cubical domain. -/
noncomputable section
namespace OMV
open Finset
open scoped Classical
variable {n k i : ℕ} {s u : Finset ℕ} {x : Pt}

private theorem pad_gt (n : ℕ) : P n < pad n := by
  have h : 0 ≤ 1000 * (n:ℤ)^3 + 3000 * (n:ℤ)^2 + 2980 * (n:ℤ) := by positivity
  unfold P pad
  linarith only [h]

private theorem cost_insert (n k : ℕ) (x : Pt) (t : ℤ) (hi : i ∉ u) :
    cost n k x t (insert i u) = cost n k x t u + x i -
      (gap n * (2 * (k + (u.card : ℤ)) + 1) + pad n) - t := by
  unfold cost base
  rw [sum_insert hi,card_insert_of_notMem hi]
  push_cast
  ring

private theorem at_zero (c : Color) (n k : ℕ) (hi : i ∈ s) (hx : x i = 0) :
    field c n k s i x = 0 := by
  obtain ⟨u,hu⟩ := low_exists n k s x (-P n)
  have h : below n k s x i := by
    refine ⟨u,hu,?_⟩
    by_contra hn
    have hd := hu.2 _ (insert_subset hi hu.1)
    rw [cost_insert _ _ _ _ hn, hx, Nat.cast_zero] at hd
    have hp := Cut.pos_gap n
    have hpos : 0 ≤ gap n * (2 * (k + (u.card : ℤ)) + 1) := by positivity
    have := pad_gt n
    omega
  simp [field, h]

private theorem at_top (c : Color) (hs : Small n k s) (i : ℕ) (hx : x i = top n) :
    field c n k s i x = 1 := by
  obtain ⟨u,hu⟩ := low_exists n k s x (P n)
  have hni : i ∉ u := by
    intro hi
    have hc := hu.2 _ ((erase_subset i u).trans hu.1)
    have hdelta := cost_insert n k x (P n) (notMem_erase i u)
    rw [insert_erase hi, hx] at hdelta
    have hgap := Cut.pos_gap n
    have hcard := card_le_card ((erase_subset i u).trans hu.1)
    unfold Small at hs
    have hg : gap n * (2 * (k + ((u.erase i).card : ℤ)) + 1) ≤ gap n * (2*n+1) :=
      mul_le_mul_of_nonneg_left (by omega) hgap.le
    have ht : (top n : ℤ) = gap n * (2*n+4 : ℤ) := by
      unfold top
      rw [Int.toNat_of_nonneg (by positivity)]
    have hpad : pad n < gap n := by
      have := Capacity.pad_le_step n
      have := step_big n
      unfold gap
      omega
    linarith only [ht,hg,hdelta,hc,hgap,hpad,pad_gt n]
  have h : above n k s x i := ⟨u,hu,hni⟩
  have hn : ¬below n k s x i := by
    rintro ⟨v,hv,hvi⟩
    exact hni (low_mono hv hu (fun _ _ => by unfold P; omega) hvi)
  simp [field,h,hn]

theorem total_field (c : Color) (hs : Small n k s) :
    (∑ x ∈ box s (range (top n)), weight (field c n k s) s x) = 1 := by
  have hg := Cut.pos_gap n
  have htop : 0 < top n := by
    unfold top
    have : (0 : ℤ) < gap n * (2*n+4 : ℤ) := by positivity
    omega
  exact weight_total s _ _ htop (fun _ hi _ hx => at_zero c n k hi hx)
    (fun i _ _ hx => at_top c hs i hx)

end OMV
end

/-! ## SumField -/

/-! Split each full box into two subboxes, then sum the unique nonzero cut. -/
noncomputable section
namespace OMV
open Finset
open scoped Classical

private theorem restrict_box {s D t : Finset ℕ} {x : Pt} (ht : t ⊆ s)
    (hx : x ∈ box s D) : res t x ∈ box t D := by
  refine mem_box.mpr ⟨?_, ?_⟩
  · intro i hi
    simpa only [res, ite_eq_left hi] using (mem_box.mp hx).1 i (ht hi)
  · intro i hi
    exact ite_eq_right hi

/-- Restriction to the two complementary sets of slots is a bijection. -/
private theorem box_product {s t : Finset ℕ} (ht : t ⊆ s)
    (D : Finset ℕ) (F G : Pt → ℤ) :
    (∑ y ∈ box t D, F y) * (∑ z ∈ box (s \ t) D, G z) =
      ∑ x ∈ box s D, F (res t x) * G (res (s \ t) x) := by
  trans ∑ p ∈ box t D ×ˢ box (s \ t) D, F p.1 * G p.2
  · rw [sum_product, sum_mul]
    simp only [mul_sum]
  symm
  refine sum_bij' (fun x _ => (res t x, res (s \ t) x))
    (fun p _ i => if i ∈ t then p.1 i else p.2 i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    exact mem_product.mpr ⟨restrict_box ht hx, restrict_box sdiff_subset hx⟩
  · rintro ⟨y,z⟩ hp
    obtain ⟨hy, hz⟩ := mem_product.mp hp
    refine mem_box.mpr ⟨?_, ?_⟩
    · intro i hi
      by_cases hit : i ∈ t
      · simpa only [ite_eq_left hit] using (mem_box.mp hy).1 i hit
      · simpa only [ite_eq_right hit] using (mem_box.mp hz).1 i (mem_sdiff.mpr ⟨hi,hit⟩)
    · intro i hi
      have hit : i ∉ t := fun h => hi (ht h)
      have his : i ∉ s \ t := fun h => hi (mem_sdiff.mp h).1
      exact (ite_eq_right hit).trans ((mem_box.mp hz).2 i his)
  · intro x hx
    funext i
    by_cases hi : i ∈ t
    · simp [res, hi]
    · by_cases h : i ∈ s
      · simp [res, hi, h]
      · simp [res, hi, h, (mem_box.mp hx).2 i h]
  · rintro ⟨y,z⟩ hp
    obtain ⟨hy, hz⟩ := mem_product.mp hp
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ t
      · simp [res, hi]
      · have h : y i = 0 := (mem_box.mp hy).2 i hi
        simp [res, hi, h]
    · funext i
      by_cases hi : i ∈ s \ t
      · simp only [res, ite_eq_left hi, ite_eq_right (mem_sdiff.mp hi).2]
      · have h : z i = 0 := (mem_box.mp hz).2 i hi
        simp only [res, ite_eq_right hi, h]

private def redTerm (c : Color) (n k : ℕ) (s : Finset ℕ) (x : Pt) : ℤ :=
  if Red n k s x then weight (field c n k s) s x else 0

private def blueTerm (c : Color) (n k : ℕ) (s : Finset ℕ) (x : Pt) : ℤ :=
  if Blue n k s x then weight (field c n k s) s x else 0

private theorem low_empty (n k : ℕ) (x : Pt) (t : ℤ) : Low n k ∅ x t ∅ := by
  refine ⟨empty_subset _, ?_⟩
  intro u hu
  have e := Finset.Subset.antisymm hu (empty_subset _)
  rw [e]

theorem sum_factors (c : Color) (n : ℕ)
    (hclass : ∀ k s x, Small n k s → weight (field c n k s) s x ≠ 0 → ∃ a, Both n k s x a)
    (hred : ∀ k s x, Small n k s → weight (field c n k s) s x ≠ 0 → Red n k s x → Wins c k s.card true)
    (hblue : ∀ k s x, Small n k s → weight (field c n k s) s x ≠ 0 → Blue n k s x → Wins c k s.card false)
    (hprod : ∀ k s x a, Small n k s → Both n k s x a →
      weight (field c n k s) s x =
        weight (field c n k a) a (res a x) *
        weight (field c n (k+a.card) (s \ a)) (s \ a) (res (s \ a) x))
    (htot : ∀ k s, Small n k s →
      (∑ x ∈ box s (range (top n)), weight (field c n k s) s x) = 1) :
    Factors c n := by
  refine ⟨fun k s => ∑ x ∈ box s (range (top n)), redTerm c n k s x,
          fun k s => ∑ x ∈ box s (range (top n)), blueTerm c n k s x,
          ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simp [redTerm, Red, low_empty, weight, w]
  · intro k
    simp [blueTerm, Blue, low_empty, weight, w]
  · intro k s hs hn
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    by_cases hr : Red n k s x
    · exact hred k s x hs (by simpa only [redTerm, ite_eq_left hr] using hx) hr
    · simp [redTerm, hr] at hx
  · intro k s hs hn
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    by_cases hb : Blue n k s x
    · exact hblue k s x hs (by simpa only [blueTerm, ite_eq_left hb] using hx) hb
    · simp [blueTerm, hb] at hx
  · intro k s hs
    calc
      _ = ∑ a ∈ s.powerset, ∑ x ∈ box s (range (top n)),
          if Both n k s x a then weight (field c n k s) s x else 0 := by
        refine sum_congr rfl ?_
        intro a ha
        have hsub := mem_powerset.mp ha
        rw [box_product hsub]
        refine sum_congr rfl ?_
        intro x _
        by_cases h : Both n k s x a
        · rw [ite_eq_left h, hprod k s x a hs h]
          simp only [redTerm, blueTerm, ite_eq_left h.2.1, ite_eq_left h.2.2]
        · rw [ite_eq_right h]
          by_cases hr : Red n k a (res a x)
          · have hb : ¬ Blue n (k+a.card) (s \ a) (res (s \ a) x) :=
              fun hb => h ⟨hsub, hr, hb⟩
            simp [blueTerm, hb]
          · simp [redTerm, hr]
      _ = ∑ x ∈ box s (range (top n)), weight (field c n k s) s x := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro x _
        by_cases hz : weight (field c n k s) s x = 0
        · simp [hz]
        obtain ⟨a, ha⟩ := hclass k s x hs hz
        rw [sum_eq_single_of_mem a (mem_powerset.mpr ha.1)]
        · exact ite_eq_left ha
        · intro b _ hne
          exact ite_eq_right (fun hb => hne (both_unique hb ha))
      _ = 1 := htot k s hs

end OMV
end

/-! ## Factorization -/

noncomputable section
namespace OMV
open Finset
variable {n k : ℕ} {s a : Finset ℕ} {x : Pt} {c : Color}

/-- Any cut valid throughout the cell gives a product of signed weights. -/
theorem split_weight (c : Color) (h : Splits n k s x a) :
    weight (field c n k s) s x =
      weight (field c n k a) a (res a x) *
      weight (field c n (k+a.card) (s \ a)) (s \ a) (res (s \ a) x) := by
  obtain ⟨ha,t,tl,tr,cut⟩ := h
  apply weight_product s a ha
  · exact fun _ hi y hy => field_left c (cut y hy) (by omega) (by omega) hi
  · exact fun _ hi y hy => field_right c (cut y hy) (by omega) (by omega) hi

/-- The support of a nonzero cell has only a red part followed by a blue
part. The two extreme cases include an empty part. -/
theorem classify (hs : Small n k s) (hw : weight (field c n k s) s x ≠ 0) :
    ∃ a, Both n k s x a := by
  induction s using Finset.strongInductionOn generalizing k x with
  | _ s ih =>
    rcases split_or_mixed (x := x) hs with hr | hb | hm | ⟨a,hne,ha,h⟩
    · exact ⟨_, both_red hr⟩
    · exact ⟨_, both_blue hb⟩
    · rcases s.eq_empty_or_nonempty with h | h
      · subst s
        refine ⟨∅, both_red ⟨Subset.rfl, ?_⟩⟩
        intro v hv
        rw [Finset.Subset.antisymm hv (empty_subset v)]
      · exact (no_mixed hs h hw hm).elim
    · rw [split_weight c h] at hw
      obtain ⟨hw₁,hw₂⟩ := mul_ne_zero_iff.mp hw
      have h₁ : a ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨h.1,ha⟩
      have hac := card_lt_card h₁
      have hsum := card_sdiff_add_card_eq_card h.1
      have hp := card_pos.mpr hne
      have h₂ : s \ a ⊂ s :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun he => by rw [he] at hsum; omega⟩
      unfold Small at hs
      obtain ⟨b,hb⟩ := ih a h₁ (k := k) (by unfold Small; omega) hw₁
      obtain ⟨d,hd⟩ := ih (s \ a) h₂ (k := k+a.card) (by unfold Small; omega) hw₂
      exact both_join h hb hd

theorem factors (c : Color) (n : ℕ) : Factors c n := by
  apply sum_factors
  · exact fun _ _ _ hs hw => classify hs hw
  · exact fun _ _ _ hs hw hr =>
      matching_of_slots hs (visible_weight hw) (fun _ hi => red_edges hw hr hi)
  · exact fun _ _ _ hs hw hb =>
      matching_of_slots hs (visible_weight hw) (fun _ hi => blue_edges hw hb hi)
  · exact fun _ _ _ _ _ h => split_weight c (both_splits h)
  · exact fun _ _ hs => total_field c hs

end OMV
end

/-! ## Conclusion -/

noncomputable section
namespace OMV
open Finset

/-- Matchings in consecutive blocks occupy disjoint intervals, in order. -/
theorem wins_join {c : Color} {k i j : ℕ} {b : Bool}
    (h : Wins c k i b) (h' : Wins c (k + i) j b) : Wins c k (i + j) b := by
  obtain ⟨M, rfl, hM, sM, pM⟩ := h
  obtain ⟨N, rfl, hN, sN, pN⟩ := h'
  have sep : ∀ e ∈ M, ∀ f ∈ N, e.2 < f.1 := by
    intro e he f hf
    have := hM e he
    have := hN f hf
    omega
  have dis : Disjoint M N := by
    rw [Finset.disjoint_left]
    intro e he hf
    have := sep e he e hf
    have := hM e he
    omega
  refine ⟨M ∪ N, card_union_of_disjoint dis, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨hl, hlt, hu, hc⟩ := hM e he
      exact ⟨hl, hlt, by omega, hc⟩
    · obtain ⟨hl, hlt, hu, hc⟩ := hN e he
      exact ⟨by omega, hlt, by omega, hc⟩
  · intro e he f hf hne
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact sM e he f hf hne
    · have := sep e he f hf
      have := hM e he
      have := hN f hf
      omega
    · have := sep f hf e he
      have := hN e he
      have := hM f hf
      omega
    · exact sN e he f hf hne
  · intro e he f hf hlt
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
    · exact pM e he f hf hlt
    · have := sep e he f hf
      have := hN f hf
      omega
    · have := sep f hf e he
      have := hM f hf
      omega
    · exact pN e he f hf hlt

namespace Conclusion
abbrev Coeff := ℕ → Finset ℕ → ℤ
abbrev Row := Finset ℕ → ℤ

/-- Leading row of the inverse of the triangular red kernel. -/
def inv (a : Coeff) (k : ℕ) (T : Finset ℕ) : ℤ :=
  Finset.strongInductionOn (p := fun _ => ℤ) T fun S ih =>
    (if S = ∅ then 1 else 0) -
      ∑ U ∈ (S.powerset.erase S).attach,
        ih U.val (by
          obtain ⟨hne, hp⟩ := mem_erase.mp U.property
          exact Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hp, hne⟩) *
        a (k + U.val.card) (S \ U.val)

theorem inv_eq (a : Coeff) (k : ℕ) (T : Finset ℕ) :
    inv a k T = (if T = ∅ then 1 else 0) -
      ∑ U ∈ T.powerset.erase T, inv a k U * a (k + U.card) (T \ U) := by
  unfold inv
  rw [Finset.strongInductionOn_eq]
  congr 1
  exact Finset.sum_attach _ (fun U => inv a k U * a (k + U.card) (T \ U))

theorem inv_empty (a : Coeff) (k : ℕ) : inv a k ∅ = 1 := by
  rw [inv_eq]
  simp

theorem inv_mul (a : Coeff) (k : ℕ) (ha : ∀ i, a i ∅ = 1) (T : Finset ℕ) :
    (∑ U ∈ T.powerset, inv a k U * a (k + U.card) (T \ U)) =
      if T = ∅ then 1 else 0 := by
  have ht : T ∈ T.powerset := mem_powerset.mpr (Finset.Subset.refl T)
  rw [← add_sum_erase _ _ ht, show T \ T = ∅ by simp, ha, mul_one, inv_eq, sub_add_cancel]

theorem inv_red {a : Coeff} {k n : ℕ} {c : Color}
    (h : ∀ i (s : Finset ℕ), i + s.card ≤ n → a i s ≠ 0 → Wins c i s.card true)
    (T : Finset ℕ) (hn : k + T.card ≤ n) (hx : inv a k T ≠ 0) :
    Wins c k T.card true := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hT : T = ∅
    · subst T
      exact ⟨∅, rfl, by simp, by simp, by simp⟩
    rw [inv_eq, ite_eq_right hT, zero_sub, neg_ne_zero] at hx
    obtain ⟨U, hU, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨hne, hU⟩ := mem_erase.mp hU
    have hu := mem_powerset.mp hU
    have hle := card_le_card hu
    have hu' := card_sdiff_of_subset hu
    obtain ⟨hleft, hright⟩ := mul_ne_zero_iff.mp hp
    have left := ih U (Finset.ssubset_iff_subset_ne.mpr ⟨hu, hne⟩) (by omega) hleft
    have right := h (k + U.card) (T \ U) (by omega) hright
    have both := wins_join left right
    rwa [show U.card + (T \ U).card = T.card by omega] at both

/-- Switch the order on all chains U ⊆ V ⊆ T, using D = V \ U. -/
theorem chains (T : Finset ℕ) (f : Finset ℕ → Finset ℕ → ℤ) :
    (∑ V ∈ T.powerset, ∑ U ∈ V.powerset, f U V) =
      ∑ U ∈ T.powerset, ∑ D ∈ (T \ U).powerset, f U (U ∪ D) := by
  calc
    _ = ∑ V ∈ T.powerset, ∑ U ∈ T.powerset, if U ⊆ V then f U V else 0 := by
      refine sum_congr rfl ?_
      intro V hV
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext U
      simp only [mem_powerset, mem_filter]
      exact ⟨fun hU => ⟨hU.trans (mem_powerset.mp hV), hU⟩, And.right⟩
    _ = _ := by
      rw [Finset.sum_comm]
      refine sum_congr rfl ?_
      intro U hU
      rw [← sum_filter]
      refine Finset.sum_bij' (fun V _ => V \ U) (fun D _ => U ∪ D) ?_ ?_ ?_ ?_ ?_
      · intro V hV
        have hv := mem_powerset.mp (mem_filter.mp hV).1
        exact mem_powerset.mpr (fun _ hi => mem_sdiff.mpr
          ⟨hv (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩)
      · intro D hD
        have hd : D ⊆ T := (mem_powerset.mp hD).trans Finset.sdiff_subset
        exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hU) hd),
          Finset.subset_union_left⟩
      · intro V hV
        exact Finset.union_sdiff_of_subset (mem_filter.mp hV).2
      · intro D hD
        exact Finset.union_sdiff_cancel_left
          (Finset.disjoint_sdiff.mono_right (mem_powerset.mp hD))
      · intro V hV
        rw [Finset.union_sdiff_of_subset (mem_filter.mp hV).2]

/-- The zeta transform of the leading inverse row is the blue row. -/
theorem inv_blue {a b : Coeff} {k n : ℕ} (ha : ∀ i, a i ∅ = 1)
    (hab : ∀ i (s : Finset ℕ), i + s.card ≤ n →
      (∑ t ∈ s.powerset, a i t * b (i + t.card) (s \ t)) = 1)
    (T : Finset ℕ) (hn : k + T.card ≤ n) :
    (∑ U ∈ T.powerset, inv a k U) = b k T := by
  let f := fun (U V : Finset ℕ) =>
    inv a k U * a (k + U.card) (V \ U) * b (k + V.card) (T \ V)
  calc
    _ = ∑ U ∈ T.powerset, ∑ D ∈ (T \ U).powerset, f U (U ∪ D) := by
      refine sum_congr rfl ?_
      intro U hU
      have hu := mem_powerset.mp hU
      have hle := card_le_card hu
      have hd := card_sdiff_of_subset hu
      conv_lhs => rw [← mul_one (inv a k U), ← hab (k + U.card) (T \ U) (by omega), mul_sum]
      refine sum_congr rfl ?_
      intro D hD
      have dis : Disjoint U D := Finset.disjoint_sdiff.mono_right (mem_powerset.mp hD)
      have diff : T \ (U ∪ D) = (T \ U) \ D := by
        ext i
        simp only [mem_sdiff, mem_union, not_or, and_assoc]
      dsimp [f]
      rw [Finset.union_sdiff_cancel_left dis, card_union_of_disjoint dis, diff,
        ← Nat.add_assoc, mul_assoc]
    _ = ∑ V ∈ T.powerset, ∑ U ∈ V.powerset, f U V := (chains T f).symm
    _ = ∑ V ∈ T.powerset, if V = ∅ then b (k + V.card) (T \ V) else 0 := by
      refine sum_congr rfl ?_
      intro V _
      dsimp [f]
      rw [← sum_mul, inv_mul a k ha]
      split <;> simp
    _ = b k T := by simp

/-- Sum on the Boolean interval [L,T]. The endpoints are the red inverse
row (L = T) and its blue zeta transform (L = ∅). -/
def Z (x : Row) (L T : Finset ℕ) : ℤ :=
  ∑ U ∈ T.powerset, if L ⊆ U then x U else 0

@[simp] theorem Z_empty (x : Row) (T : Finset ℕ) :
    Z x ∅ T = ∑ U ∈ T.powerset, x U := by simp [Z]

@[simp] theorem Z_self (x : Row) (T : Finset ℕ) : Z x T T = x T := by
  unfold Z
  rw [Finset.sum_eq_single T]
  · simp
  · intro U hU hne
    exact ite_eq_right (fun h => hne (Finset.Subset.antisymm (mem_powerset.mp hU) h))
  · simp

theorem Z_difference (x : Row) (L T : Finset ℕ) (i : ℕ) :
    Z x L T - Z x (insert i L) T = Z x L (T.erase i) := by
  unfold Z
  rw [← sum_sub_distrib]
  symm
  refine Finset.sum_subset_zero_on_sdiff
    (Finset.powerset_mono.mpr (erase_subset i T)) ?_ ?_
  · intro U hU
    obtain ⟨hUT, hout⟩ := mem_sdiff.mp hU
    have hi : i ∈ U := by
      by_contra hn
      exact hout (mem_powerset.mpr (Finset.subset_erase.mpr ⟨mem_powerset.mp hUT, hn⟩))
    simp [Finset.insert_subset_iff, hi]
  · intro U hU
    have hi : i ∉ U := (Finset.subset_erase.mp (mem_powerset.mp hU)).2
    simp [Finset.insert_subset_iff, hi]

/-- One sign applies uniformly to *all* intervals in a layer, and one
of its endpoints is strictly of that sign throughout the layer. -/
def Layer (x : Row) (m : ℕ) (e : ℤ) : Prop :=
  (∀ T : Finset ℕ, T.card = m → ∀ L ⊆ T, 0 ≤ e * Z x L T) ∧
  ((∀ T : Finset ℕ, T.card = m → 0 < e * Z x ∅ T) ∨
   (∀ T : Finset ℕ, T.card = m → 0 < e * Z x T T))

variable {x : Row} {m : ℕ} {e : ℤ} {T : Finset ℕ}

theorem layer_mono (ih : Layer x m e) (ht : T.card = m + 1)
    {L M : Finset ℕ} (hl : L ⊆ M) (hm : M ⊆ T) :
    e * Z x M T ≤ e * Z x L T := by
  have more : ∀ D : Finset ℕ, D ⊆ M \ L → e * Z x (L ∪ D) T ≤ e * Z x L T := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | @insert i D hi hd =>
      intro hD
      obtain ⟨hmem, hsub⟩ := Finset.insert_subset_iff.mp hD
      obtain ⟨him, hil⟩ := mem_sdiff.mp hmem
      have hit := hm him
      have hcard : (T.erase i).card = m := by rw [card_erase_of_mem hit, ht]; omega
      have hlt : L ∪ D ⊆ T.erase i := by
        refine Finset.subset_erase.mpr ⟨union_subset (hl.trans hm)
          ((hsub.trans Finset.sdiff_subset).trans hm), ?_⟩
        simp [hil, hi]
      have hz := ih.1 _ hcard _ hlt
      have hstep := Z_difference x (L ∪ D) T i
      rw [← hstep, mul_sub] at hz
      rw [show L ∪ insert i D = insert i (L ∪ D) by
        ext j
        simp only [mem_union, mem_insert, or_left_comm]]
      exact le_trans (sub_nonneg.mp hz) (hd hsub)
  have h := more (M \ L) (Finset.Subset.refl _)
  rwa [Finset.union_sdiff_of_subset hl] at h

theorem layer_gap (ih : Layer x m e) (ht : T.card = m + 1) :
    e * Z x T T < e * Z x ∅ T := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hcard : (T.erase i).card = m := by rw [card_erase_of_mem hi, ht]; omega
  rcases ih.2 with h | h
  · have hz := h _ hcard
    rw [← Z_difference, mul_sub] at hz
    exact lt_of_le_of_lt
      (layer_mono ih ht (Finset.insert_subset hi (Finset.empty_subset _))
        (Finset.Subset.refl T)) (sub_pos.mp hz)
  · have hz := h _ hcard
    rw [← Z_difference, insert_erase hi, mul_sub] at hz
    exact lt_of_lt_of_le (sub_pos.mp hz)
      (layer_mono ih ht (Finset.empty_subset _) (erase_subset i T))

theorem layer_zero (hx : x ∅ = 1) : Layer x 0 1 := by
  constructor
  · intro T ht L hl
    have hT := Finset.card_eq_zero.mp ht
    subst T
    have hL : L = ∅ := Finset.Subset.antisymm hl (Finset.empty_subset _)
    subst L
    simp [hx]
  · right
    intro T ht
    simp [Finset.card_eq_zero.mp ht, hx]

theorem layer_step (ih : Layer x m e)
    (h : (∀ T : Finset ℕ, T.card = m + 1 → Z x T T = 0) ∨
         (∀ T : Finset ℕ, T.card = m + 1 → Z x ∅ T = 0)) :
    ∃ e' : ℤ, Layer x (m + 1) e' := by
  rcases h with h | h
  · refine ⟨e, ?_, Or.inl ?_⟩
    · intro T ht L hl
      have hu := layer_mono ih ht hl (Finset.Subset.refl T)
      rwa [h _ ht, mul_zero] at hu
    · intro T ht
      have hg := layer_gap ih ht
      rwa [h _ ht, mul_zero] at hg
  · refine ⟨-e, ?_, Or.inr ?_⟩
    · intro T ht L hl
      have hu := layer_mono ih ht (Finset.empty_subset _) hl
      rw [h _ ht, mul_zero] at hu
      rw [neg_mul]
      exact neg_nonneg.mpr hu
    · intro T ht
      have hg := layer_gap ih ht
      rw [h _ ht, mul_zero] at hg
      rw [neg_mul]
      exact neg_pos.mpr hg

theorem layers (hx : x ∅ = 1) {d : ℕ}
    (h : ∀ m, 0 < m → m ≤ d →
      (∀ T : Finset ℕ, T.card = m → Z x T T = 0) ∨
      (∀ T : Finset ℕ, T.card = m → Z x ∅ T = 0)) :
    ∃ e : ℤ, Layer x d e := by
  induction d with
  | zero => exact ⟨1, layer_zero hx⟩
  | succ d ih =>
    obtain ⟨e, he⟩ := ih fun m hm hd => h m hm (by omega)
    exact layer_step he (h (d + 1) (Nat.succ_pos _) le_rfl)

end Conclusion
open Conclusion

/-- A two-colour matching exists on every block whenever the factorization
holds. Slot labels need no permutation invariance. -/
theorem wins_of_factors (c : Color) (n : ℕ) (h : Factors c n) :
    ∀ k d : ℕ, k + d ≤ n → ∃ b, Wins c k d b := by
  obtain ⟨a, b, ha, _, hred, hblue, hab⟩ := h
  intro k d
  induction d using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    intro hn
    let x : Row := Conclusion.inv a k
    have red : ∀ T : Finset ℕ, T.card ≤ d → Z x T T ≠ 0 → Wins c k T.card true := by
      intro T hT hz
      rw [Z_self] at hz
      exact inv_red hred T (by omega) hz
    have blue : ∀ T : Finset ℕ, T.card ≤ d → Z x ∅ T ≠ 0 → Wins c k T.card false := by
      intro T hT hz
      unfold x at hz
      rw [Z_empty, inv_blue ha hab T (show k + T.card ≤ n by omega)] at hz
      exact hblue k T (by omega) hz
    by_contra fail
    have forbidden : ∀ m, 0 < m → m ≤ d → ¬Wins c k m true ∨ ¬Wins c k m false := by
      intro m hm hd
      obtain ⟨col, hs⟩ := ih (d - m) (by omega) (k + m) (by omega)
      have hno : ¬ Wins c k m col := by
        intro hp
        have both := wins_join hp hs
        rw [show m + (d - m) = d by omega] at both
        exact fail ⟨col, both⟩
      cases col with
      | false => exact Or.inr hno
      | true => exact Or.inl hno
    have hall : ∃ e : ℤ, Layer x d e := by
      refine layers (x := x) (inv_empty a k) ?_
      intro m hm hd
      rcases forbidden m hm hd with hr | hb
      · left
        intro T ht
        by_contra hz
        exact hr (ht ▸ red T (by omega) hz)
      · right
        intro T ht
        by_contra hz
        exact hb (ht ▸ blue T (by omega) hz)
    obtain ⟨e, _, hstrict⟩ := hall
    rcases hstrict with hstrict | hstrict
    · have hz := hstrict (range d) (card_range d)
      have hw := blue (range d) (by simp) (mul_ne_zero_iff.mp (ne_of_gt hz)).2
      rw [card_range] at hw
      exact fail ⟨false, hw⟩
    · have hz := hstrict (range d) (card_range d)
      have hw := red (range d) (by simp) (mul_ne_zero_iff.mp (ne_of_gt hz)).2
      rw [card_range] at hw
      exact fail ⟨true, hw⟩

end OMV
end

/-! ## Target -/

namespace OMV
open Finset

/-- Convert a witness on the natural interval to the required finite vertices.
The map is used only on the interval, so its default value is immaterial. -/
private theorem finite_witness
    (h : ∀ (c : Color) (n : ℕ), ∃ b, Wins c 0 n b)
    (n : ℕ) (hn : 1 ≤ n) (c : Fin (3*n-1) × Fin (3*n-1) → Bool) :
    ∃ M : Finset (Fin (3*n-1) × Fin (3*n-1)), M.card = n ∧
      (∀ e ∈ M, e.1 < e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
        e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e.1 < f.1 → e.2 ≤ f.2) ∧
      ∃ b, ∀ e ∈ M, c e = b := by
  classical
  let v : ℕ → Fin (3*n-1) := fun x =>
    if hx : x < 3*n-1 then ⟨x,hx⟩ else ⟨0,by omega⟩
  let f : ℕ × ℕ → Fin (3*n-1) × Fin (3*n-1) := fun e => (v e.1,v e.2)
  obtain ⟨b,M,hcard,hbound,hdisj,hord⟩ := h (fun i j => c (v i,v j)) n
  have hval : ∀ e ∈ M, (f e).1.val = e.1 ∧ (f e).2.val = e.2 := by
    intro e he
    obtain ⟨-,he₁,he₂,-⟩ := hbound e he
    have hl : e.1 < 3*n-1 := by omega
    have hr : e.2 < 3*n-1 := by omega
    simp [f,v,hl,hr]
  have hinj : Set.InjOn f ↑M := by
    intro e he g hg heq
    apply Prod.ext
    · simpa only [(hval e he).1, (hval g hg).1] using
        congrArg (fun p : Fin (3*n-1) × Fin (3*n-1) => p.1.val) heq
    · simpa only [(hval e he).2, (hval g hg).2] using
        congrArg (fun p : Fin (3*n-1) × Fin (3*n-1) => p.2.val) heq
  refine ⟨M.image f, (card_image_of_injOn hinj).trans hcard, ?_, ?_, ?_, b, ?_⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    change (f e).1.val < (f e).2.val
    rw [(hval e he).1, (hval e he).2]
    exact (hbound e he).2.1
  · intro x hx y hy hne
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    obtain ⟨a₁,a₂,a₃,a₄⟩ := hdisj e he g hg (fun eq => hne (congrArg f eq))
    obtain ⟨el,er⟩ := hval e he
    obtain ⟨gl,gr⟩ := hval g hg
    exact ⟨fun eq => a₁ (el.symm.trans ((congrArg Fin.val eq).trans gl)),
           fun eq => a₂ (el.symm.trans ((congrArg Fin.val eq).trans gr)),
           fun eq => a₃ (er.symm.trans ((congrArg Fin.val eq).trans gl)),
           fun eq => a₄ (er.symm.trans ((congrArg Fin.val eq).trans gr))⟩
  · intro x hx y hy hxy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    change (f e).1.val < (f g).1.val at hxy
    change (f e).2.val ≤ (f g).2.val
    rw [(hval e he).1,(hval g hg).1] at hxy
    rw [(hval e he).2,(hval g hg).2]
    exact hord e he g hg hxy
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (hbound e he).2.2.2

/-- Colour by the first n−1 vertices. In one colour the left endpoints
alone need n slots there. In the other, both endpoint sets lie outside. -/
private theorem endpoint_bound (n m : ℕ) (hn : 1 ≤ n)
    (M : Finset (Fin m × Fin m)) (hcard : M.card = n)
    (hord : ∀ e ∈ M, e.1 < e.2)
    (hdisj : ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
        e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)
    (b : Bool) (hc : ∀ e ∈ M, decide (e.1.val < n-1) = b) :
    3*n-1 ≤ m := by
  classical
  let l : Fin m × Fin m → ℕ := fun e => e.1.val
  let r : Fin m × Fin m → ℕ := fun e => e.2.val
  have hL : (M.image l).card = n := by
    refine (card_image_of_injOn ?_).trans hcard
    intro e he f hf heq
    by_contra hne
    exact (hdisj e he f hf hne).1 (Fin.ext heq)
  cases b with
  | true =>
    have sub : M.image l ⊆ range (n-1) := by
      intro x hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (of_decide_eq_true (hc e he))
    have tooMany := card_le_card sub
    rw [hL,card_range] at tooMany
    omega
  | false =>
    have far : ∀ e ∈ M, n-1 ≤ l e := by
      intro e he
      exact Nat.le_of_not_lt (of_decide_eq_false (hc e he))
    have hR : (M.image r).card = n := by
      refine (card_image_of_injOn ?_).trans hcard
      intro e he f hf heq
      by_contra hne
      exact (hdisj e he f hf hne).2.2.2 (Fin.ext heq)
    have hLR : Disjoint (M.image l) (M.image r) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      obtain ⟨f,hf,heq⟩ := mem_image.mp hy
      have eq : e.1 = f.2 := Fin.ext heq.symm
      by_cases h : e = f
      · subst f
        exact (ne_of_lt (hord e he)) eq
      · exact (hdisj e he f hf h).2.1 eq
    have used : ∀ x ∈ M.image l ∪ M.image r, n-1 ≤ x ∧ x < m := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hx
        exact ⟨far e he, e.1.isLt⟩
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hx
        have lt : l e < r e := hord e he
        exact ⟨(far e he).trans lt.le, e.2.isLt⟩
    have outside : Disjoint (range (n-1)) (M.image l ∪ M.image r) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      exact (Nat.not_lt_of_ge (used x hy).1) (mem_range.mp hx)
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < M.card by omega)
    have hm : n-1 < m := lt_of_le_of_lt (far e he) e.1.isLt
    have sub : range (n-1) ∪ (M.image l ∪ M.image r) ⊆ range m := by
      intro x hx
      refine mem_range.mpr ?_
      rcases mem_union.mp hx with hx | hx
      · exact lt_trans (mem_range.mp hx) hm
      · exact (used x hx).2
    have room := card_le_card sub
    rw [card_union_of_disjoint outside,card_union_of_disjoint hLR,
        hL,hR,card_range,card_range] at room
    omega

theorem isLeast_of_wins (h : ∀ (c : Color) (n : ℕ), ∃ b, Wins c 0 n b) :
    ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | ∀ c : Fin m × Fin m → Bool, ∃ M : Finset (Fin m × Fin m), M.card=n ∧ (∀ e ∈ M, e.1 < e.2) ∧ (∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧ (∀ e ∈ M, ∀ f ∈ M, e.1 < f.1 → e.2 ≤ f.2) ∧ ∃ b, ∀ e ∈ M, c e=b} (3*n-1) := by
  classical
  intro n hn
  refine ⟨finite_witness h n hn, ?_⟩
  intro m hm
  obtain ⟨M,hcard,hord,hdisj,-,b,hc⟩ := hm (fun e => decide (e.1.val < n-1))
  exact endpoint_bound n m hn M hcard hord hdisj b hc

end OMV

/-- The exact two-colour nonnested ordered matching threshold. -/
theorem Conjectures.ArxivProblems.OrderedMatching : (by
  classical
  exact
    ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | ∀ c : Fin m × Fin m → Bool, ∃ M : Finset (Fin m × Fin m), M.card=n ∧ (∀ e ∈ M, e.1 < e.2) ∧ (∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧ (∀ e ∈ M, ∀ f ∈ M, e.1 < f.1 → e.2 ≤ f.2) ∧ ∃ b, ∀ e ∈ M, c e=b} (3*n-1)) := by
  apply OMV.isLeast_of_wins
  intro c n
  exact OMV.wins_of_factors c n (OMV.factors c n) 0 n (by omega)
