import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/- Shared finite concentration argument extracted from our GN06 one-way-factor
   modules Translate, TranslateBounds and BoundedDifferences. -/
namespace GN06.Translate
open Finset
abbrev Choice (P : Finset ℕ) := ∀ p : ℕ, p ∈ P → ℕ

namespace Bounds
variable {P : Finset ℕ} {p : ℕ}
def extend {P : Finset ℕ} (θ : Choice P) (prior : ℕ → ℕ) (p : ℕ) : ℕ :=
  if h : p ∈ P then θ p h else prior p
theorem extend_mem {θ : Choice P} (prior : ℕ → ℕ) (hp : p ∈ P) :
    extend θ prior p = θ p hp := dite_eq_left hp
end Bounds
end GN06.Translate

namespace GN06.Translate.Bounded
open Finset GN06.Translate.Bounds
open scoped Classical
noncomputable section

variable {P : Finset ℕ} {F : ℕ → Finset ℕ} {c : ℕ → ℝ}
  {d t : ℝ} {r k j b g M : ℕ} {α ι : Type*}

section
/-- Uniform mean over a finite nonempty support. -/
def avg (A : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ A, f x) / A.card

theorem card_avg {A : Finset α} (ha : A.Nonempty) (f : α → ℝ) :
    (A.card:ℝ) * avg A f = ∑ x ∈ A, f x := by
  have hc : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  exact mul_div_cancel₀ _ hc.ne'

theorem avg_sub_le {A : Finset α} (ha : A.Nonempty) {f g : α → ℝ}
    (h : ∀ x ∈ A, f x - g x ≤ d) : avg A f - avg A g ≤ d := by
  have hc : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  apply le_of_mul_le_mul_left _ hc
  rw [mul_sub,card_avg ha,card_avg ha,← sum_sub_distrib]
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem center {A : Finset α} (ha : A.Nonempty) (f : α → ℝ) (t : ℝ) :
    (A.card:ℝ) ≤ ∑ x ∈ A, Real.exp (t*(f x-avg A f)) := by
  have hs := sum_le_sum (s := A) (fun x _ => Real.add_one_le_exp (t*(f x-avg A f)))
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,card_avg ha] at hs
  simpa using hs

theorem symm_exp (x t d : ℝ) (hl : x ≤ d) (hr : -x ≤ d) :
    Real.exp (t*x) + Real.exp (t*(-x)) ≤ 2*Real.exp (t^2*d^2/2) := by
  have hx : x^2 ≤ d^2 := sq_le_sq.mpr ((abs_le.mpr ⟨neg_le.mp hr,hl⟩).trans (le_abs_self _))
  have ht : (t*x)^2 / 2 ≤ t^2*d^2/2 := by
    rw [mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) (by norm_num)
  have he := (Real.cosh_le_exp_half_sq (t*x)).trans (Real.exp_le_exp.mpr ht)
  rw [Real.cosh_eq] at he
  rw [mul_neg]
  linarith

theorem one_coord {A : Finset α} (ha : A.Nonempty) (f : α → ℝ) (t : ℝ)
    (h : ∀ x ∈ A, ∀ y ∈ A, f x - f y ≤ d) :
    (∑ x ∈ A, Real.exp (t*(avg A f-f x))) ≤ A.card * Real.exp (t^2*d^2/2) := by
  have hc : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hu (x : α) : (A.card:ℝ)*Real.exp (t*(avg A f-f x)) ≤
      ∑ y ∈ A, Real.exp (t*(f y-f x)) := by
    apply (mul_le_mul_of_nonneg_right (center ha f t) (Real.exp_pos _).le).trans
    rw [sum_mul]
    apply sum_le_sum
    intro y _
    rw [← Real.exp_add]
    exact le_of_eq (congrArg _ (by ring))
  have hv (x : α) (hx : x ∈ A) (y : α) (hy : y ∈ A) :
      Real.exp (t*(f y-f x)) + Real.exp (t*(f x-f y)) ≤ 2*Real.exp (t^2*d^2/2) := by
    simpa only [neg_sub] using symm_exp (f y-f x) t d (h y hy x hx) (by rw [neg_sub];exact h x hx y hy)
  have hs := sum_le_sum (s := A) (fun x hx => sum_le_sum (s := A) (hv x hx))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hs
  rw [sum_comm (s := A) (t := A) (f := fun x y => Real.exp (t*(f x-f y)))] at hs
  apply le_of_mul_le_mul_left _ hc
  rw [mul_sum]
  exact (sum_le_sum (fun x _ => hu x)).trans (by linarith)
end

section
abbrev cube (P : Finset ℕ) (F : ℕ → Finset ℕ) : Finset (Choice P) :=
  P.pi (β := fun _ => ℕ) F

def Changes (P : Finset ℕ) (F : ℕ → Finset ℕ) (f : Choice P → ℝ)
    (c : ℕ → ℝ) : Prop :=
  ∀ p ∈ P, ∀ θ ∈ cube P F, ∀ ψ ∈ cube P F,
    (∀ q, ∀ hq : q ∈ P, p ≠ q → θ q hq = ψ q hq) → f θ - f ψ ≤ c p

variable {p : ℕ}

abbrev push (P : Finset ℕ) (p x : ℕ) (θ : Choice P) : Choice (insert p P) :=
  Finset.Pi.cons P p x θ

theorem push_mem (hp : p ∉ P) {x : ℕ} (hx : x ∈ F p)
    {θ : Choice P} (hθ : θ ∈ cube P F) : push P p x θ ∈ cube (insert p P) F := by
  rw [cube, pi_insert hp]
  exact mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hθ⟩

theorem cube_sum (hp : p ∉ P) (f : Choice (insert p P) → ℝ) :
    (∑ θ ∈ cube (insert p P) F, f θ) =
      ∑ x ∈ F p, ∑ θ ∈ cube P F, f (push P p x θ) := by
  have hs : ∀ x ∈ F p, ∀ y ∈ F p, x ≠ y →
      Disjoint ((cube P F).image (push P p x)) ((cube P F).image (push P p y)) := by
    intro x _ y _ h
    rw [disjoint_left]
    intro θ hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,he⟩ := mem_image.mp hy
    have he' := congrFun (congrFun he p) (mem_insert_self _ _)
    exact h (by simpa only [push,Finset.Pi.cons_same] using he'.symm)
  rw [cube,pi_insert hp,sum_biUnion hs]
  refine sum_congr rfl fun x _ => ?_
  exact sum_image (fun _ _ _ _ he => Finset.Pi.cons_injective hp he)

theorem cube_card (hp : p ∉ P) (F : ℕ → Finset ℕ) :
    (cube (insert p P) F).card = (F p).card * (cube P F).card := by
  rw [cube,cube,card_pi,card_pi,prod_insert hp]

theorem cube_avg (hp : p ∉ P) (f : Choice (insert p P) → ℝ) :
    avg (cube (insert p P) F) f =
      avg (F p) (fun x => avg (cube P F) (fun θ => f (push P p x θ))) := by
  unfold avg
  rw [cube_sum hp,cube_card hp,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev, ← mul_assoc, sum_mul]

theorem Changes.tail {f : Choice (insert p P) → ℝ} (h : Changes (insert p P) F f c)
    (hp : p ∉ P) {x : ℕ} (hx : x ∈ F p) :
    Changes P F (fun θ => f (push P p x θ)) c := by
  intro q hq θ hθ ψ hψ he
  apply h q (mem_insert_of_mem hq) _ (push_mem hp hx hθ) _ (push_mem hp hx hψ)
  intro a ha hne
  by_cases hr : p = a
  · subst a
    simp only [push,Finset.Pi.cons_same]
  · simp only [push,Finset.Pi.cons_ne hr]
    exact he a _ hne

theorem Changes.head {f : Choice (insert p P) → ℝ} (h : Changes (insert p P) F f c)
    (hp : p ∉ P) (hne : (cube P F).Nonempty) {x y : ℕ} (hx : x ∈ F p) (hy : y ∈ F p) :
    avg (cube P F) (fun θ => f (push P p x θ)) -
    avg (cube P F) (fun θ => f (push P p y θ)) ≤ c p := by
  apply avg_sub_le hne
  intro θ hθ
  apply h p (mem_insert_self _ _) _ (push_mem hp hx hθ) _ (push_mem hp hy hθ)
  intro a ha ha'
  simp only [push,Finset.Pi.cons_ne ha']
end

section
/-- A centered exponential moment on a product of finite uniform spaces.
The one-coordinate estimate symmetrizes two independent copies, giving
the conservative factor 1/2 in the exponent. -/
theorem Changes.mgf {f : Choice P → ℝ} (h : Changes P F f c)
    (hne : (cube P F).Nonempty) (t : ℝ) :
    (∑ θ ∈ cube P F, Real.exp (t*(avg (cube P F) f-f θ))) ≤
      (cube P F).card * Real.exp (t^2 * (∑ p ∈ P, c p ^ 2) / 2) := by
  induction P using Finset.induction with
  | empty => simp [cube,avg]
  | insert p P hp ih =>
    have hp' : (F p).Nonempty := pi_nonempty.mp hne p (mem_insert_self _ _)
    have hn : (cube P F).Nonempty :=
      pi_nonempty.mpr (fun q hq => pi_nonempty.mp hne q (mem_insert_of_mem hq))
    let B (x : ℕ) := avg (cube P F) (fun θ => f (push P p x θ))
    let E := (↑(cube P F).card:ℝ) * Real.exp (t^2 * (∑ q ∈ P, c q ^ 2) / 2)
    have he : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    have hx (x : ℕ) (hx : x ∈ F p) :
        (∑ θ ∈ cube P F, Real.exp (t*(avg (F p) B - f (push P p x θ)))) ≤
          Real.exp (t*(avg (F p) B-B x)) * E := by
      have hb := mul_le_mul_of_nonneg_left (ih (h.tail hp hx) hn)
        (Real.exp_pos (t*(avg (F p) B-B x))).le
      apply le_trans _ hb
      rw [mul_sum]
      refine sum_le_sum fun θ _ => ?_
      rw [← Real.exp_add]
      change Real.exp _ ≤ Real.exp (_ + t*(B x-f (push P p x θ)))
      exact le_of_eq (congrArg _ (by ring))
    have hs := one_coord hp' B t (d := c p) (fun _ hx _ hy => h.head hp hn hx hy)
    rw [cube_avg hp,cube_sum hp]
    apply (sum_le_sum hx).trans
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right hs he).trans_eq
    rw [cube_card hp,Nat.cast_mul,sum_insert hp,
      show t^2*(c p^2+∑ q ∈ P,c q^2)/2 =
        t^2*c p^2/2 + t^2*(∑ q ∈ P,c q^2)/2 by ring,Real.exp_add]
    unfold E
    ring
end

section
variable {f : Choice P → ℝ}

/-- Lower tail with free exponential parameter. -/
theorem Changes.lower (h : Changes P F f c) (ht : 0 ≤ t) :
    (↑((cube P F).filter (fun θ => d ≤ avg (cube P F) f - f θ)).card:ℝ) *
      Real.exp (t*d) ≤
      (cube P F).card * Real.exp (t^2 * (∑ p ∈ P, c p ^ 2) / 2) := by
  by_cases he : (cube P F).Nonempty
  · apply le_trans _ (h.mgf he t)
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun θ => d ≤ avg (cube P F) f - f θ) (cube P F))
      (fun _ _ _ => (Real.exp_pos _).le))
    exact sum_le_sum fun _ hθ => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (mem_filter.mp hθ).2 ht)
  · simp [not_nonempty_iff_eq_empty.mp he]

theorem exp_two (r : ℕ) : (2:ℝ)^r ≤ Real.exp r := by
  rw [← mul_one (r:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

theorem factor {V : ℝ} (hd : 0 < d) (hV : 2*(r:ℝ)*V ≤ d^2) :
    (2*(r:ℝ)/d)^2 * V/2 + r ≤ 2*r/d*d := by
  have h := mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg r : (0:ℝ) ≤ r)
  field_simp
  linarith

theorem Changes.bits (h : Changes P F f c) (hd : 0 < d)
    (hs : 2*(r:ℝ)*(∑ p ∈ P, c p ^ 2) ≤ d^2) :
    ((cube P F).filter (fun θ => d ≤ avg (cube P F) f - f θ)).card * 2^r ≤
      (cube P F).card := by
  let t : ℝ := 2*r/d
  let W := (cube P F).filter (fun θ => d ≤ avg (cube P F) f - f θ)
  let V := ∑ p ∈ P, c p ^ 2
  have ht : 0 ≤ t := div_nonneg (by positivity) hd.le
  have he : (2:ℝ)^r * Real.exp (t^2*V/2) ≤ Real.exp (t*d) := by
    apply (mul_le_mul_of_nonneg_right (exp_two r) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,add_comm]
    exact Real.exp_le_exp.mpr (factor hd hs)
  have hb : (W.card:ℝ)*2^r ≤ (cube P F).card := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (t^2*V/2))
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans (h.lower ht)
  exact_mod_cast hb

theorem Changes.half (h : Changes P F f c) (hd : 0 < d)
    (hs : 2*(r:ℝ)*(∑ p ∈ P, c p ^ 2) ≤ d^2)
    (hm : 2*d * (cube P F).card ≤ ∑ θ ∈ cube P F, f θ) :
    ((cube P F).filter (fun θ => f θ < d)).card * 2^r ≤ (cube P F).card := by
  by_cases he : (cube P F).Nonempty
  · apply le_trans _ (h.bits hd hs)
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro θ hθ
    obtain ⟨hθ,hf⟩ := mem_filter.mp hθ
    have ha : 2*d ≤ avg (cube P F) f :=
      (le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr he))).mpr hm
    exact mem_filter.mpr ⟨hθ,by linarith⟩
  · simp [not_nonempty_iff_eq_empty.mp he]
end

section
/-- A finite list, with one local test per item and coordinate. -/
structure Sheet (α : Type*) where
  items : Finset α
  ok : α → ℕ → ℕ → Prop

variable {A : Sheet α} {value prior : ℕ → ℕ}

def Sheet.pass (A : Sheet α) (P : Finset ℕ) (value : ℕ → ℕ) :=
  A.items.filter (fun x => ∀ p ∈ P, A.ok x p (value p))

def Sheet.bad (A : Sheet α) (p y : ℕ) :=
  A.items.filter (fun x => ¬ A.ok x p y)

def Sheet.factor (A : Sheet α) (F : ℕ → Finset ℕ) (x : α) (p : ℕ) :=
  (F p).filter (fun y => A.ok x p y)

def Sheet.score (A : Sheet α) (prior : ℕ → ℕ) (θ : Choice P) : ℝ :=
  (A.pass P (extend θ prior)).card

theorem Sheet.change_one (A : Sheet α) {p : ℕ} {θ ψ : Choice P} (prior : ℕ → ℕ)
    (he : ∀ q, ∀ hq : q ∈ P, p ≠ q → θ q hq = ψ q hq) :
    A.pass P (extend θ prior) ⊆ A.pass P (extend ψ prior) ∪ A.bad p (extend ψ prior p) := by
  intro x hx
  obtain ⟨hx,hθ⟩ := mem_filter.mp hx
  by_cases h : A.ok x p (extend ψ prior p)
  · refine mem_union_left _ (mem_filter.mpr ⟨hx,?_⟩)
    intro q hq
    by_cases hh : p = q
    · exact hh ▸ h
    have h' := hθ q hq
    rw [extend_mem prior hq, he q hq hh] at h'
    rw [extend_mem prior hq]
    exact h'
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)

/-- Bounding the items rejected by each single value suffices. Count
only the loss in the direction of the change. -/
theorem Sheet.changes (A : Sheet α) (prior : ℕ → ℕ)
    (h : ∀ p ∈ P, ∀ y ∈ F p, ((A.bad p y).card : ℝ) ≤ c p) :
    Changes P F (A.score prior) c := by
  intro p hp θ hθ ψ hψ he
  have hu := (card_le_card (A.change_one prior he)).trans (card_union_le _ _)
  rw [extend_mem prior hp] at hu
  refine le_trans ?_ (h p hp _ (mem_pi.mp hψ p hp))
  rw [sub_le_iff_le_add,add_comm]
  unfold score
  exact_mod_cast hu

theorem Sheet.pass_fiber (A : Sheet α) (prior : ℕ → ℕ) (x : α) :
    ((cube P F).filter fun θ => ∀ p ∈ P, A.ok x p (extend θ prior p)) =
      cube P (A.factor F x) := by
  ext θ
  rw [mem_filter,mem_pi,mem_pi]
  constructor
  · rintro ⟨hθ,h⟩ p hp
    have hh := h p hp
    rw [extend_mem prior hp] at hh
    exact mem_filter.mpr ⟨hθ p hp,hh⟩
  · intro h
    refine ⟨fun p hp => (mem_filter.mp (h p hp)).1,?_⟩
    intro p hp
    rw [extend_mem prior hp]
    exact (mem_filter.mp (h p hp)).2

/-- An exact unnormalized mean, computed using only local counts. -/
theorem Sheet.score_sum (A : Sheet α) (P : Finset ℕ) (F : ℕ → Finset ℕ)
    (prior : ℕ → ℕ) :
    (∑ θ ∈ cube P F, A.score prior θ) =
      ∑ x ∈ A.items, ∏ p ∈ P, ((A.factor F x p).card:ℝ) := by
  unfold score pass
  simp_rw [← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_boole, A.pass_fiber, cube, card_pi, Nat.cast_prod]
end

section
def missed (P : Finset ℕ) (F : ℕ → Finset ℕ) (prior : ℕ → ℕ)
    (event : (ℕ → ℕ) → Prop) :=
  (cube P F).filter (fun θ => ¬event (extend θ prior))

theorem mem_missed {prior : ℕ → ℕ} {event : (ℕ → ℕ) → Prop} {θ : Choice P} :
    θ ∈ missed P F prior event ↔ θ ∈ cube P F ∧ ¬event (extend θ prior) := mem_filter

/-- The complement of the named event occupies at most a proportion
2^(-r) of the product of the permitted coordinate sets. -/
def Likely (P : Finset ℕ) (F : ℕ → Finset ℕ) (prior : ℕ → ℕ)
    (event : (ℕ → ℕ) → Prop) (r : ℕ) : Prop :=
  (missed P F prior event).card * 2^r ≤ (cube P F).card

/-- Sufficient input for a finite list to retain at least d items. -/
structure Sheet.Budget (A : Sheet α) (P : Finset ℕ) (F : ℕ → Finset ℕ)
    (d : ℝ) (r : ℕ) : Prop where
  pos : 0 < d
  mass : 2*d * (cube P F).card ≤ ∑ x ∈ A.items, ∏ p ∈ P, ((A.factor F x p).card:ℝ)
  bounds : ∃ c : ℕ → ℝ,
    (∀ p ∈ P, ∀ y ∈ F p, ((A.bad p y).card : ℝ) ≤ c p) ∧
    2 * (r:ℝ) * (∑ p ∈ P, c p ^ 2) ≤ d^2

variable {A : Sheet α} {prior : ℕ → ℕ}

theorem Sheet.Budget.of_factors {a : ℕ → ℝ}
    (hd : 0 < d) (ha : ∀ p ∈ P, 0 ≤ a p)
    (hx : ∀ x ∈ A.items, ∀ p ∈ P,
      a p * (F p).card ≤ ((A.factor F x p).card:ℝ))
    (hm : 2*d ≤ A.items.card * ∏ p ∈ P, a p)
    (hb : ∀ p ∈ P, ∀ y ∈ F p, ((A.bad p y).card : ℝ) ≤ c p)
    (hs : 2 * (r:ℝ) * (∑ p ∈ P, c p ^ 2) ≤ d^2) :
    A.Budget P F d r := by
  refine ⟨hd,?_,c,hb,hs⟩
  apply (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans
  rw [mul_assoc,cube,card_pi,Nat.cast_prod,← prod_mul_distrib,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x h => prod_le_prod₀
    (fun p hp => mul_nonneg (ha p hp) (Nat.cast_nonneg _)) (hx x h)

theorem Sheet.Budget.likely (h : A.Budget P F d r) (prior : ℕ → ℕ) :
    Likely P F prior (fun value => d ≤ ((A.pass P value).card:ℝ)) r := by
  obtain ⟨hd,hm,c,hb,hs⟩ := h
  rw [← A.score_sum P F prior] at hm
  unfold Likely missed
  simp only [not_le]
  exact (A.changes prior hb).half hd hs hm

variable {event goal : (ℕ → ℕ) → Prop}

theorem Likely.weaken (h : Likely P F prior event r)
    (hi : ∀ θ ∈ cube P F, event (extend θ prior) → goal (extend θ prior)) :
    Likely P F prior goal r := by
  apply le_trans _ h
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro θ hθ
  obtain ⟨hθ,hg⟩ := mem_missed.mp hθ
  exact mem_missed.mpr ⟨hθ,fun h => hg (hi θ hθ h)⟩

theorem Likely.all {I : Finset ι} {E : ι → (ℕ → ℕ) → Prop} {u : ℕ}
    (hi : I.card ≤ 2^u) (h : ∀ i ∈ I, Likely P F prior (E i) (r+u)) :
    Likely P F prior (fun value => ∀ i ∈ I, E i value) r := by
  let B (i : ι) := missed P F prior (E i)
  have hu : missed P F prior (fun value => ∀ i ∈ I, E i value) ⊆ I.biUnion B := by
    intro θ hθ
    obtain ⟨hθ,hn⟩ := mem_missed.mp hθ
    push Not at hn
    obtain ⟨i,hx,hf⟩ := hn
    exact mem_biUnion.mpr ⟨i,hx,mem_missed.mpr ⟨hθ,hf⟩⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := u))
  rw [Nat.mul_assoc,← pow_add]
  apply (Nat.mul_le_mul_right _ ((card_le_card hu).trans card_biUnion_le)).trans
  rw [sum_mul]
  apply (sum_le_sum (s := I) (fun i h' => show (B i).card * 2^(r+u) ≤ (cube P F).card
    from h i h')).trans
  rw [sum_const,smul_eq_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ hi

theorem lists {D : ι → Type*} {I : Finset ι}
    {L : ∀ i, Sheet (D i)} {aim : ι → ℝ} {u : ℕ}
    (hi : I.card ≤ 2^u) (h : ∀ i ∈ I, (L i).Budget P F (aim i) (r+u))
    (prior : ℕ → ℕ) :
    Likely P F prior (fun value => ∀ i ∈ I, aim i ≤ ((L i).pass P value).card) r :=
  Likely.all hi (fun i hx => (h i hx).likely prior)
end

theorem transpose (A B : Finset α) (R : α → α → Prop) [∀ x y, Decidable (R x y)] :
    (∑ x ∈ A, (B.filter (R x)).card) =
      ∑ y ∈ B, (A.filter (fun x => R x y)).card := by
  simp_rw [card_filter]
  rw [sum_comm]

section
variable {W : Finset ℕ} {prior : ℕ → ℕ} {event goal : (ℕ → ℕ) → Prop}

theorem Likely.both (h : Likely P F prior event (r+1))
    (hg : Likely P F prior goal (r+1)) :
    Likely P F prior (fun value => event value ∧ goal value) r := by
  have hs : missed P F prior (fun value => event value ∧ goal value) ⊆
      missed P F prior event ∪ missed P F prior goal := by
    intro θ hθ
    obtain ⟨hθ,hn⟩ := mem_missed.mp hθ
    by_cases he : event (extend θ prior)
    · exact mem_union_right _ (mem_missed.mpr ⟨hθ,fun hh => hn ⟨he,hh⟩⟩)
    · exact mem_union_left _ (mem_missed.mpr ⟨hθ,he⟩)
  apply (Nat.mul_le_mul_right _ ((card_le_card hs).trans (card_union_le ..))).trans
  unfold Likely at h hg
  rw [pow_succ,←Nat.mul_assoc] at h hg
  rw [Nat.add_mul]
  omega

end
end
end GN06.Translate.Bounded
