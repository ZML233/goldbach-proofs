import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.TranslateGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.LineSieve

/-!
Finite bounded differences for a product of allowed residue sets.
The first family of lists is fixed. The second may depend on all
coordinates chosen in the first stage. The final event is imposed
on exactly the common residue vector used by the translation sieve.
-/

namespace GN06.Translate.Bounded
open Finset GN06.Segments GN06.Translate.Bounds GN06.Translate.Supply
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

section
variable {W : Finset ℕ} {prior : ℕ → ℕ} {θ ψ : Choice P}
  {event : (ℕ → ℕ) → Prop}

/-- Fix the already chosen coordinates, with all other factors unchanged. -/
def freeze (W : Finset ℕ) (F : ℕ → Finset ℕ) (value : ℕ → ℕ) (p : ℕ) :=
  if p ∈ W then {value p} else F p

def width (P W : Finset ℕ) (F : ℕ → Finset ℕ) :=
  ∏ p ∈ P, if p ∈ W then 1 else (F p).card

theorem freeze_card (P W : Finset ℕ) (F : ℕ → Finset ℕ) (value : ℕ → ℕ) :
    (cube P (freeze W F value)).card = width P W F := by
  rw [cube,card_pi,width]
  apply prod_congr rfl
  intro p _
  unfold freeze
  split <;> simp

theorem mem_freeze (hθ : θ ∈ cube P F) :
    ψ ∈ cube P (freeze W F (extend θ prior)) ↔
      ψ ∈ cube P F ∧ ∀ p ∈ W, extend ψ prior p = extend θ prior p := by
  constructor
  · intro h
    constructor
    · apply mem_pi.mpr
      intro p hp
      have hx := mem_pi.mp h p hp
      by_cases hw : p ∈ W
      · rw [freeze, ite_eq_left hw,mem_singleton,extend_mem prior hp] at hx
        rw [hx]
        exact mem_pi.mp hθ p hp
      · rwa [freeze, ite_eq_right hw] at hx
    · intro p hw
      by_cases hp : p ∈ P
      · have hx := mem_pi.mp h p hp
        rw [freeze,ite_eq_left hw,mem_singleton] at hx
        rw [extend_mem prior hp]
        exact hx
      · simp [extend,hp]
  · rintro ⟨h,hf⟩
    apply mem_pi.mpr
    intro p hp
    unfold freeze
    split
    · rename_i hw
      have hx := hf p hw
      rw [extend_mem prior hp] at hx
      exact mem_singleton.mpr hx
    · exact mem_pi.mp h p hp

theorem transpose (A B : Finset α) (R : α → α → Prop) [∀ x y, Decidable (R x y)] :
    (∑ x ∈ A, (B.filter (R x)).card) =
      ∑ y ∈ B, (A.filter (fun x => R x y)).card := by
  simp_rw [card_filter]
  rw [sum_comm]

theorem missed_fibers (W P : Finset ℕ) (F : ℕ → Finset ℕ) (prior : ℕ → ℕ)
    (event : (ℕ → ℕ) → Prop) :
    (∑ θ ∈ cube P F, (missed P (freeze W F (extend θ prior)) prior event).card) =
      (missed P F prior event).card * width P W F := by
  let R (θ ψ : Choice P) := ∀ p ∈ W, extend ψ prior p = extend θ prior p
  have hl (θ : Choice P) (hθ : θ ∈ cube P F) :
      missed P (freeze W F (extend θ prior)) prior event =
        (missed P F prior event).filter (R θ) := by
    ext ψ
    rw [mem_missed,mem_freeze hθ,mem_filter,mem_missed]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  have hr (ψ : Choice P) (hψ : ψ ∈ missed P F prior event) :
      ((cube P F).filter fun θ => R θ ψ) = cube P (freeze W F (extend ψ prior)) := by
    ext θ
    rw [mem_filter,mem_freeze (mem_missed.mp hψ).1]
    exact and_congr_right (fun _ => ⟨fun h p hp => (h p hp).symm,fun h p hp => (h p hp).symm⟩)
  rw [sum_congr rfl (fun θ hθ => congrArg card (hl θ hθ)), transpose _ _ R]
  rw [sum_congr rfl (fun ψ hψ => (congrArg card (hr ψ hψ)).trans (freeze_card ..))]
  rw [sum_const,smul_eq_mul]

theorem Likely.unfreeze (W : Finset ℕ)
    (h : ∀ θ ∈ cube P F, Likely P (freeze W F (extend θ prior)) prior event r) :
    Likely P F prior event r := by
  by_cases hn : (cube P F).Nonempty
  · obtain ⟨θ,hθ⟩ := hn
    have hw : 0 < width P W F := by
      rw [← freeze_card P W F (extend θ prior)]
      exact card_pos.mpr ⟨θ,(mem_freeze hθ).mpr ⟨hθ,fun _ _ => rfl⟩⟩
    unfold Likely at h ⊢
    have hh := sum_le_sum (s := cube P F) h
    rw [← sum_mul,missed_fibers,Nat.mul_right_comm] at hh
    simp_rw [freeze_card,sum_const,smul_eq_mul] at hh
    exact Nat.le_of_mul_le_mul_right hh hw
  · simp [Likely,missed,not_nonempty_iff_eq_empty.mp hn]
end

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

def Depends (W : Finset ℕ) (event : (ℕ → ℕ) → Prop) : Prop :=
  ∀ v w : ℕ → ℕ, (∀ p ∈ W, v p = w p) → event v → event w

/-- The second list family may be chosen after observing the low
coordinates. The conditional bound is needed only on successful fibers. -/
theorem Likely.staged (h : Likely P F prior event (r+1)) (hd : Depends W event)
    (hg : ∀ θ ∈ cube P F, event (extend θ prior) →
      Likely P (freeze W F (extend θ prior)) prior goal (r+1)) :
    Likely P F prior (fun value => event value ∧ goal value) r := by
  have hi : Likely P F prior (fun value => event value → goal value) (r+1) := by
    apply Likely.unfreeze W
    intro θ hθ
    by_cases he : event (extend θ prior)
    · exact (hg θ hθ he).weaken (fun _ _ hgoal _ => hgoal)
    · have hm : missed P (freeze W F (extend θ prior)) prior
          (fun value => event value → goal value) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ψ hψ
        obtain ⟨hψ,hn⟩ := mem_missed.mp hψ
        exact hn (fun hp => False.elim (he (hd _ _ ((mem_freeze hθ).mp hψ).2 hp)))
      simp [Likely,hm]
  exact (h.both hi).weaken (fun _ _ hx => ⟨hx.1,hx.2 hx.1⟩)

/-- Product of the admissible local factors after reserving the endpoints. -/
def permits (R : Finset ℤ) (p : ℕ) := range p \ banned R p

theorem Likely.required {R : Finset ℤ} (hb : 0 < b) (hg : 2 ≤ g)
    (hj : beginAt b g ≤ j) (hm : ∀ p ≤ cut b j, p.Prime → p ∣ M)
    (hr : R.card ≤ 4) (h : Likely (tested b j M) (permits R) prior event 1) :
    Required b j M g prior R event := by
  let P := tested b j M
  let E := eligible b j M prior R event
  let A := cube P (permits R)
  let L := missed P (permits R) prior event
  have hsub : A ⊆ E ∪ L := by
    intro θ hθ
    by_cases he : event (extend θ prior)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hθ,fun hf => (mem_filter.mp hf).2 he⟩)
    · exact mem_union_right _ (mem_missed.mpr ⟨hθ,he⟩)
  apply Grid.required_conditional hb hg hj hm prior R hr event
  change A.card ≤ 2*E.card
  have hl : L.card*2^1 ≤ A.card := h
  have hu := (card_le_card hsub).trans (card_union_le ..)
  omega

theorem Likely.required_full {R : Finset ℤ} (hb : 0 < b) (hg : 2 ≤ g)
    (hj : beginAt b g ≤ j) (hm : ∀ p ≤ cut b j, p.Prime → p ∣ M)
    (hr : R.card ≤ 4) (h : Likely (tested b j M) range prior event (64*j+1)) :
    Required b j M g prior R event :=
  required_of_few_bad hb hg hj hm prior R hr event h
end

section
variable {a n : ℕ} {G : Finset ℕ}

/-- The finite square-reciprocal tail already includes the logarithmic
saving. The only input on primes is the elementary primorial estimate. -/
theorem reciprocal_slice (ha : 0 < a)
    (hp : ∀ p ∈ G, p.Prime ∧ 2^a ≤ p ∧ p < 2^(a+1)) :
    (∑ p ∈ G, ((p:ℝ)⁻¹)^2) ≤ 4 / ((a:ℝ)*2^a) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hc : (a:ℝ)*G.card ≤ 4*2^a := by exact_mod_cast Dyadic.slice_card hp
  have hs (p : ℕ) (h : p ∈ G) : ((p:ℝ)⁻¹)^2 ≤ ((2:ℝ)^a)⁻¹^2 := by
    have h' : (2:ℝ)^a ≤ p := by exact_mod_cast (hp p h).2.1
    have hi : (p:ℝ)⁻¹ ≤ ((2:ℝ)^a)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h'
    exact pow_le_pow_left₀ (by positivity) hi 2
  apply (sum_le_sum hs).trans
  rw [sum_const,nsmul_eq_mul]
  field_simp
  linarith

theorem reciprocal_range (ha : 0 < a)
    (hp : ∀ p ∈ G, p.Prime ∧ 2^a ≤ p ∧ p < 2^(a+n)) :
    (∑ p ∈ G, ((p:ℝ)⁻¹)^2) ≤ 8 / ((a:ℝ)*2^a) := by
  induction n generalizing a G with
  | zero =>
    have he : G = ∅ := eq_empty_iff_forall_notMem.mpr fun p h =>
      (Nat.not_lt.mpr (hp p h).2.1) (hp p h).2.2
    rw [he,sum_empty]
    positivity
  | succ n ih =>
    let L := G.filter (fun p => p < 2^(a+1))
    let H := G.filter (fun p => ¬p < 2^(a+1))
    have hl : (∑ p ∈ L, ((p:ℝ)⁻¹)^2) ≤ 4 / ((a:ℝ)*2^a) := by
      apply reciprocal_slice ha
      intro p h
      obtain ⟨h,hp'⟩ := mem_filter.mp h
      exact ⟨(hp p h).1,(hp p h).2.1,hp'⟩
    have hh : (∑ p ∈ H, ((p:ℝ)⁻¹)^2) ≤ 8 / ((↑(a+1):ℝ)*2^(a+1)) := by
      apply ih (Nat.succ_pos a)
      intro p h
      obtain ⟨h,hp'⟩ := mem_filter.mp h
      rw [show a+1+n=a+n.succ by omega]
      exact ⟨(hp p h).1,Nat.le_of_not_lt hp',(hp p h).2.2⟩
    have he := (sum_filter_add_sum_filter_not G (fun p => p < 2^(a+1))
      (fun p => ((p:ℝ)⁻¹)^2)).symm
    rw [he]
    apply (add_le_add hl hh).trans
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    linarith

theorem prime_squares (ha : 0 < a)
    (hp : ∀ p ∈ G, p.Prime ∧ 2^a ≤ p) :
    (∑ p ∈ G, ((p:ℝ)⁻¹)^2) ≤ 8 / ((a:ℝ)*2^a) := by
  apply reciprocal_range (n := G.sup id) ha
  intro p h
  exact ⟨(hp p h).1,(hp p h).2,(show p ≤ G.sup id from le_sup (f := id) h).trans_lt
    ((Nat.le_add_left _ a).trans_lt Nat.lt_two_pow_self)⟩
end

section
variable {a : ℕ} {G : Finset ℕ} {L : ℝ}

def exposure (G : Finset ℕ) (d L : ℝ) (p : ℕ) :=
  if p ∈ G then d*L*(p:ℝ)⁻¹ else 0

theorem exposure_cost (ha : 0 < a) (hG : G ⊆ P)
    (hp : ∀ p ∈ G, p.Prime ∧ 2^a ≤ p)
    (hr : 16*(r:ℝ)*L^2 ≤ a*2^a) :
    2 * (r:ℝ) * (∑ p ∈ P, exposure G d L p ^ 2) ≤ d^2 := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have he : (∑ p ∈ P, exposure G d L p ^ 2) =
      (d*L)^2 * ∑ p ∈ G, ((p:ℝ)⁻¹)^2 := by
    rw [← sum_subset hG]
    · rw [mul_sum]
      exact sum_congr rfl fun p h => by rw [exposure,ite_eq_left h,mul_pow]
    · intro p _ h
      rw [exposure,ite_eq_right h]
      simp
  rw [he]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (prime_squares ha hp) (sq_nonneg (d*L)))
    (by positivity : (0:ℝ) ≤ 2*r)).trans
  have hx := mul_le_mul_of_nonneg_right hr (sq_nonneg d)
  field_simp
  linarith

/-- At the low stage the logarithmic factor absorbs an arbitrary fixed
multiple of the new exponent. Increase u at fixed b, then increase j. -/
theorem low_exponent {u C : ℕ} (hl : 16*(C:ℝ)*L^2 ≤ 2^u)
    (hr : r ≤ C*cost j) : 16*(r:ℝ)*L^2 ≤ (↑(j+u):ℝ)*2^(j+u) := by
  have hr' : (r:ℝ) ≤ C*((j:ℝ)*2^j) := by exact_mod_cast hr
  calc
    _ ≤ 16*((C:ℝ)*(j*2^j))*L^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by norm_num)) (sq_nonneg _)
    _ = (j*2^j:ℝ)*(16*C*L^2) := by ring
    _ ≤ (j*2^j:ℝ)*2^u := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ _ := by
      rw [Nat.cast_add,pow_add,mul_assoc (j:ℝ)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity)

theorem low_primes {u : ℕ} (hb : 0 < b) (hj : b*2^u ≤ j) {p : ℕ}
    (hm : ∀ q ≤ cut b j, q.Prime → q ∣ M) (hp : p ∈ tested b j M) :
    p.Prime ∧ 2^(j+u) ≤ p := by
  obtain ⟨hpr,_,hn⟩ := mem_tested.mp hp
  have hh : 2^(j+u) ≤ cut b j := by
    rw [cut,Nat.le_div_iff_mul_le hb,pow_add]
    exact (show 2^j*2^u*b = b*2^u*2^j by ac_rfl).trans_le (Nat.mul_le_mul_right _ hj)
  exact ⟨hpr,hh.trans (le_of_not_ge fun h => hn (hm p h hpr))⟩
end

section
variable {a n : ℕ} {G : Finset ℕ}

def price (G : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ G then 1 + 6/(p:ℝ) else 1

theorem price_pos (G : Finset ℕ) (p : ℕ) : 0 < price G p := by
  unfold price
  split <;> positivity

theorem price_total (ha : 0 < a) (hG : G ⊆ P)
    (hp : ∀ p ∈ G, p.Prime ∧ 2^a ≤ p ∧ p < 2^(2^n*a)) :
    (∏ p ∈ P, price G p) ≤ 2^(48*n) := by
  have h := LineSieve.budget_blocks (B := fun _ => range 3) (K := 3) ha hp
    (fun _ _ => by rw [card_range])
  have hq : (∏ p ∈ G, (1 + 6/(p:ℚ))) ≤ 2^(48*n) := by
    apply le_trans _ h
    unfold Dyadic.budget
    refine prod_le_prod₀ (fun _ _ => by positivity) ?_
    intro p _
    rw [Dyadic.rate,card_range]
    norm_num
    exact le_of_eq (by ring)
  have hr := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hr
  rw [← prod_subset hG (fun p _ h => by rw [price,ite_eq_right h])]
  exact (prod_congr rfl (fun p h => show price G p = 1+6/(p:ℝ) by rw [price,ite_eq_left h])).trans_le hr

/-- At most four pre-reserved classes and four states per item.
The loss per coordinate is bounded by the reciprocal of 1 + 6/p. -/
theorem local_mass {p f v : ℕ} (hp : 24 ≤ p) (hf : p ≤ f+4) (hv : f ≤ v+4) :
    (f:ℝ) ≤ (v:ℝ)*(1+6/(p:ℝ)) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hv' : (f:ℝ) ≤ v+4 := by exact_mod_cast hv
  have hl : 4*(p:ℝ) ≤ 6*v := by exact_mod_cast (show 4*p ≤ 6*v by omega)
  field_simp
  linarith [mul_le_mul_of_nonneg_right hv' hp'.le]
end

section
variable {a n : ℕ} {G W : Finset ℕ} {R : Finset ℤ} {L : ℝ}

/-- A candidate can represent a single center, a pair of centers, or
any other object whose screening uses at most four signed offsets. -/
structure Pool (α : Type*) where
  items : Finset α
  marks : α → Finset ℤ
  few : ∀ x ∈ items, (marks x).card ≤ 4

def Pool.sheet (A : Pool α) (G : Finset ℕ) : Sheet α :=
  ⟨A.items, fun x p y => p ∈ G → y ∉ banned (A.marks x) p⟩

def Pool.reject (A : Pool α) (p y : ℕ) :=
  A.items.filter (fun x => y ∈ banned (A.marks x) p)

def Pool.kept (A : Pool α) (G : Finset ℕ) (value : ℕ → ℕ) :=
  A.items.filter (fun x => ∀ p ∈ G, value p ∉ banned (A.marks x) p)

theorem Pool.mem_kept {A : Pool α} {value : ℕ → ℕ} {x : α}
    (hp : ∀ p ∈ G, p.Prime) (hv : ∀ p ∈ G, value p < p) :
    x ∈ A.kept G value ↔
      x ∈ A.items ∧ ∀ p ∈ G, ∀ t ∈ A.marks x, ¬ (p:ℤ) ∣ (value p:ℤ)+t := by
  rw [kept,mem_filter]
  apply and_congr_right
  intro _
  have he (p : ℕ) (h : p ∈ G) : residue p (value p:ℤ) = value p := by
    rw [residue,Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hv p h),Int.toNat_natCast]
  constructor
  · intro hh p h
    rw [← banned_iff (hp p h),he p h]
    exact hh p h
  · intro hh p h
    have hz := (banned_iff (hp p h)).mpr (hh p h)
    rwa [he p h] at hz

theorem Pool.pass (A : Pool α) (hG : G ⊆ P) (value : ℕ → ℕ) :
    (A.sheet G).pass P value = A.kept G value := by
  ext x
  rw [Sheet.pass,kept,mem_filter,mem_filter]
  exact and_congr_right fun _ => ⟨fun h p hp => h p (hG hp) hp,fun h p _ hp => h p hp⟩

theorem remove_four {X : Finset ℤ} (hx : X.card ≤ 4) (U : Finset ℕ) (p : ℕ) :
    U.card ≤ (U \ banned X p).card + 4 := by
  have h := card_sdiff_add_card_inter U (banned X p)
  have hh := (card_le_card (inter_subset_right (s₁ := U) (s₂ := banned X p))).trans
    ((banned_card _ _).trans hx)
  omega

theorem permits_four (hr : R.card ≤ 4) (p : ℕ) : p ≤ (permits R p).card + 4 := by
  simpa only [permits,card_range] using remove_four hr (range p) p

theorem Pool.factor (A : Pool α) {x : α} (hx : x ∈ A.items) (p : ℕ)
    (hp : p ∈ G → 24 ≤ p) (hf : p ∈ G → p ≤ (F p).card+4) :
    (price G p)⁻¹ * (F p).card ≤ (((A.sheet G).factor F x p).card:ℝ) := by
  by_cases hg : p ∈ G
  · have he : (A.sheet G).factor F x p = F p \ banned (A.marks x) p := by
      ext y
      simp [sheet,Sheet.factor,hg]
    rw [he,inv_mul_le_iff₀ (price_pos G p),mul_comm,price,ite_eq_left hg]
    exact local_mass (hp hg) (hf hg) (remove_four (A.few _ hx) _ p)
  · simp [sheet,Sheet.factor,hg,price]

theorem Pool.impact (A : Pool α)
    (h : ∀ p ∈ G, ∀ y ∈ F p, ((A.reject p y).card:ℝ) ≤ d*L*(p:ℝ)⁻¹)
    (p : ℕ) (y : ℕ) (hy : y ∈ F p) :
    (((A.sheet G).bad p y).card:ℝ) ≤ exposure G d L p := by
  by_cases hg : p ∈ G
  · have he : (A.sheet G).bad p y = A.reject p y := by
      ext x
      simp [Sheet.bad,sheet,reject,hg]
    rw [he,exposure,ite_eq_left hg]
    exact h p hg y hy
  · simp [Sheet.bad,sheet,hg,exposure]
end

section
variable {a n : ℕ} {G W : Finset ℕ} {R : Finset ℤ} {L : ℝ}
  {A : Pool α} {prior : ℕ → ℕ}

/-- A common band of active prime coordinates. The other coordinates
can be fixed or free, and the same product space can be used at both stages. -/
structure Band (P G : Finset ℕ) (F : ℕ → Finset ℕ) (a n : ℕ) : Prop where
  large : 5 ≤ a
  subset : G ⊆ P
  primes : ∀ p ∈ G, p.Prime ∧ 2^a ≤ p ∧ p < 2^(2^n*a)
  left : ∀ p ∈ G, p ≤ (F p).card + 4

theorem Band.mass (h : Band P G F a n) (hd : 0 < d)
    (hm : 2*d*2^(48*n) ≤ (A.items.card:ℝ)) :
    2*d ≤ A.items.card * ∏ p ∈ P, (price G p)⁻¹ := by
  have ht := price_total (by have := h.large; omega : 0 < a) h.subset h.primes
  rw [prod_inv_distrib,← div_eq_mul_inv]
  exact (le_div_iff₀ (prod_pos (fun p _ => price_pos G p))).mpr
    ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*d)).trans hm)

theorem Band.budget (h : Band P G F a n) (hd : 0 < d)
    (hm : 2*d*2^(48*n) ≤ (A.items.card:ℝ))
    (hi : ∀ p ∈ G, ∀ y ∈ F p, ((A.reject p y).card:ℝ) ≤ d*L*(p:ℝ)⁻¹)
    (hr : 16*(r:ℝ)*L^2 ≤ a*2^a) :
    (A.sheet G).Budget P F d r := by
  have ha := h.large
  refine Sheet.Budget.of_factors hd (fun p _ => (inv_pos.mpr (price_pos G p)).le)
    ?_ (h.mass hd hm) (fun p _ y hy => A.impact hi p y hy)
    (exposure_cost (by omega : 0 < a) h.subset
      (fun p hp => ⟨(h.primes p hp).1,(h.primes p hp).2.1⟩) hr)
  intro x hx p _
  apply A.factor hx p _ (h.left p)
  intro hp
  exact (by decide : 24 ≤ 2^5).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans (h.primes p hp).2.1)

theorem Band.tail (h : Band P G F a n) (hd : 0 < d)
    (hm : 2*d*2^(48*n) ≤ (A.items.card:ℝ))
    (hi : ∀ p ∈ G, ∀ y ∈ F p, ((A.reject p y).card:ℝ) ≤ d*L*(p:ℝ)⁻¹)
    (hr : 16*(r:ℝ)*L^2 ≤ a*2^a) (prior : ℕ → ℕ) :
    Likely P F prior (fun value => d ≤ ((A.kept G value).card:ℝ)) r := by
  apply ((h.budget hd hm hi hr).likely prior).weaken
  intro θ _ hθ
  rwa [A.pass h.subset] at hθ

/-- List-specific inputs remaining after the common prime-band bounds. -/
structure Pool.Size (A : Pool α) (G : Finset ℕ) (F : ℕ → Finset ℕ)
    (n : ℕ) (L d : ℝ) : Prop where
  pos : 0 < d
  mass : 2*d*2^(48*n) ≤ (A.items.card:ℝ)
  impact : ∀ p ∈ G, ∀ y ∈ F p, ((A.reject p y).card:ℝ) ≤ d*L*(p:ℝ)⁻¹

theorem Band.lists {D : ι → Type*} {I : Finset ι}
    {S : ∀ i, Pool (D i)} {aim : ι → ℝ} {u : ℕ}
    (h : Band P G F a n) (hi : I.card ≤ 2^u)
    (hh : ∀ i ∈ I, (S i).Size G F n L (aim i))
    (hr : 16*(↑(r+u):ℝ)*L^2 ≤ a*2^a) (prior : ℕ → ℕ) :
    Likely P F prior (fun value => ∀ i ∈ I, aim i ≤ ((S i).kept G value).card) r := by
  apply Likely.all hi
  intro i hx
  exact h.tail (hh i hx).pos (hh i hx).mass (hh i hx).impact hr prior
end

section
variable {u H C : ℕ} {R : Finset ℤ} {L : ℝ}

def early (P : Finset ℕ) (j : ℕ) := P.filter (fun p => p < 2^(500*j))
def late (P : Finset ℕ) (j : ℕ) := P \ early P j

theorem early_band (hb : 0 < b) (hj : 8 ≤ j) (hu : b*2^u ≤ j)
    (hm : ∀ p ≤ cut b j, p.Prime → p ∣ M) (hr : R.card ≤ 4) :
    Band (tested b j M) (early (tested b j M) j) (permits R) (j+u) 9 := by
  refine ⟨by omega,filter_subset ..,?_,fun p _ => permits_four hr p⟩
  intro p hp
  obtain ⟨h,hp'⟩ := mem_filter.mp hp
  obtain ⟨hpr,hl⟩ := low_primes hb hu hm h
  exact ⟨hpr,hl,hp'.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by norm_num; omega : 500*j ≤ 2^9*(j+u)))⟩

theorem late_band (b M : ℕ) (hj : 8 ≤ j) (hr : R.card ≤ 4) (v : ℕ → ℕ) :
    Band (tested b j M) (late (tested b j M) j)
      (freeze (early (tested b j M) j) (permits R) v) (500*j) j := by
  refine ⟨by omega,sdiff_subset,?_,?_⟩
  · intro p hp
    obtain ⟨h,hp'⟩ := mem_sdiff.mp hp
    have hl : 2^(500*j) ≤ p := Nat.le_of_not_gt (fun hh => hp' (mem_filter.mpr ⟨h,hh⟩))
    obtain ⟨hpr,hm,_⟩ := mem_tested.mp h
    refine ⟨hpr,hl,(hm.trans (cutoff_upper b hj)).trans_lt ?_⟩
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    have h1 : Bounds.width j ≤ 2^j := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    apply (Nat.mul_le_mul_left j h1).trans_lt
    rw [Nat.mul_comm j]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  · intro p hp
    rw [freeze,ite_eq_right (mem_sdiff.mp hp).2]
    exact permits_four hr p

theorem late_exponent (hj : 8 ≤ j) (hC : C ≤ copies j)
    (hr : r ≤ C*cost j) (hL : 0 ≤ L) (hu : L ≤ 2^(200*j)) :
    16*(r:ℝ)*L^2 ≤ (↑(500*j):ℝ)*2^(500*j) := by
  have hj' : j ≤ copies j := Nat.lt_two_pow_self.le
  have hr' : r ≤ 2^(3*j) := by
    apply hr.trans
    apply (Nat.mul_le_mul hC (Nat.mul_le_mul_right (copies j) hj')).trans
    unfold copies
    rw [←pow_add,←pow_add,show j+(j+j)=3*j by omega]
  have hh : (r:ℝ) ≤ 2^(3*j) := by exact_mod_cast hr'
  calc
    _ ≤ (2:ℝ)^4 * 2^(3*j) * (2^(200*j))^2 := by
      norm_num
      exact mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num))
        (pow_le_pow_left₀ hL hu _) (sq_nonneg _) (by positivity)
    _ = (2:ℝ)^(4+3*j+200*j*2) := by rw [←pow_mul,←pow_add,←pow_add]
    _ ≤ (2:ℝ)^(500*j) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (show 1 ≤ 500*j by omega))
end

section
/-- Heterogeneous finite families allow singleton centers and endpoint
pairs in a common event. -/
structure Sheets where
  Index : Type
  Item : Index → Type
  ids : Finset Index
  pool : ∀ i, Pool (Item i)
  aim : Index → ℝ

def Sheets.Good (S : Sheets) (G : Finset ℕ) (value : ℕ → ℕ) : Prop :=
  ∀ i ∈ S.ids, S.aim i ≤ ((S.pool i).kept G value).card

structure Sheets.Size (S : Sheets) (G : Finset ℕ) (F : ℕ → Finset ℕ)
    (n u : ℕ) (L : ℝ) : Prop where
  count : S.ids.card ≤ 2^u
  bounds : ∀ i ∈ S.ids, (S.pool i).Size G F n L (S.aim i)

variable {G W : Finset ℕ} {S : Sheets} {u n a : ℕ} {L : ℝ}

theorem Sheets.depends (S : Sheets) (G : Finset ℕ) : Depends G (S.Good G) := by
  intro v w he h i hi
  have hh : (S.pool i).kept G v = (S.pool i).kept G w := by
    ext x
    rw [Pool.kept,Pool.kept,mem_filter,mem_filter]
    apply and_congr_right
    intro _
    exact ⟨fun h p hp => by rw [← he p hp]; exact h p hp,
      fun h p hp => by rw [he p hp]; exact h p hp⟩
  rw [← hh]
  exact h i hi

theorem Sheets.Size.freeze_on (h : S.Size G F n u L) (hw : ∀ p ∈ G, p ∉ W)
    (v : ℕ → ℕ) : S.Size G (freeze W F v) n u L := by
  refine ⟨h.count,?_⟩
  intro i hi
  obtain ⟨hd,hm,hb⟩ := h.bounds i hi
  refine ⟨hd,hm,?_⟩
  intro p hp
  rw [freeze,ite_eq_right (hw p hp)]
  exact hb p hp

theorem Sheets.Size.likely (h : S.Size G F n u L) (hb : Band P G F a n)
    (hr : 16*(↑(r+u):ℝ)*L^2 ≤ a*2^a) (prior : ℕ → ℕ) :
    Likely P F prior (S.Good G) r :=
  hb.lists h.count h.bounds hr prior

/-- For a fixed b and fixed loss constant L, u can first be chosen
to absorb L and the exponent C, and then j made arbitrarily large. -/
structure Tuning (b j e : ℕ) (L : ℝ) : Prop where
  large : 8 ≤ j
  parameters : ∃ C u : ℕ, C ≤ copies j ∧ 2+e ≤ C*cost j ∧
    16*(C:ℝ)*L^2 ≤ 2^u ∧ b*2^u ≤ j

/-- The early lists are fixed before choosing any residues. For every
successful early assignment it suffices to supply a late family whose
success implies the desired event on the corresponding fiber. -/
def Continuation (S : Sheets) (P : Finset ℕ) (j e : ℕ) (R : Finset ℤ)
    (prior : ℕ → ℕ) (event : (ℕ → ℕ) → Prop) : Prop :=
  ∀ θ ∈ cube P (permits R), S.Good (early P j) (extend θ prior) →
    ∃ T : Sheets, T.Size (late P j) (permits R) j e (2^(200*j)) ∧
      ∀ ψ ∈ cube P (freeze (early P j) (permits R) (extend θ prior)),
        T.Good (late P j) (extend ψ prior) → event (extend ψ prior)

variable {e : ℕ} {prior : ℕ → ℕ} {event : (ℕ → ℕ) → Prop} {R : Finset ℤ}

theorem two_stages (hb : 0 < b) (h : Tuning b j e L)
    (hm : ∀ p ≤ cut b j, p.Prime → p ∣ M) (hr : R.card ≤ 4)
    (hl : S.Size (early (tested b j M) j) (permits R) 9 e L)
    (hh : Continuation S (tested b j M) j e R prior event) :
    Likely (tested b j M) (permits R) prior event 1 := by
  obtain ⟨C,u,hC,he,hL,hu⟩ := h.parameters
  have h1 := hl.likely (early_band hb h.large hu hm hr)
    (low_exponent hL he) prior
  have h2 : ∀ θ ∈ cube (tested b j M) (permits R),
      S.Good (early (tested b j M) j) (extend θ prior) →
      Likely (tested b j M)
        (freeze (early (tested b j M) j) (permits R) (extend θ prior)) prior event 2 := by
    intro θ hθ hθ'
    obtain ⟨T,hT,hgoal⟩ := hh θ hθ hθ'
    have ht := hT.freeze_on (W := early (tested b j M) j)
      (fun _ hp => (mem_sdiff.mp hp).2) (extend θ prior)
    exact (ht.likely (late_band b M h.large hr (extend θ prior))
      (late_exponent h.large hC he (by positivity) le_rfl) prior).weaken hgoal
  exact (h1.staged (S.depends _) h2).weaken (fun _ _ he' => he'.2)

theorem required (hb : 0 < b) (hg : 2 ≤ g) (hj : beginAt b g ≤ j)
    (h : Tuning b j e L) (hm : ∀ p ≤ cut b j, p.Prime → p ∣ M) (hr : R.card ≤ 4)
    (hl : S.Size (early (tested b j M) j) (permits R) 9 e L)
    (hh : Continuation S (tested b j M) j e R prior event) :
    Required b j M g prior R event :=
  Likely.required hb hg hj hm hr (two_stages hb h hm hr hl hh)
end

section
theorem Tuning.eventually (b C : ℕ) (L : ℝ) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ e ≤ C*cost j, Tuning b j e L := by
  obtain ⟨u,hu⟩ := exists_nat_gt (16*(↑(C+2):ℝ)*L^2)
  refine ⟨8+(C+2)+b*2^u,?_⟩
  intro j hj e he
  have hj' : j < copies j := Nat.lt_two_pow_self
  have hm : 0 < cost j := Nat.mul_pos (by omega) (by omega)
  refine ⟨by omega,C+2,u,by omega,?_,?_,by omega⟩
  · rw [Nat.add_mul]
    omega
  · exact hu.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := u)).le)

variable {A : Pool α} {G : Finset ℕ} {n : ℕ} {L D : ℝ}

theorem Pool.Size.of_counts (hp : ∀ p ∈ G, 0 < p) (hd : 0 < d)
    (hm : 2*d*2^(48*n) ≤ (A.items.card:ℝ))
    (hi : ∀ p ∈ G, ∀ y ∈ F p, ((A.reject p y).card:ℝ)*p ≤ d*L) :
    A.Size G F n L d := by
  refine ⟨hd,hm,?_⟩
  intro p h y hy
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (Nat.cast_pos.mpr (hp p h))).mpr (hi p h y hy)

def Pool.target (A : Pool α) (n : ℕ) : ℝ := A.items.card / (2*2^(48*n):ℝ)

/-- Direct entry for lists whose maximum single-residue loss is
bounded as a fraction of the initial number of items. -/
theorem Pool.Size.relative (hp : ∀ p ∈ G, 0 < p) (ha : A.items.Nonempty)
    (hd : D*(2*2^(48*n)) ≤ L)
    (hi : ∀ p ∈ G, ∀ y ∈ F p, ((A.reject p y).card:ℝ)*p ≤ D*A.items.card) :
    A.Size G F n L (A.target n) := by
  have hc : (0:ℝ) < A.items.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  apply of_counts hp
  · unfold target
    positivity
  · unfold target
    exact le_of_eq (by field_simp)
  · intro p h y hy
    apply (hi p h y hy).trans
    have hu := mul_le_mul_of_nonneg_right hd hc.le
    unfold target
    field_simp
    linarith

theorem Pool.Size.high (hp : ∀ p ∈ G, 0 < p) (ha : A.items.Nonempty)
    (hj : 1 ≤ j)
    (hi : ∀ p ∈ G, ∀ y ∈ F p, ((A.reject p y).card:ℝ)*p ≤ 2^(100*j)*A.items.card) :
    A.Size G F j (2^(200*j)) (A.target j) := by
  apply relative hp ha _ hi
  rw [← pow_succ',← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
end

end
end GN06.Translate.Bounded
