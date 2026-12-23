import Mathlib

/- Portions adapted from OpenAI, openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/BSD/RADCOM/C05/Law, modules Deck, AvgLimits,
   Coupling, Prefix and Polarize. See https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/RADCOM/C05/Law
   Apache License 2.0, as included in the repository LICENSE file.
   Modified for this submission. The consolidated proofs work over varying
   universes. New arguments below translate between raw arrays and probability
   weights and establish the three final order and limit statements. -/
noncomputable section
universe u v

namespace LawWeights

/-- Finite probability weights. -/
structure Deck where
  α : Type u
  [fin : Fintype α]
  w : α → ℝ
  nonneg : ∀ a, 0 ≤ w a
  sum : ∑ a, w a = 1

instance (D : Deck) : Fintype D.α := D.fin

namespace Deck

variable (D : Deck)

def avg (f : D.α → ℝ) : ℝ := ∑ a, D.w a * f a

theorem avg_congr {f g : D.α → ℝ} (h : ∀ a, f a = g a) : D.avg f = D.avg g :=
  congrArg D.avg (funext h)

@[simp] theorem avg_const (c : ℝ) : D.avg (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, D.sum, one_mul]

theorem avg_add (f g : D.α → ℝ) :
    D.avg (fun a => f a + g a) = D.avg f + D.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_neg (f : D.α → ℝ) :
    D.avg (fun a => -f a) = -D.avg f := by
  simp only [avg, mul_neg, Finset.sum_neg_distrib]

theorem avg_sub (f g : D.α → ℝ) :
    D.avg (fun a => f a - g a) = D.avg f - D.avg g := by
  simp only [sub_eq_add_neg, avg_add, avg_neg]

theorem avg_const_mul (c : ℝ) (f : D.α → ℝ) :
    D.avg (fun a => c * f a) = c * D.avg f := by
  rw [avg, avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem avg_mul_const (f : D.α → ℝ) (c : ℝ) :
    D.avg (fun a => f a * c) = D.avg f * c := by
  simpa only [mul_comm c] using D.avg_const_mul c f

theorem avg_div (f : D.α → ℝ) (c : ℝ) :
    D.avg (fun a => f a / c) = D.avg f / c := by
  simp only [div_eq_mul_inv, avg_mul_const]

theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → D.α → ℝ) :
    D.avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, D.avg (f i) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

theorem avg_le {f g : D.α → ℝ} (h : ∀ a, f a ≤ g a) : D.avg f ≤ D.avg g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (D.nonneg _)

theorem avg_nonneg {f : D.α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ D.avg f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (D.nonneg _) (h a)

theorem abs_avg (f : D.α → ℝ) : |D.avg f| ≤ D.avg (fun a => |f a|) := by
  apply abs_le'.mpr
  refine ⟨D.avg_le fun _ => le_abs_self _, ?_⟩
  rw [← avg_neg]
  exact D.avg_le fun _ => neg_le_abs _

theorem avg_pow_le (f : D.α → ℝ) (n : ℕ) :
    |D.avg f| ^ n ≤ D.avg (fun a => |f a| ^ n) := by
  refine (pow_le_pow_left₀ (abs_nonneg _) (D.abs_avg f) n).trans ?_
  exact (convexOn_pow n).map_sum_le (p := fun a => |f a|) (fun _ _ => D.nonneg _) D.sum
    (fun _ _ => Set.mem_Ici.mpr (abs_nonneg _))

theorem avg_sq_le (f : D.α → ℝ) :
    (D.avg f) ^ 2 ≤ D.avg (fun a => (f a) ^ 2) := by
  simpa only [sq_abs] using D.avg_pow_le f 2

theorem avg_mul_sq_le (f g : D.α → ℝ) :
    (D.avg (fun a => f a * g a)) ^ 2 ≤ D.avg (fun a => f a ^ 2) * D.avg (fun a => g a ^ 2) := by
  unfold avg
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun _ _ => mul_nonneg (D.nonneg _) (sq_nonneg _))
    (fun _ _ => mul_nonneg (D.nonneg _) (sq_nonneg _)) ?_
  intro i _
  exact le_of_eq (by ring)

theorem avg_add_pow_le (f g : D.α → ℝ) (n : ℕ) :
    D.avg (fun a => |f a + g a| ^ n) ≤
      2 ^ n * (D.avg (fun a => |f a| ^ n) + D.avg (fun a => |g a| ^ n)) := by
  rw [← avg_add, ← avg_const_mul]
  apply D.avg_le
  intro a
  have : |f a + g a| ≤ 2 * max |f a| |g a| := by
    rw [two_mul]
    exact (abs_add_le _ _).trans <| add_le_add (le_max_left ..) (le_max_right ..)
  refine (pow_le_pow_left₀ (abs_nonneg _) this n).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
  rcases max_choice |f a| |g a| with h|h <;> rw [h]
  · exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
  exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)

theorem avg_add_sq_le (f g : D.α → ℝ) :
    D.avg (fun a => (f a + g a) ^ 2) ≤
      4 * (D.avg (fun a => f a ^ 2) + D.avg (fun a => g a ^ 2)) := by
  simpa only [sq_abs, show (2:ℝ)^2 = 4 by norm_num] using D.avg_add_pow_le f g 2

end Deck

end LawWeights

namespace LawWeights.Deck

open Filter Topology

variable {ι : Type*} (l : Filter ι) (D : ι → Deck)

/-- Convergence to zero in second mean. -/
def Tiny (f : ∀ i, (D i).α → ℝ) : Prop :=
  Tendsto (fun i => (D i).avg fun a => f i a ^ 2) l (𝓝 0)

/-- Bounded in second mean. -/
def Bdd (f : ∀ i, (D i).α → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l, ((D i).avg fun a => f i a ^ 2) ≤ C

/-- All moments bounded. -/
def Moments (f : ∀ i, (D i).α → ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ i in l, ((D i).avg fun a => |f i a| ^ n) ≤ C

theorem small_zero : Tiny l D (fun _ _ => 0) := by
  simpa [Tiny] using tendsto_const_nhds (x := (0:ℝ)) (f := l)

theorem moments_const (c : ℝ) : Moments l D (fun _ _ => c) :=
  fun n => ⟨|c| ^ n, .of_forall fun i => ((D i).avg_const _).le⟩

variable {l D} {f g h : ∀ i, (D i).α → ℝ}

theorem Tiny.congr (hf : Tiny l D f) (he : ∀ i a, f i a = g i a) : Tiny l D g :=
  (show f = g from funext fun i => funext (he i)) ▸ hf

theorem Moments.congr (hf : Moments l D f) (he : ∀ i a, f i a = g i a) : Moments l D g :=
  (show f = g from funext fun i => funext (he i)) ▸ hf

theorem Moments.bdd (hf : Moments l D f) : Bdd l D f := by
  simpa only [Bdd, sq_abs] using hf 2

theorem Tiny.bdd (hf : Tiny l D f) : Bdd l D f :=
  ⟨1, hf.eventually (ge_mem_nhds zero_lt_one)⟩

theorem Tiny.neg (hf : Tiny l D f) : Tiny l D (fun i a => -f i a) := by
  simpa only [Tiny, neg_sq]

theorem Moments.neg (hf : Moments l D f) : Moments l D (fun i a => -f i a) := by
  simpa only [Moments, abs_neg]

theorem small_of_le {b : ι → ℝ}
    (hle : ∀ᶠ i in l, ((D i).avg fun a => f i a ^ 2) ≤ b i)
    (hb : Tendsto b l (𝓝 0)) :
    Tiny l D f :=
  squeeze_zero' (.of_forall fun i => (D i).avg_nonneg fun _ => sq_nonneg _) hle hb

theorem Tiny.add (hf : Tiny l D f) (hg : Tiny l D g) :
    Tiny l D (fun i a => f i a + g i a) := by
  refine small_of_le (.of_forall fun i => (D i).avg_add_sq_le ..) ?_
  unfold Tiny at hf hg
  simpa only [add_zero, mul_zero] using (hf.add hg).const_mul 4

theorem Tiny.sub (hf : Tiny l D f) (hg : Tiny l D g) :
    Tiny l D (fun i a => f i a - g i a) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Tiny.const_mul (c : ℝ) (hf : Tiny l D f) :
    Tiny l D (fun i a => c * f i a) := by
  unfold Tiny at *
  simpa only [mul_pow, avg_const_mul, mul_zero] using hf.const_mul (c ^ 2)

theorem Tiny.mul_const (c : ℝ) (hf : Tiny l D f) :
    Tiny l D (fun i a => f i a * c) := by
  simpa only [mul_comm c] using hf.const_mul c

theorem Tiny.sub_trans (hf : Tiny l D (fun i a => f i a - g i a))
    (hg : Tiny l D (fun i a => g i a - h i a)) :
    Tiny l D (fun i a => f i a - h i a) :=
  (hf.add hg).congr fun _ _ => sub_add_sub_cancel ..

theorem Tiny.sub_symm (hf : Tiny l D (fun i a => f i a - g i a)) :
    Tiny l D (fun i a => g i a - f i a) :=
  hf.neg.congr fun _ _ => neg_sub ..

theorem Moments.add (hf : Moments l D f) (hg : Moments l D g) :
    Moments l D (fun i a => f i a + g i a) := by
  intro n
  obtain ⟨c, hc⟩ := hf n
  obtain ⟨e, he⟩ := hg n
  refine ⟨2 ^ n * (c + e), ?_⟩
  filter_upwards [hc, he] with i hi hj
  exact ((D i).avg_add_pow_le ..).trans <|
    mul_le_mul_of_nonneg_left (add_le_add hi hj) (pow_nonneg (by norm_num) _)

theorem Moments.sub (hf : Moments l D f) (hg : Moments l D g) :
    Moments l D (fun i a => f i a - g i a) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Moments.mul (hf : Moments l D f) (hg : Moments l D g) :
    Moments l D (fun i a => f i a * g i a) := by
  intro n
  obtain ⟨c, hc⟩ := hf (n * 2)
  obtain ⟨e, he⟩ := hg (n * 2)
  refine ⟨c + e, ?_⟩
  filter_upwards [hc, he] with i hi hj
  apply le_trans _ (add_le_add hi hj)
  rw [← avg_add]
  apply avg_le
  intro a
  rw [abs_mul, mul_pow, pow_mul, pow_mul]
  linarith only [sq_nonneg (|f i a| ^ n - |g i a| ^ n),
    sq_nonneg (|f i a| ^ n), sq_nonneg (|g i a| ^ n)]

theorem Moments.pow (hf : Moments l D f) (n : ℕ) :
    Moments l D (fun i a => f i a ^ n) := by
  intro m
  simpa only [abs_pow, pow_mul] using hf (n * m)

section
variable {κ : Type*} {s : Finset κ} {x : κ → ∀ i, (D i).α → ℝ}

theorem moments_sum (hx : ∀ k ∈ s, Moments l D (x k)) :
    Moments l D (fun i a => ∑ k ∈ s, x k i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact moments_const _ _ _
  | insert k s h ih =>
    rw [Finset.forall_mem_insert] at hx
    simp only [Finset.sum_insert h]
    exact hx.1.add (ih hx.2)

theorem small_sum (hx : ∀ k ∈ s, Tiny l D (x k)) :
    Tiny l D (fun i a => ∑ k ∈ s, x k i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact small_zero ..
  | insert k s h ih =>
    rw [Finset.forall_mem_insert] at hx
    simp only [Finset.sum_insert h]
    exact hx.1.add (ih hx.2)
end

private theorem of_sq {x : ι → ℝ} (hx : Tendsto (fun i => (x i)^2) l (𝓝 0)) :
    Tendsto x l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Function.comp_def] using hx.sqrt

theorem Tiny.avg_zero (hf : Tiny l D f) :
    Tendsto (fun i => (D i).avg (f i)) l (𝓝 0) :=
  of_sq <| squeeze_zero (fun _ => sq_nonneg _) (fun _ => avg_sq_le ..) hf

theorem Tiny.avg_abs_zero (hf : Tiny l D f) :
    Tendsto (fun i => (D i).avg fun a => |f i a|) l (𝓝 0) := by
  have h' : Tiny l D (fun i a => |f i a|) := by simpa only [Tiny, sq_abs]
  exact h'.avg_zero

theorem Tiny.avg_mul_zero (hf : Tiny l D f) (hg : Bdd l D g) :
    Tendsto (fun i => (D i).avg fun a => f i a * g i a) l (𝓝 0) := by
  obtain ⟨c, hc⟩ := hg
  unfold Tiny at hf
  apply of_sq
  have hh := hf.mul_const c
  rw [zero_mul] at hh
  refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ hh
  filter_upwards [hc] with i hi
  exact (avg_mul_sq_le ..).trans <| mul_le_mul_of_nonneg_left hi (avg_nonneg _ fun _ => sq_nonneg _)

theorem cross_compare {f' g' : ∀ i, (D i).α → ℝ}
    (df : Tiny l D fun i a => f i a - f' i a)
    (dg : Tiny l D fun i a => g i a - g' i a)
    (hf : Bdd l D f') (hg : Bdd l D g') :
    Tendsto (fun i => (D i).avg (fun a => f i a * g i a) -
      (D i).avg (fun a => f' i a * g' i a)) l (𝓝 0) := by
  have h := ((df.avg_mul_zero dg.bdd).add (df.avg_mul_zero hg)).add (dg.avg_mul_zero hf)
  rw [add_zero, add_zero] at h
  apply h.congr
  intro i
  rw [← avg_add, ← avg_add, ← avg_sub]
  exact avg_congr _ fun _ => by ring

theorem moments_compare (hf : Moments l D f) (hg : Moments l D g)
    (h : Tiny l D fun i a => f i a - g i a) (n : ℕ) :
    Tendsto (fun i => (D i).avg (fun a => f i a ^ n) -
      (D i).avg (fun a => g i a ^ n)) l (𝓝 0) := by
  have hb : Moments l D (fun i a =>
      ∑ k ∈ Finset.range n, f i a ^ k * g i a ^ (n - 1 - k)) :=
    moments_sum fun k _ => (hf.pow k).mul (hg.pow _)
  apply (h.avg_mul_zero hb.bdd).congr
  intro i
  rw [← avg_sub]
  exact avg_congr _ fun _ => (mul_comm ..).trans (geom_sum₂_mul ..)

end LawWeights.Deck

namespace LawWeights.Deck
open Filter Topology

structure Coupling (D : Deck.{u}) (E : Deck.{v}) where
  w : D.α → E.α → ℝ
  nonneg : ∀ a b, 0 ≤ w a b
  left : ∀ a, ∑ b, w a b = D.w a
  right : ∀ b, ∑ a, w a b = E.w b

namespace Coupling

section
variable {D : Deck.{u}} {E : Deck.{v}} (c : Coupling D E)

abbrev joint : Deck where
  α := D.α × E.α
  w p := c.w p.1 p.2
  nonneg _ := c.nonneg ..
  sum := by rw [Fintype.sum_prod_type]; simp only [c.left, D.sum]

theorem avg_joint (f : D.α × E.α → ℝ) :
    c.joint.avg f = ∑ a, ∑ b, c.w a b * f (a,b) :=
  Fintype.sum_prod_type _

theorem avg_joint' (f : D.α × E.α → ℝ) :
    c.joint.avg f = ∑ b, ∑ a, c.w a b * f (a,b) := by
  rw [avg_joint]
  exact Finset.sum_comm

theorem avg_left (f : D.α → ℝ) :
    (c.joint.avg fun p => f p.1) = D.avg f := by
  rw [avg_joint]
  simp only [← Finset.sum_mul, c.left, avg]

theorem avg_right (f : E.α → ℝ) :
    (c.joint.avg fun p => f p.2) = E.avg f := by
  rw [avg_joint']
  simp only [← Finset.sum_mul, c.right, avg]

variable (wpos : ∀ b, 0 < E.w b)

abbrev given (b : E.α) : Deck where
  α := D.α
  w a := (E.w b)⁻¹ * c.w a b
  nonneg _ := mul_nonneg (inv_nonneg.mpr (wpos _).le) (c.nonneg ..)
  sum := by rw [← Finset.mul_sum, c.right, inv_mul_cancel₀ (wpos b).ne']

def cond (f : D.α → ℝ) (b : E.α) : ℝ := (c.given wpos b).avg f

theorem avg_given (f : D.α → E.α → ℝ) :
    (E.avg fun b => (c.given wpos b).avg fun a => f a b) =
    c.joint.avg fun p => f p.1 p.2 := by
  rw [avg_joint']
  unfold avg
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  change ∑ a : D.α, E.w b * ((E.w b)⁻¹ * c.w a b * f a b) = _
  simp only [← mul_assoc, mul_inv_cancel₀ (wpos b).ne', one_mul]

theorem avg_cond_pow_le (f : D.α → ℝ) (n : ℕ) :
    (E.avg fun b => |c.cond wpos f b| ^ n) ≤ D.avg fun a => |f a| ^ n := by
  rw [← c.avg_left]
  rw [← c.avg_given wpos (fun a _ => |f a| ^ n)]
  exact E.avg_le fun b => (c.given wpos b).avg_pow_le f n

theorem avg_cond_dist_sq_le (f : D.α → ℝ) (g : E.α → ℝ) :
    (E.avg fun b => (c.cond wpos f b - g b) ^ 2) ≤
      c.joint.avg fun p => (f p.1 - g p.2) ^ 2 := by
  rw [← c.avg_given wpos (fun a b => (f a - g b) ^ 2)]
  apply E.avg_le
  intro b
  simpa only [cond, avg_sub, avg_const] using (c.given wpos b).avg_sq_le (fun a => f a - g b)

end
end Coupling

section
variable {ι : Type*}

/-- Two scalar variables on varying finite distributions are asymptotically
matchable in mean square. -/
def Match (l : Filter ι) (D : ι → Deck.{u}) (E : ι → Deck.{v}) (f : ∀ i, (D i).α → ℝ)
    (g : ∀ i, (E i).α → ℝ) : Prop :=
  ∃ c : ∀ i, Coupling (D i) (E i), Tiny l (fun i => (c i).joint)
    fun i p => f i p.1 - g i p.2

variable {l : Filter ι} {D : ι → Deck.{u}} {E : ι → Deck.{v}} {f : ∀ i, (D i).α → ℝ}
  {g h : ∀ i, (E i).α → ℝ}

theorem Match.trans (hm : Match l D E f g)
    (hd : Tiny l E fun i b => h i b - g i b) :
    Match l D E f h := by
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, hc.sub_trans ?_⟩
  apply Tendsto.congr _ hd.sub_symm
  intro i
  exact ((c i).avg_right _).symm

theorem Match.compare (hm : Match l D E f g) (hf : Moments l D f)
    (hg : Moments l E g) (n : ℕ) :
    Tendsto (fun i => (E i).avg (fun b => g i b ^ n) -
      (D i).avg (fun a => f i a ^ n)) l (𝓝 0) := by
  obtain ⟨c, hc⟩ := hm
  have hf' : Moments l (fun i => (c i).joint) (fun i p => f i p.1) := by
    intro j
    obtain ⟨C,hC⟩ := hf j
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i hi
    exact ((c i).avg_left (fun a => |f i a| ^ j)).trans_le hi
  have hg' : Moments l (fun i => (c i).joint) (fun i p => g i p.2) := by
    intro j
    obtain ⟨C,hC⟩ := hg j
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i hi
    exact ((c i).avg_right (fun b => |g i b| ^ j)).trans_le hi
  apply (moments_compare hg' hf' hc.sub_symm n).congr
  intro i
  rw [(c i).avg_left (fun a => f i a ^ n), (c i).avg_right (fun b => g i b ^ n)]

theorem Match.exists_label (hm : Match l D E f g)
    (wpos : ∀ i b, 0 < (E i).w b) :
    ∃ h : ∀ i, (E i).α → ℝ,
      (∀ i n, ((E i).avg fun b => |h i b| ^ n) ≤ ((D i).avg fun a => |f i a| ^ n)) ∧
      Tiny l E fun i b => h i b - g i b := by
  obtain ⟨c, hc⟩ := hm
  refine ⟨fun i => (c i).cond (wpos i) (f i),
    fun i n => (c i).avg_cond_pow_le .., small_of_le ?_ hc⟩
  exact .of_forall fun i => (c i).avg_cond_dist_sq_le ..

end

def clip (T x : ℝ) : ℝ := min T (max (-T) x)

private theorem tail {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    (x-y)^2 ≤ 2 * (y^2 - x^2) + 4 * (clip T x * (x-y)) + 4 * (x^4 / T^2) := by
  have hT' : 0 ≤ x^2 / T := div_nonneg (sq_nonneg _) hT.le
  have h : |x - clip T x| ≤ x^2 / T := by
    by_cases hlo : x ≤ -T
    · rw [clip, max_eq_left hlo, min_eq_right (by linarith only [hT]),
        abs_of_nonpos (sub_nonpos.mpr hlo), le_div_iff₀ hT]
      linarith only [sq_nonneg (x+T), sq_nonneg x, sq_nonneg T]
    rw [clip, max_eq_right (le_of_not_ge hlo)]
    rcases le_total x T with h | h
    · rw [min_eq_right h, sub_self, abs_zero]; exact hT'
    rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h), le_div_iff₀ hT]
    linarith only [sq_nonneg (x-T), sq_nonneg x, sq_nonneg T]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, div_pow, ← pow_mul] at h2
  linarith only [h2, sq_nonneg (2*(x - clip T x) - (x-y))]

/-- Criterion using truncated initial segments. -/
theorem match_of_clip {ι : Type*}
    {l : Filter ι} {D : ι → Deck.{u}} {E : ι → Deck.{v}} {f : ∀ i, (D i).α → ℝ}
    {g : ∀ i, (E i).α → ℝ}
    (mom : Moments l D f)
    (diag : Tendsto (fun i => (E i).avg (fun b => g i b ^ 2) -
      (D i).avg (fun a => f i a ^ 2)) l (𝓝 0))
    (c : ∀ i, Coupling (D i) (E i)) {err : ι → ℝ}
    (herr : Tendsto err l (𝓝 0))
    (bound : ∀ i T, 0 < T →
      ((c i).joint.avg fun p => clip T (f i p.1) * (f i p.1 - g i p.2)) ≤ 2*T * err i) :
    Match l D E f g := by
  obtain ⟨C,hC⟩ := mom 4
  refine ⟨c, ?_⟩
  apply tendsto_order.2
  refine ⟨fun b hb => .of_forall fun i => hb.trans_le (avg_nonneg _ fun _ => sq_nonneg _), ?_⟩
  intro b hb
  have ht : Tendsto (fun T : ℝ => 4 * (C / T^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C) |>.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))).const_mul 4
  obtain ⟨T,hT,hTb⟩ := (eventually_gt_atTop (0:ℝ) |>.and (ht.eventually (gt_mem_nhds hb))).exists
  have lim := ((diag.const_mul 2).add ((herr.const_mul (2*T)).const_mul 4)).add_const (4*(C/T^2))
  rw [mul_zero, mul_zero, mul_zero, add_zero, zero_add] at lim
  filter_upwards [hC, lim.eventually (gt_mem_nhds hTb)] with i hi hlim
  have hbnd := (c i).joint.avg_le (fun p => tail hT (f i p.1) (g i p.2))
  rw [avg_add, avg_add, avg_const_mul (c i).joint 2, avg_sub, avg_const_mul (c i).joint 4,
    avg_const_mul (c i).joint 4, avg_div, (c i).avg_left (fun a => f i a ^ 2),
    (c i).avg_left (fun a => f i a ^ 4), (c i).avg_right (fun b => g i b ^ 2)] at hbnd
  simp only [(by decide : Even 4).pow_abs] at hi
  exact hbnd.trans_lt <| lt_of_le_of_lt
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bound i T hT) (by norm_num)))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi (sq_nonneg _)) (by norm_num))) hlim

end LawWeights.Deck

namespace LawWeights.Deck
open Filter Topology

/-- An allocation gives each subset of atoms of D a share in each E-atom,
preserving total weight, but just monotonically rather than additively. -/
structure Allocation (D : Deck.{u}) (E : Deck.{v}) where
  w : Finset D.α → E.α → ℝ
  mono : Monotone w
  empty : ∀ b, w ∅ b = 0
  univ : ∀ b, w Finset.univ b = E.w b
  sum : ∀ s, ∑ b, w s b = ∑ a ∈ s, D.w a

variable {D : Deck.{u}} {E : Deck.{v}} (r : Allocation D E)

namespace Allocation

structure Bound (f : D.α → ℝ) (g : E.α → ℝ) (ε : ℝ) : Prop where
  mean : D.avg f = E.avg g
  le : ∀ s, (∑ a ∈ s, D.w a * f a) - ∑ b, r.w s b * g b ≤ ε

variable {r} {f : D.α → ℝ} {g : E.α → ℝ} {ε : ℝ}

theorem Bound.nonneg (h : r.Bound f g ε) : 0 ≤ ε := by
  simpa [r.empty] using h.le ∅

theorem bound_zero (r : Allocation D E) : r.Bound (fun _ => 0) (fun _ => 0) 0 := by
  constructor <;> simp

theorem Bound.add {f' : D.α → ℝ} {g' : E.α → ℝ} {ε' : ℝ}
    (h : r.Bound f g ε) (h' : r.Bound f' g' ε') :
    r.Bound (fun a => f a + f' a) (fun b => g b + g' b) (ε + ε') where
  mean := by rw [avg_add, avg_add, h.mean, h'.mean]
  le := by
    intro s
    simp only [mul_add, Finset.sum_add_distrib]
    linarith only [h.le s, h'.le s]

theorem bound_sum {ι : Type*} {s : Finset ι} {f : ι → D.α → ℝ}
    {g : ι → E.α → ℝ} {ε : ι → ℝ}
    (h : ∀ i ∈ s, r.Bound (f i) (g i) (ε i)) :
    r.Bound (fun a => ∑ i ∈ s, f i a) (fun b => ∑ i ∈ s, g i b) (∑ i ∈ s, ε i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using bound_zero r
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

-- Peel from S a minimal f element x (last in decreasing order
-- refining f). Allocate the increment across this last element using
-- monotonicity. To control coupling error times clip(f)-c for a baseline
-- c ≤ min clip(f), raise baseline to clip(f x), charging the baseline
-- increase times ε for S. Element x drops out; continue recursively.
private theorem peel (h : r.Bound f g ε) (s : Finset D.α) :
    ∃ w : D.α → E.α → ℝ, (∀ a b, 0 ≤ w a b) ∧
      (∀ a ∈ s, ∑ b, w a b = D.w a) ∧
      (∀ b, ∑ a ∈ s, w a b = r.w s b) ∧
      (∀ T c, c ≤ T → (∀ a ∈ s, c ≤ clip T (f a)) →
        ∑ a ∈ s, (clip T (f a) - c) * (D.w a * f a - ∑ b, w a b * g b)
          ≤ (T - c) * ε) := by
  classical
  refine Finset.strongInductionOn s ?_
  clear s
  intro s ih
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, by simp, by simp [r.empty], ?_⟩
    intro T c hc _
    rw [Finset.sum_empty]
    exact mul_nonneg (sub_nonneg.mpr hc) h.nonneg
  obtain ⟨x, hx, xmin⟩ := s.exists_min_image f hs
  obtain ⟨w, wn, wl, wr, wb⟩ := ih (s.erase x) (Finset.erase_ssubset hx)
  let v (a : D.α) (b : E.α) :=
    if a = x then r.w s b - r.w (s.erase x) b else w a b
  have vx (b) : v x b = r.w s b - r.w (s.erase x) b := ite_eq_left rfl
  have ve (a) (ha : a ∈ s.erase x) (b) : v a b = w a b :=
    ite_eq_right (Finset.mem_erase.mp ha).1
  have vr (b) : ∑ a ∈ s, v a b = r.w s b := by
    rw [← Finset.add_sum_erase _ _ hx, vx, Finset.sum_congr rfl (fun a ha => ve a ha b), wr,
      sub_add_cancel]
  refine ⟨v, ?_, ?_, vr, ?_⟩
  · intro a b
    unfold v
    split
    · exact sub_nonneg.mpr (r.mono (Finset.erase_subset ..) b)
    exact wn a b
  · intro a ha
    by_cases hax : a = x
    · subst a
      simp only [vx, Finset.sum_sub_distrib, r.sum]
      rw [← Finset.add_sum_erase _ _ hx, add_sub_cancel_right]
    simpa only [v, ite_eq_right hax] using wl a (Finset.mem_erase.mpr ⟨hax, ha⟩)
  intro T c hc hc'
  let d := clip T (f x)
  let p (a : D.α) := D.w a * f a - ∑ b, v a b * g b
  have sm : ∑ a ∈ s, p a ≤ ε := by
    unfold p
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.sum_mul, vr]
    exact h.le s
  have prev : ∑ a ∈ s, (clip T (f a) - d) * p a ≤ (T - d) * ε := by
    rw [← Finset.add_sum_erase _ _ hx, show clip T (f x) = d from rfl, sub_self, zero_mul, zero_add]
    refine le_trans (le_of_eq ?_) (wb T d (min_le_left ..) ?_)
    · exact Finset.sum_congr rfl fun a ha => by simp only [p, ve a ha]
    intro a ha
    exact min_le_min_left _ (max_le_max_left _ (xmin a (Finset.mem_erase.mp ha).2))
  calc
    _ = (∑ a ∈ s, (clip T (f a) - d) * p a) + (d - c) * ∑ a ∈ s, p a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [p]; ring
    _ ≤ (T - d) * ε + (d - c) * ε :=
      by
        have step := mul_le_mul_of_nonneg_left sm (sub_nonneg.mpr (hc' x hx))
        exact add_le_add prev step
    _ = _ := by ring

theorem Bound.clip (h : r.Bound f g ε) :
    ∃ c : Coupling D E, ∀ T, 0 < T →
      (c.joint.avg fun p => clip T (f p.1) * (f p.1 - g p.2)) ≤ 2*T * ε := by
  obtain ⟨w, wn, wl, wr, wb⟩ := peel h Finset.univ
  let c : Coupling D E :=
    ⟨w, wn, fun a => wl a (Finset.mem_univ _), fun b => (wr b).trans (r.univ b)⟩
  refine ⟨c, fun T hT => ?_⟩
  have low : -T ≤ T := by linarith only [hT]
  have bnd := wb T (-T) low (fun _ _ => le_min low (le_max_left ..))
  rw [show T - -T = 2*T by ring] at bnd
  calc
    _ = c.joint.avg (fun p => (Deck.clip T (f p.1) - -T) * (f p.1 - g p.2)) := by
      simp only [sub_mul (_ : ℝ) (-T), avg_sub, avg_const_mul, c.avg_left, c.avg_right,
        h.mean, sub_self, mul_zero, sub_zero]
    _ ≤ _ := by
      rw [c.avg_joint]
      refine le_trans (le_of_eq ?_) bnd
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← wl a ha, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by dsimp only [c]; ring

end Allocation

theorem match_of_allocation {ι : Type*}
    {l : Filter ι} {D : ι → Deck.{u}} {E : ι → Deck.{v}} {f : ∀ i, (D i).α → ℝ}
    {g : ∀ i, (E i).α → ℝ}
    (mom : Moments l D f)
    (diag : Tendsto (fun i => (E i).avg (fun b => g i b ^ 2) -
      (D i).avg (fun a => f i a ^ 2)) l (𝓝 0))
    {r : ∀ i, Allocation (D i) (E i)} {err : ι → ℝ}
    (herr : Tendsto err l (𝓝 0))
    (bound : ∀ i, (r i).Bound (f i) (g i) (err i)) :
    Match l D E f g := by
  choose c hc using fun i => (bound i).clip
  exact match_of_clip mom diag c herr hc

end LawWeights.Deck

namespace LawWeights
open Filter Topology

variable {ι : Type*}

private noncomputable def polar (s : Finset ι) (x : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * (∑ i ∈ t, x i) ^ n

private theorem polar_insert [DecidableEq ι] {s : Finset ι} {j : ι}
    (hj : j ∉ s) (x : ι → ℝ) (n : ℕ) :
    polar (insert j s) x n = ∑ k ∈ Finset.range n,
      polar s x k * (x j) ^ (n-k) * n.choose k := by
  unfold polar
  simp only [Finset.sum_mul]
  conv => rhs; rw [Finset.sum_comm]
  rw [Finset.sum_powerset_insert hj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have sub := Finset.mem_powerset.mp ht
  have le := Finset.card_le_card sub
  have hj' : j ∉ t := fun hm => hj (sub hm)
  rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hj',
    Finset.sum_insert hj', show s.card+1-t.card = s.card-t.card+1 by omega,
    Nat.add_sub_add_right, pow_succ, add_comm (x j), add_pow,
    Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
    Nat.sub_self, pow_zero, mul_one, mul_one]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

private theorem polar_low (s : Finset ι) (x : ι → ℝ) {n} (h : n < s.card) :
    polar s x n = 0 := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp at h
  | insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj] at h
    rw [polar_insert hj]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [ih ((Finset.mem_range.mp hk).trans_le (Nat.lt_succ_iff.mp h)), zero_mul, zero_mul]

theorem polar_product (s : Finset ι) (x : ι → ℝ) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * (∑ i ∈ t, x i) ^ s.card =
    s.card.factorial * ∏ i ∈ s, x i := by
  classical
  change polar s x _ = _
  induction s using Finset.induction_on with
  | empty => simp [polar]
  | insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj, polar_insert hj, Finset.sum_range_succ,
      Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one, ih,
      Finset.prod_insert hj, Nat.factorial_succ, Nat.cast_mul]
    rw [Finset.sum_eq_zero, zero_add]
    · ring
    intro k hk
    rw [polar_low _ _ (Finset.mem_range.mp hk), zero_mul, zero_mul]

namespace Deck

theorem polar_avg (D : Deck) (s : Finset ι) (f : ι → D.α → ℝ) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) *
      D.avg (fun a => (∑ i ∈ t, f i a) ^ s.card) =
    s.card.factorial * D.avg (fun a => ∏ i ∈ s, f i a) := by
  simp only [← avg_const_mul, ← avg_sum]
  exact avg_congr _ fun a => polar_product s (fun i => f i a)

theorem prod_limit {κ : Type*} {l : Filter κ} {D : κ → Deck.{u}} {E : κ → Deck.{v}} {s : Finset ι}
    {f : ∀ k, ι → (D k).α → ℝ} {g : ∀ k, ι → (E k).α → ℝ}
    (h : ∀ t ⊆ s, Tendsto (fun k =>
      (E k).avg (fun b => (∑ i ∈ t, g k i b) ^ s.card) -
      (D k).avg (fun a => (∑ i ∈ t, f k i a) ^ s.card)) l (𝓝 0)) :
    Tendsto (fun k =>
      (E k).avg (fun b => ∏ i ∈ s, g k i b) -
      (D k).avg (fun a => ∏ i ∈ s, f k i a)) l (𝓝 0) := by
  have lim := (tendsto_finsetSum s.powerset fun t ht =>
    (h t (Finset.mem_powerset.mp ht)).const_mul ((-1 : ℝ) ^ (s.card - t.card))).div_const
      (s.card.factorial : ℝ)
  simp only [mul_zero, Finset.sum_const_zero, zero_div] at lim
  apply lim.congr
  intro k
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [polar_avg, polar_avg, ← mul_sub, mul_div_cancel_left₀]
  exact_mod_cast s.card.factorial_ne_zero

end Deck
end LawWeights

end

open LawWeights LawWeights.Deck
open Filter Topology

set_option maxHeartbeats 1300000 in
theorem Conjectures.Bsd.ClosureRadcomC05LawChunk : (by
  classical
  exact
    (∀ {ι : Type*} (l : Filter ι)
      {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
      (wD : ∀ i, α i → ℝ) (wE : ∀ i, β i → ℝ)
      (hwD0 : ∀ i a, 0 ≤ wD i a) (hwD1 : ∀ i, ∑ a, wD i a = 1)
      (hwE0 : ∀ i b, 0 ≤ wE i b) (hwE1 : ∀ i, ∑ b, wE i b = 1),
      let avgD : ∀ i, (α i → ℝ) → ℝ := fun i f => ∑ a, wD i a * f a
      let avgE : ∀ i, (β i → ℝ) → ℝ := fun i g => ∑ b, wE i b * g b
      let TinyD : (∀ i, α i → ℝ) → Prop := fun f => Filter.Tendsto (fun i => avgD i (fun a => (f i a) ^ 2)) l (nhds 0)
      let TinyE : (∀ i, β i → ℝ) → Prop := fun g => Filter.Tendsto (fun i => avgE i (fun b => (g i b) ^ 2)) l (nhds 0)
      let BddD : (∀ i, α i → ℝ) → Prop := fun f => ∃ C : ℝ, Filter.Eventually (fun i => avgD i (fun a => (f i a) ^ 2) ≤ C) l
      let BddE : (∀ i, β i → ℝ) → Prop := fun g => ∃ C : ℝ, Filter.Eventually (fun i => avgE i (fun b => (g i b) ^ 2) ≤ C) l
      let MomentsD : (∀ i, α i → ℝ) → Prop := fun f => ∀ n : ℕ, ∃ C : ℝ, Filter.Eventually (fun i => avgD i (fun a => |f i a| ^ n) ≤ C) l
      let MomentsE : (∀ i, β i → ℝ) → Prop := fun g => ∀ n : ℕ, ∃ C : ℝ, Filter.Eventually (fun i => avgE i (fun b => |g i b| ^ n) ≤ C) l
      let Coup : ∀ i, (α i → β i → ℝ) → Prop := fun i c => (∀ a b, 0 ≤ c a b) ∧ (∀ a, ∑ b, c a b = wD i a) ∧ (∀ b, ∑ a, c a b = wE i b)
      let TinyJ : ∀ (c : ∀ i, α i → β i → ℝ) (f : ∀ i, α i → ℝ) (g : ∀ i, β i → ℝ), Prop := fun c f g => Filter.Tendsto (fun i => ∑ a, ∑ b, c i a b * (f i a - g i b) ^ 2) l (nhds 0)
      let MatchD : (∀ i, α i → ℝ) → (∀ i, β i → ℝ) → Prop := fun f g => ∃ c : ∀ i, α i → β i → ℝ, (∀ i, Coup i (c i)) ∧ TinyJ c f g
      let clip : ℝ → ℝ → ℝ := fun T x => min T (max (-T) x)
      let Alloc : ∀ i, (Finset (α i) → β i → ℝ) → Prop := fun i r => (∀ s b, 0 ≤ r s b) ∧ (∀ b, r ∅ b = 0) ∧ (∀ b, r Finset.univ b = wE i b) ∧ (∀ s, ∑ b, r s b = ∑ a ∈ s, wD i a) ∧ (∀ s t, s ⊆ t → ∀ b, r s b ≤ r t b)
      let BoundD : ∀ i, (Finset (α i) → β i → ℝ) → (α i → ℝ) → (β i → ℝ) → ℝ → Prop := fun i r f g ε => avgD i f = avgE i g ∧ ∀ s : Finset (α i), (∑ a ∈ s, wD i a * f a) - ∑ b, r s b * g b ≤ ε
      (∀ {f : ∀ i, α i → ℝ} {g : ∀ i, β i → ℝ}, MomentsD f →
        Filter.Tendsto (fun i => avgE i (fun b => (g i b) ^ 2) - avgD i (fun a => (f i a) ^ 2)) l (nhds 0) →
        ∀ (c : ∀ i, α i → β i → ℝ), (∀ i, Coup i (c i)) → ∀ {err : ι → ℝ}, Filter.Tendsto err l (nhds 0) →
        (∀ i T, 0 < T → ∑ a, ∑ b, c i a b * (clip T (f i a) * (f i a - g i b)) ≤ 2 * T * err i) →
        MatchD f g) ∧
      (∀ (i : ι) (r : Finset (α i) → β i → ℝ) (f : α i → ℝ) (g : β i → ℝ) (ε : ℝ),
        Alloc i r → BoundD i r f g ε →
        ∃ c : α i → β i → ℝ, Coup i c ∧ ∀ T : ℝ, 0 < T →
          ∑ a, ∑ b, c a b * (clip T (f a) * (f a - g b)) ≤ 2 * T * ε) ∧
      (∀ {f : ∀ i, α i → ℝ} {g : ∀ i, β i → ℝ}, MomentsD f →
        Filter.Tendsto (fun i => avgE i (fun b => (g i b) ^ 2) - avgD i (fun a => (f i a) ^ 2)) l (nhds 0) →
        ∀ (r : ∀ i, Finset (α i) → β i → ℝ), (∀ i, Alloc i (r i)) → ∀ {err : ι → ℝ}, Filter.Tendsto err l (nhds 0) →
        (∀ i, BoundD i (r i) (f i) (g i) (err i)) → MatchD f g) ∧
      (∀ {f g : ∀ i, α i → ℝ}, MomentsD f → MomentsD g → TinyD (fun i a => f i a - g i a) → ∀ n : ℕ,
        Filter.Tendsto (fun i => avgD i (fun a => (f i a) ^ n) - avgD i (fun a => (g i a) ^ n)) l (nhds 0)) ∧
      (∀ {f g f' g' : ∀ i, α i → ℝ},
        TinyD (fun i a => f i a - f' i a) → TinyD (fun i a => g i a - g' i a) → BddD f' → BddD g' →
        Filter.Tendsto (fun i => avgD i (fun a => f i a * g i a) - avgD i (fun a => f' i a * g' i a)) l (nhds 0)) ∧
      (∀ {f g : ∀ i, α i → ℝ}, TinyD f → BddD g →
        Filter.Tendsto (fun i => avgD i (fun a => f i a * g i a)) l (nhds 0)) ∧
      (∀ {κ : Type*} (s : Finset κ) (x : κ → ℝ),
        ∑ t ∈ s.powerset, (-1 : ℝ) ^ (s.card - t.card) * (∑ i ∈ t, x i) ^ s.card = (s.card.factorial : ℝ) * ∏ i ∈ s, x i) ∧
      (∀ {κ : Type*} (s : Finset κ) (f : κ → ∀ i, α i → ℝ) (g : κ → ∀ i, β i → ℝ),
        (∀ t ⊆ s, Filter.Tendsto (fun i => avgE i (fun b => (∑ k ∈ t, g k i b) ^ s.card) - avgD i (fun a => (∑ k ∈ t, f k i a) ^ s.card)) l (nhds 0)) →
        Filter.Tendsto (fun i => avgE i (fun b => ∏ k ∈ s, g k i b) - avgD i (fun a => ∏ k ∈ s, f k i a)) l (nhds 0)) ∧
      (∀ {f : ∀ i, α i → ℝ} {g h : ∀ i, β i → ℝ}, MatchD f g → TinyE (fun i b => h i b - g i b) → MatchD f h) ∧
      (∀ {f : ∀ i, α i → ℝ} {g : ∀ i, β i → ℝ}, MatchD f g → MomentsD f → MomentsE g → ∀ n : ℕ,
        Filter.Tendsto (fun i => avgE i (fun b => (g i b) ^ n) - avgD i (fun a => (f i a) ^ n)) l (nhds 0)) ∧
      (∀ {f : ∀ i, α i → ℝ} {g : ∀ i, β i → ℝ}, MatchD f g → (∀ i b, 0 < wE i b) →
        ∃ h : ∀ i, β i → ℝ, (∀ i (n : ℕ), avgE i (fun b => |h i b| ^ n) ≤ avgD i (fun a => |f i a| ^ n)) ∧ TinyE (fun i b => h i b - g i b)) ∧ (∀ {Ac : Type} [Fintype Ac] [Nonempty Ac] {J : Type} (lJ : Filter J) (M : ℕ → ℝ) (bcoef : ℝ) (link : Ac → Ac → ℝ) (Fcol : J → Ac → ℝ) (Fcov : J → Ac → Ac → ℝ) (Fres : J → Ac → ℝ) (e : J → ℝ) (W : J → Ac → Prop), Filter.Tendsto e lJ (nhds 0) → (∀ j : ℕ, Filter.Eventually (fun i => (Finset.univ.sum (fun s => |Fcol i s| ^ j)) / (Fintype.card Ac : ℝ) ≤ M j) lJ) → (∀ x y, Filter.Tendsto (fun i => Fcov i x y) lJ (nhds (bcoef * link x y))) → (∀ x, Filter.Tendsto (fun i => Fres i x) lJ (nhds 0)) → (∀ x, Filter.Eventually (fun i => W i x) lJ) → (∀ i, ∃ (pcol : Ac → ℝ) (pgram : Ac → Ac → ℝ) (pspr : Ac → ℝ), (∀ s, pcol s = Fcol i s) ∧ (∀ x y, W i x → W i y → |pgram x y - Fcov i x y| ≤ e i) ∧ (∀ x, W i x → 0 ≤ pspr x ∧ pspr x ≤ Fres i x + e i)) → ∃ (Acol : J → Ac → ℝ) (Agram : J → Ac → Ac → ℝ) (Aspr : J → Ac → ℝ), (∀ i s, Acol i s = Fcol i s) ∧ (∀ x y, Filter.Eventually (fun i => |Agram i x y - Fcov i x y| ≤ e i) lJ) ∧ (∀ x, Filter.Eventually (fun i => 0 ≤ Aspr i x ∧ Aspr i x ≤ Fres i x + e i) lJ) ∧ (∀ j : ℕ, Filter.Eventually (fun i => (Finset.univ.sum (fun s => |Acol i s| ^ j)) / (Fintype.card Ac : ℝ) ≤ M j) lJ) ∧ (∀ x y, Filter.Tendsto (fun i => Agram i x y) lJ (nhds (bcoef * link x y))) ∧ (∀ x, Filter.Tendsto (fun i => Aspr i x) lJ (nhds 0))) ∧ (∀ {J : Type} [Fintype J] (S : J → Set ℝ) (w : J → ℝ) (r : ℝ), (∀ i, ∀ y ∈ S i, y ≤ w i) → (∀ i x, x < w i → ∃ y ∈ S i, x < y) → (∀ y : J → ℝ, (∀ i, y i ∈ S i) → ∑ i, y i ≤ r) → ∑ i, w i ≤ r) ∧ (∀ (Aset : Set ℝ) (c s R t g : ℝ), 0 < R → 0 ≤ s → 0 ∈ Aset → (0 ≤ t + g → R * (t + g) ∈ Aset) → (∀ x ∈ Aset, x ≤ s + (R * max (t + g) 0)) → IsLUB Aset c → |c - (R * max (t + g) 0)| ≤ s))) := by
  classical
  intro ι l α β iα iβ wD wE hd sd he se
  intro avgD avgE tD tE bD bE mD mE joint small transport trunc distrib dist
  let D : ι → Deck := fun i => ⟨α i, wD i, hd i, sd i⟩
  let E : ι → Deck := fun i => ⟨β i, wE i, he i, se i⟩
  let package (i : ι) (w : α i → β i → ℝ) (h : joint i w) :
      Coupling (D i) (E i) := ⟨w, h.1, h.2.1, h.2.2⟩
  let assign (i : ι) (r : Finset (α i) → β i → ℝ) (h : distrib i r) :
      Allocation (D i) (E i) :=
    ⟨r, fun {s t} hs b => h.2.2.2.2 s t hs b, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have equiv (f : ∀ i, α i → ℝ) (g : ∀ i, β i → ℝ) :
      transport f g ↔ Match l D E f g := by
    constructor
    · rintro ⟨w, hw, ht⟩
      let c := fun i => package i (w i) (hw i)
      refine ⟨c, Tendsto.congr ?_ ht⟩
      intro i
      exact ((c i).avg_joint (fun p => (f i p.1 - g i p.2)^2)).symm
    · rintro ⟨c, ht⟩
      refine ⟨fun i => (c i).w, fun i => ⟨(c i).nonneg, (c i).left, (c i).right⟩, ?_⟩
      apply Tendsto.congr _ ht
      intro i
      exact (c i).avg_joint _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g hf ht w hw err herr hb
    let c := fun i => package i (w i) (hw i)
    apply (equiv f g).mpr
    refine match_of_clip (l := l) (D := D) (E := E) (f := f) (g := g) hf ht c herr ?_
    intro i T hT
    exact ((c i).avg_joint (fun p => trunc T (f i p.1) * (f i p.1 - g i p.2))).trans_le (hb i T hT)
  · intro i r f g ε hr hi
    have hb : (assign i r hr).Bound f g ε := ⟨hi.1, hi.2⟩
    obtain ⟨c, hc⟩ := hb.clip
    refine ⟨c.w, ⟨c.nonneg, c.left, c.right⟩, fun T hT => ?_⟩
    exact (c.avg_joint (fun p => trunc T (f p.1) * (f p.1 - g p.2))).symm.trans_le (hc T hT)
  · intro f g hf ht r hr err herr hb
    exact (equiv f g).mpr (match_of_allocation (l := l) (D := D) (E := E) (r := fun i => assign i (r i) (hr i))
      (f := f) (g := g) hf ht herr fun i => ⟨(hb i).1, (hb i).2⟩)
  · intro f g hf hg h n
    exact moments_compare (l := l) (D := D) (f := f) (g := g) hf hg h n
  · intro f g u v df dg hu hv
    exact cross_compare (l := l) (D := D) (f := f) (g := g) (f' := u) (g' := v) df dg hu hv
  · intro f g hf hg
    exact Tiny.avg_mul_zero (l := l) (D := D) (f := f) (g := g) hf hg
  · exact fun s x => polar_product s x
  · intro κ s f g h
    exact prod_limit (l := l) (s := s) (D := D) (E := E)
      (f := fun i k => f k i) (g := fun i k => g k i) h
  · intro f g h hf ht
    apply (equiv f h).mpr
    exact Match.trans (D := D) (E := E) (l := l) (f := f) (g := g) (h := h) ((equiv f g).mp hf) ht
  · intro f g hm hf hg n
    exact Match.compare (D := D) (E := E) (l := l) (f := f) (g := g) ((equiv f g).mp hm) hf hg n
  · intro f g hm hw
    exact Match.exists_label (D := D) (E := E) (l := l) (f := f) (g := g) ((equiv f g).mp hm) hw
  · intro A iA nA J L M d link col cov res e W et mc ct rt wt ex
    have both (x y : A) : ∀ᶠ i in L, 0 ≤ e i := by
      filter_upwards [wt x, wt y] with i hx hy
      obtain ⟨_, b, _, _, hb, _⟩ := ex i
      exact (abs_nonneg _).trans (hb x y hx hy)
    refine ⟨col, cov, fun _ _ => 0, fun _ _ => rfl, ?_, ?_, mc, ct, ?_⟩
    · intro x y
      simpa only [sub_self, abs_zero] using both x y
    · intro x
      filter_upwards [wt x] with i hx
      obtain ⟨_, _, b, _, _, hb⟩ := ex i
      exact ⟨le_rfl, (hb x hx).1.trans (hb x hx).2⟩
    · intro x
      exact tendsto_const_nhds
  · intro J iJ S w r _ approx bound
    by_contra! h
    let δ : ℝ := ((∑ i, w i) - r) / ((Fintype.card J : ℝ) + 1)
    have hp : (0 : ℝ) < (Fintype.card J : ℝ) + 1 := by positivity
    have hδ : 0 < δ := div_pos (sub_pos.mpr h) hp
    have eq : δ * ((Fintype.card J : ℝ) + 1) = (∑ i, w i) - r :=
      div_mul_cancel₀ _ hp.ne'
    choose y hy ht using fun i => approx i (w i - δ) (sub_lt_self _ hδ)
    have q := (Finset.sum_le_sum (s := Finset.univ) fun i _ => (ht i).le).trans (bound y hy)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at q
    linarith only [hδ, eq, q]
  · intro A c s R t g _ hs h0 hi hu hc
    have hm : R * max (t + g) 0 ∈ A := by
      rcases le_total 0 (t + g) with h | h
      · rw [max_eq_left h]
        exact hi h
      · rw [max_eq_right h, mul_zero]
        exact h0
    rw [abs_of_nonneg (sub_nonneg.mpr (hc.1 hm))]
    exact sub_le_iff_le_add.mpr (hc.2 (fun _ h => hu _ h))
