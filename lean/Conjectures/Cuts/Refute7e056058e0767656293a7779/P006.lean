import Conjectures.Cuts.Refute7e056058e0767656293a7779.P001

noncomputable section
open scoped Classical
open Finset Filter
namespace R3

namespace PairStar

variable {W J V : Type} [Fintype W] [Fintype J] [DecidableEq J] [Fintype V]

def val (T : J → W → V → ℝ) (S : Finset J) (x : J → V) (w : W) : ℝ :=
  ∏ j ∈ S, T j w (x j)

def Z (π : Prob W) (T : J → W → V → ℝ) (S : Finset J) (x : J → V) : ℝ :=
  π.avg (val T S x)

def Z2 (π : Prob W) (T : J → W → V → ℝ) (S U : Finset J) (x y : J → V) : ℝ :=
  π.avg (fun w => val T S x w * val T U y w)

def Upper (π : Prob W) (ν : J → Prob V) (T : J → W → V → ℝ) (δ H : ℝ) : Prop :=
  ∀ j (u : W → ℝ) (v : V → ℝ), Mask u → Mask v →
    π.avg (fun w => (ν j).avg (fun x => T j w x * u w * v x)) ≤
      (1+δ) * π.avg u * (ν j).avg v + Real.exp (-H)

def Cap (T : J → W → V → ℝ) (L : ℝ) : Prop :=
  ∀ j w x, 0 ≤ T j w x ∧ T j w x ≤ Real.exp L

def DoubleUpper (π : Prob W) (ν : J → Prob V) (T : J → W → V → ℝ) (b H : ℝ) : Prop :=
  ∀ (S U : Finset J) (M : (J → V) × (J → V) → ℝ), Mask M →
    ((Prob.pi ν).prod (Prob.pi ν)).avg
      (fun x => M x * Z2 π T S U x.1 x.2) ≤
    (1+b/2) * ((Prob.pi ν).prod (Prob.pi ν)).avg M + Real.exp (-H)

/- Pair stars, adapted from the proof of the pair-star lemma in Section 2 of
   Alweiss, Hexagon 2612.02598v2. We use the same leaf space twice,
   splice independent samples, and use one-sided cutoffs on the children. -/
open Real (exp)

section
variable {α β : Type} [Fintype α] [Fintype β]

private lemma avg_congr (P : Prob α) {f g : α → ℝ} (h : ∀ x, f x = g x) :
    P.avg f = P.avg g := congrArg _ (funext h)

private lemma mass_add (P : Prob α) (A B C : α → Prop) (h : ∀ x, A x → B x ∨ C x) :
    P.mass A ≤ P.mass B + P.mass C := by
  rw [Prob.mass, Prob.mass, Prob.mass, ← P.avg_add]
  apply P.avg_mono
  intro x
  by_cases a : A x
  · rcases h x a with b | c
    · simp [a,b]
      split <;> norm_num
    · simp [a,c]
      split <;> norm_num
  · simp only [ite_eq_right a]
    split <;> split <;> norm_num

private lemma mass_add3 (P : Prob α) (A B C D : α → Prop)
    (h : ∀ x, A x → B x ∨ C x ∨ D x) :
    P.mass A ≤ P.mass B + P.mass C + P.mass D := by
  rw [add_assoc]
  exact (mass_add P A B (fun x => C x ∨ D x) h).trans
    (add_le_add le_rfl (mass_add P _ C D fun _ h => h))

private lemma mass_false (P : Prob α) (A : α → Prop) (h : ∀ x, ¬ A x) :
    P.mass A = 0 := by
  unfold Prob.mass
  simp only [h, ite_false]
  exact P.avg_zero

private lemma mass_prod_first (P : Prob α) (Q : Prob β) (A : α → Prop) :
    (P.prod Q).mass (fun x => A x.1) = P.mass A := by
  rw [Prob.mass, Prob.avg_prod, Prob.mass]
  exact avg_congr P fun x => Q.avg_const (if A x then 1 else 0)

private lemma mass_prod_second (P : Prob α) (Q : Prob β) (A : β → Prop) :
    (P.prod Q).mass (fun x => A x.2) = Q.mass A := by
  rw [Prob.mass, Prob.avg_prod, Prob.mass]
  exact P.avg_const (Q.mass A)

private lemma avg_factor (P : Prob α) (Q : Prob β) (f : α → ℝ) (g : β → ℝ) :
    (P.prod Q).avg (fun z => f z.1 * g z.2) = P.avg f * Q.avg g := by
  rw [Prob.avg_prod]
  simp only [Prob.avg_const_mul, Prob.avg_mul]

private lemma avg_order (P : Prob α) (M : α → Prop) {f : α → ℝ}
    {d : ℝ} (hd : ∀ x, M x → d ≤ f x) :
    d * P.mass M ≤ P.avg (fun x => (if M x then 1 else 0) * f x) := by
  rw [Prob.mass, ← P.avg_const_mul]
  exact P.avg_mono fun x => by
    by_cases h : M x
    · simpa [h] using hd x h
    · simp [h]

private lemma tail_prob (P : Prob α) (f : α → ℝ) {b H : ℝ} (hb : 0 < b)
    (hu : ∀ M : α → ℝ, Mask M →
      P.avg (fun x => M x * f x) ≤ (1+b/2)*P.avg M + exp (-H)) :
    P.mass (fun x => 1+b < f x) ≤ 2/b * exp (-H) := by
  let A := fun x => 1+b < f x
  have h₁ := avg_order P A (f := f) (d := 1+b) (fun _ h => le_of_lt h)
  have h₂ := hu (fun x => if A x then 1 else 0) (by intro x; dsimp only; split <;> norm_num)
  have h := h₁.trans h₂
  change (1+b)*P.mass A ≤ (1+b/2)*P.mass A + exp (-H) at h
  change P.mass A ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  linarith

end

section
variable {X : Type} [Fintype X]

private def tensorMean (μ : Prob X) (f : X → W → ℝ) (a : X → ℝ)
    (n : ℕ) (z : Fin n → W) : ℝ :=
  μ.avg fun x => a x * ∏ i, f x (z i)

private def gram (π : Prob W) (f g : X → W → ℝ) (x y : X) : ℝ :=
  π.avg fun w => f x w * g y w

private def moment (π : Prob W) (μ : Prob X) (n : ℕ)
    (f g : X → W → ℝ) (a d : X → ℝ) : ℝ :=
  (μ.prod μ).avg fun z => (a z.1 * d z.2) * gram π f g z.1 z.2 ^ n

omit [Fintype X] in
private lemma gram_power (π : Prob W) (f g : X → W → ℝ) (x y : X) (n : ℕ) :
    gram π f g x y ^ n = (Prob.pi (fun _ : Fin n => π)).avg
      (fun z => (∏ i, f x (z i)) * ∏ i, g y (z i)) := by
  have h := Prob.avg_pi_prod (fun _ : Fin n => π) univ (fun _ w => f x w * g y w)
  simpa only [gram, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] using h.symm

private lemma moment_eq (π : Prob W) (μ : Prob X) (n : ℕ)
    (f g : X → W → ℝ) (a d : X → ℝ) :
    moment π μ n f g a d = (Prob.pi (fun _ : Fin n => π)).avg
      (fun z => tensorMean μ f a n z * tensorMean μ g d n z) := by
  unfold moment
  rw [show (fun z : X × X => (a z.1 * d z.2) * gram π f g z.1 z.2 ^ n) =
      fun z => (Prob.pi fun _ : Fin n => π).avg (fun t =>
        (a z.1 * ∏ i, f z.1 (t i)) * (d z.2 * ∏ i, g z.2 (t i))) by
        funext z
        rw [gram_power, ← Prob.avg_const_mul]
        apply avg_congr
        intro t
        ring]
  rw [Prob.avg_comm]
  refine avg_congr _ fun z => ?_
  exact avg_factor μ μ (fun x => a x * ∏ i, f x (z i)) (fun y => d y * ∏ i, g y (z i))

private lemma moment_pos (π : Prob W) (μ : Prob X) (n : ℕ)
    (f g : X → W → ℝ) (a d : X → ℝ) :
    0 ≤ moment π μ n f f a a + 2 * moment π μ n f g a d + moment π μ n g g d d := by
  rw [moment_eq, moment_eq, moment_eq, ← Prob.avg_const_mul, ← Prob.avg_add, ← Prob.avg_add]
  exact Prob.avg_nonneg _ fun z => by
    nlinarith only [sq_nonneg (tensorMean μ f a n z + tensorMean μ g d n z)]
end


/- An odd moment controls the lower tail from the one-sided upper estimate.
   All numeric costs in this part are polynomial in the four inputs. -/
private def radius (s : ℕ) (L R b : ℝ) : ℝ := (s:ℝ) + L + R + 1/b
private def decay (s : ℕ) (R : ℝ) := exp (-(4*(R+s+1)))
private def capGram (s : ℕ) (L : ℝ) := 2 * exp (2*s*L)

private lemma exp_le_cost (x : ℝ) : x ≤ exp x := by
  linarith [Real.add_one_le_exp x]

private lemma upper_decay {s : ℕ} {L R b H : ℝ}
    (hl : 1 ≤ L) (hr : 1 ≤ R) (hb : 0 < b)
    (hh : (100*radius s L R b)^5 ≤ H) :
    2/b * exp (-H) ≤ decay s R := by
  let X := radius s L R b
  have hx : 1 ≤ X := by unfold X radius; linarith [show 0 < 1/b by positivity]
  have hc : 100*X ≤ (100*X)^5 :=
    le_self_pow₀ (by linarith) (by decide)
  refine (mul_le_mul_of_nonneg_right (exp_le_cost (2/b)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, decay, Real.exp_le_exp]
  have h₁ : 1/b ≤ X := by unfold X radius; linarith
  have h₂ : R+s+1 ≤ X := by unfold X radius; linarith [show 0 < 1/b by positivity]
  rw [show 2/b = 2*(1/b) by ring]
  linarith only [h₁, h₂, hx, hc.trans hh]

private lemma choose_moment {s : ℕ} {L R b H : ℝ}
    (hl : 1 ≤ L) (hr : 1 ≤ R) (hb : 0 < b)
    (hh : (100*radius s L R b)^5 ≤ H) :
    ∃ n : ℕ, Odd n ∧ ∀ a : ℝ, b ≤ a →
      (3*a)^n ≤ (5*a)^n * decay s R ∧
      (capGram s L)^n * (2/b * exp (-H)) ≤ (5*a)^n * decay s R := by
  let X := radius s L R b
  let D := R + (s:ℝ) + 1
  let n := 2 * ⌈6*D⌉₊ + 1
  have hd : 1 ≤ D := by unfold D; linarith
  have h₁ : 1/b ≤ X := by unfold X radius; linarith
  have h₂ : D ≤ X := by unfold D X radius; linarith [show 0 < 1/b by positivity]
  have hx : 1 ≤ X := hd.trans h₂
  have hxs : (s:ℝ) ≤ X := by unfold X radius; linarith [show 0 < 1/b by positivity]
  have hxl : L ≤ X := by unfold X radius; linarith [show 0 < 1/b by positivity]
  have hn : 12*D ≤ (n:ℝ) := by
    unfold n
    push_cast
    linarith [Nat.le_ceil (6*D)]
  have hn' : (n:ℝ) ≤ 15*X := by
    unfold n
    push_cast
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 6*D)]
  have hp : 0 ≤ X := by linarith
  have hxl' : 2*(s:ℝ)*L + 1/b ≤ 3*X^2 := by
    nlinarith [mul_le_mul hxs hxl (by linarith) hp]
  have hpay : (n:ℝ)*(2*s*L+1/b) + 2/b + 4*D ≤ H := by
    have hX : 100*X^3 ≤ (100*X)^5 := by
      refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ 100*X)
        (by decide : (3:ℕ) ≤ 5))
      nlinarith only [pow_nonneg hp 3]
    have hc := mul_le_mul hn' hxl' (by positivity) (by positivity)
    rw [show 2/b = 2*(1/b) by ring]
    nlinarith only [hc, h₁, h₂, hp, hX.trans hh, le_self_pow₀ hx (by decide : 3 ≠ (0:ℕ))]
  refine ⟨n, ⟨⌈6*D⌉₊, rfl⟩, fun a ha => ?_⟩
  have hap : 0 < a := hb.trans_le ha
  constructor
  · have small : 3*a ≤ 5*a * exp (-(1/3)) := by
      nlinarith [Real.add_one_le_exp (-(1/3))]
    refine (pow_le_pow_left₀ (by positivity) small n).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by change _ ≤ -(4*D); linarith)
  · have cap : capGram s L ≤ 5*a * exp (2*s*L + 1/b) := by
      have hb' : 1 ≤ a * exp (1/b) := by
        calc
          1 = b * (1/b) := by field_simp
          _ ≤ a * exp (1/b) := mul_le_mul ha (exp_le_cost _) (by positivity) hap.le
      unfold capGram
      rw [Real.exp_add]
      nlinarith only [mul_le_mul_of_nonneg_right hb' (Real.exp_pos (2*s*L)).le,
        Real.exp_pos (2*s*L)]
    refine (mul_le_mul (pow_le_pow_left₀ (by unfold capGram; positivity) cap n)
      (mul_le_mul_of_nonneg_right (exp_le_cost (2/b)) (Real.exp_pos (-H)).le)
      (by positivity) (by positivity)).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by change _ ≤ -(4*D); linarith)


end PairStar
namespace PairStar
open Real (exp)
variable {W J V : Type}

lemma val_nonneg {T : J → W → V → ℝ} {L : ℝ} (hc : Cap T L)
    (S : Finset J) (x : J → V) (w : W) : 0 ≤ val T S x w :=
  prod_nonneg fun j _ => (hc j w (x j)).1

private lemma val_le {T : J → W → V → ℝ} {L : ℝ} (hc : Cap T L)
    {s : ℕ} {S : Finset J} (hs : S.card ≤ s) (hl : 0 ≤ L)
    (x : J → V) (w : W) : val T S x w ≤ exp (s*L) := by
  have h := prod_le_prod₀ (s := S) (f := fun j => T j w (x j))
    (g := fun _ => exp L) (fun j _ => (hc j w (x j)).1) (fun j _ => (hc j w (x j)).2)
  rw [prod_const, ← Real.exp_nat_mul] at h
  exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hl))

private def ctr (T : J → W → V → ℝ) (S : Finset J) (x : J → V) (w : W) :=
  val T S x w - 1

variable [Fintype W]

private def good (π : Prob W) (T : J → W → V → ℝ) (a : ℝ) (S : Finset J)
    (x : J → V) : ℝ := if 1-a ≤ Z π T S x then 1 else 0

private def lost (π : Prob W) (T : J → W → V → ℝ) (a : ℝ) (S U : Finset J)
    (x : (J → V) × (J → V)) : Prop :=
  1-a ≤ Z π T S x.1 ∧ 1-a ≤ Z π T U x.2 ∧ Z2 π T S U x.1 x.2 < 1-7*a

private lemma gram_eq (π : Prob W) (T : J → W → V → ℝ) (S U : Finset J) (x y : J → V) :
    gram π (ctr T S) (ctr T U) x y = Z2 π T S U x y - Z π T S x - Z π T U y + 1 := by
  rw [gram, Z2, Z, Z, ← π.avg_sub, ← π.avg_sub]
  conv_rhs => rhs; rw [← π.avg_one]
  rw [← π.avg_add]
  apply avg_congr
  intro w
  unfold ctr
  ring

private lemma gram_le {π : Prob W} {T : J → W → V → ℝ}
    {s : ℕ} {L : ℝ} {S U : Finset J}
    (hl : 0 ≤ L) (hc : Cap T L) (hs : S.card ≤ s) (hu : U.card ≤ s)
    (x y : J → V) : gram π (ctr T S) (ctr T U) x y ≤ capGram s L := by
  have h₁ : 0 ≤ Z π T S x := π.avg_nonneg (val_nonneg hc _ _)
  have h₂ : 0 ≤ Z π T U y := π.avg_nonneg (val_nonneg hc _ _)
  have h₃ : Z2 π T S U x y ≤ exp (2*s*L) := by
    apply π.avg_le
    intro w
    have h := mul_le_mul (val_le hc hs hl x w) (val_le hc hu hl y w)
      (val_nonneg hc U y w) (Real.exp_pos _).le
    rw [← Real.exp_add, show (s:ℝ)*L+s*L = 2*s*L by ring] at h
    exact h
  have h₄ : 1 ≤ exp (2*s*L) := Real.one_le_exp_iff.mpr (by positivity)
  rw [gram_eq, capGram]
  linarith

private lemma moment_point {π : Prob W} {T : J → W → V → ℝ}
    {s n : ℕ} {L b a : ℝ} {S U : Finset J} (hn : Odd n)
    (hl : 0 ≤ L) (hc : Cap T L) (hs : S.card ≤ s) (hu : U.card ≤ s)
    (hb : 0 < b) (ha : b ≤ a) (x : (J → V) × (J → V)) :
    (good π T a S x.1 * good π T a U x.2) *
      gram π (ctr T S) (ctr T U) x.1 x.2 ^ n +
      (5*a)^n * (if lost π T a S U x then 1 else 0) ≤
    (3*a)^n + (capGram s L)^n * (if 1+b < Z2 π T S U x.1 x.2 then 1 else 0) := by
  have ha' : 0 < a := hb.trans_le ha
  have h₁ : 0 ≤ (3*a)^n := by positivity
  have h₂ : 0 ≤ (capGram s L)^n := by unfold capGram; positivity
  have h₃ : 0 ≤ (capGram s L)^n * (if 1+b < Z2 π T S U x.1 x.2 then 1 else 0) :=
    mul_nonneg h₂ (by split <;> norm_num)
  by_cases hx : 1-a ≤ Z π T S x.1
  · by_cases hy : 1-a ≤ Z π T U x.2
    · simp only [good, hx, hy, ite_true, one_mul]
      by_cases hbad : lost π T a S U x
      · rw [ite_eq_left hbad, mul_one]
        have hh : gram π (ctr T S) (ctr T U) x.1 x.2 ^ n ≤ -(5*a)^n := by
          rw [← hn.neg_pow, hn.pow_le_pow, gram_eq]
          linarith only [hx, hy, hbad.2.2]
        linarith only [hh, h₁, h₃]
      rw [ite_eq_right hbad, mul_zero, add_zero]
      by_cases high : 1+b < Z2 π T S U x.1 x.2
      · rw [ite_eq_left high, mul_one]
        exact (hn.pow_le_pow.mpr (gram_le hl hc hs hu _ _)).trans (le_add_of_nonneg_left h₁)
      · refine le_add_of_le_of_nonneg ?_ h₃
        rw [hn.pow_le_pow, gram_eq]
        linarith only [hx, hy, high, ha]
    · have hnot : ¬lost π T a S U x := fun h => hy h.2.1
      simpa only [good, hy, hnot, ite_false, mul_zero, zero_mul, add_zero] using
        (add_nonneg h₁ h₃)
  · have hnot : ¬lost π T a S U x := fun h => hx h.1
    simpa only [good, hx, hnot, ite_false, mul_zero, zero_mul, add_zero] using
      (add_nonneg h₁ h₃)

variable [Fintype J] [DecidableEq J] [Fintype V]

private lemma moment_upper {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {s n : ℕ} {L b a H : ℝ} {S U : Finset J} (hn : Odd n)
    (hl : 0 ≤ L) (hc : Cap T L) (hs : S.card ≤ s) (hu : U.card ≤ s)
    (hb : 0 < b) (ha : b ≤ a) (hd : DoubleUpper π ν T b H) :
    moment π (Prob.pi ν) n (ctr T S) (ctr T U) (good π T a S) (good π T a U) +
      (5*a)^n * ((Prob.pi ν).prod (Prob.pi ν)).mass (lost π T a S U) ≤
    (3*a)^n + (capGram s L)^n * (2/b * exp (-H)) := by
  let P := (Prob.pi ν).prod (Prob.pi ν)
  have htail := tail_prob P (fun x => Z2 π T S U x.1 x.2) hb (hd S U)
  have h := P.avg_mono (moment_point (π := π) hn hl hc hs hu hb ha)
  rw [Prob.avg_add, Prob.avg_const_mul, Prob.avg_add, Prob.avg_const, Prob.avg_const_mul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (by unfold capGram; positivity)))

private lemma merge_bound {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {s : ℕ} {L R b a H : ℝ} {S U : Finset J}
    (hl : 1 ≤ L) (hr : 1 ≤ R) (hb : 0 < b) (ha : b ≤ a)
    (hh : (100*radius s L R b)^5 ≤ H) (hc : Cap T L)
    (hs : S.card ≤ s) (hu : U.card ≤ s) (hd : DoubleUpper π ν T b H) :
    ((Prob.pi ν).prod (Prob.pi ν)).mass (lost π T a S U) ≤ 4 * decay s R := by
  obtain ⟨n, hn, hnum⟩ := choose_moment hl hr hb hh
  obtain ⟨ha₁, ha₂⟩ := hnum a ha
  have hl' : 0 ≤ L := by linarith
  have hSS := moment_upper hn hl' hc hs hs hb ha hd
  have hUU := moment_upper hn hl' hc hu hu hb ha hd
  have hSU := moment_upper hn hl' hc hs hu hb ha hd
  have hnn := moment_pos π (Prob.pi ν) n (ctr T S) (ctr T U) (good π T a S) (good π T a U)
  have hp : 0 < (5*a)^n := by have := hb.trans_le ha; positivity
  have hc₁ := mul_nonneg hp.le
    (((Prob.pi ν).prod (Prob.pi ν)).mass_nonneg (lost π T a S S))
  have hc₂ := mul_nonneg hp.le
    (((Prob.pi ν).prod (Prob.pi ν)).mass_nonneg (lost π T a U U))
  apply le_of_mul_le_mul_left _ hp
  linarith only [hSS, hUU, hSU, hnn, hc₁, hc₂, ha₁, ha₂]


/- Balanced subdivisions need only lower-tail control at the children.
   The inequality 7 (ceil(n/2))^5 ≤ n^5 holds for every n ≥ 2. -/
private def poor (π : Prob W) (T : J → W → V → ℝ) (b : ℝ) (S : Finset J)
    (x : J → V) : Prop :=
  (∀ j ∈ S, 1-b ≤ π.avg (fun w => T j w (x j))) ∧
    Z π T S x < 1-(S.card:ℝ)^5*b

omit [Fintype J] [Fintype V] [DecidableEq J] in
private lemma zero_Z (π : Prob W) (T : J → W → V → ℝ) (x : J → V) :
    Z π T ∅ x = 1 := by
  rw [Z, show val T ∅ x = fun _ => 1 by funext; simp [val], π.avg_one]

omit [Fintype J] [Fintype V] [DecidableEq J] in
private lemma one_Z (π : Prob W) (T : J → W → V → ℝ) (i : J) (x : J → V) :
    Z π T {i} x = π.avg (fun w => T i w (x i)) := by
  exact avg_congr π fun w => by simp [val]

omit [Fintype J] [Fintype V] in
private lemma merge_splice (π : Prob W) (T : J → W → V → ℝ) {A U : Finset J}
    (hd : Disjoint A U) (x y : J → V) :
    Z π T (A ∪ U) (splice A x y) = Z2 π T A U x y := by
  unfold Z Z2
  apply avg_congr
  intro w
  rw [val, prod_union hd, val, val]
  congr 1
  · apply prod_congr rfl
    exact fun j hj => by simp [splice,hj]
  · apply prod_congr rfl
    exact fun j hj => by simp [splice,disjoint_left.mp hd.symm hj]

private lemma mass_splice (ν : J → Prob V) (A : Finset J) (f : (J → V) → Prop) :
    (Prob.pi ν).mass f =
      ((Prob.pi ν).prod (Prob.pi ν)).mass (fun z => f (splice A z.1 z.2)) := by
  rw [Prob.mass, Prob.mass, Prob.avg_prod]
  exact (Prob.avg_pi_splice ν A (fun z => if f z then 1 else 0)).symm

private lemma merge_charges {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {b : ℝ} {A U : Finset J} (hd : Disjoint A U) (ha : A.card ≤ U.card)
    (ht : 7*(U.card:ℝ)^5*b ≤ ((A ∪ U).card:ℝ)^5*b) (hb : 0 < b) :
    (Prob.pi ν).mass (poor π T b (A ∪ U)) ≤
      (Prob.pi ν).mass (poor π T b A) + (Prob.pi ν).mass (poor π T b U) +
      ((Prob.pi ν).prod (Prob.pi ν)).mass (lost π T ((U.card:ℝ)^5*b) A U) := by
  let P := Prob.pi ν
  rw [mass_splice ν A]
  have hsub : (A.card:ℝ)^5*b ≤ (U.card:ℝ)^5*b := by gcongr
  let f := fun z : (J → V) × (J → V) => poor π T b (A ∪ U) (splice A z.1 z.2)
  have h := mass_add3 (P.prod P) f (fun z => poor π T b A z.1)
    (fun z => poor π T b U z.2) (lost π T ((U.card:ℝ)^5*b) A U)
  rw [mass_prod_first,mass_prod_second] at h
  apply h
  rintro ⟨x,y⟩ ⟨hg,hz⟩
  have hgA : ∀ j ∈ A, 1-b ≤ π.avg (fun w => T j w (x j)) :=
    fun j hj => by simpa [splice,hj] using hg j (mem_union_left _ hj)
  have hgU : ∀ j ∈ U, 1-b ≤ π.avg (fun w => T j w (y j)) :=
    fun j hj => by simpa [splice,disjoint_left.mp hd.symm hj] using hg j (mem_union_right _ hj)
  by_cases hx : Z π T A x < 1-(A.card:ℝ)^5*b
  · exact Or.inl ⟨hgA,hx⟩
  by_cases hy : Z π T U y < 1-(U.card:ℝ)^5*b
  · exact Or.inr (Or.inl ⟨hgU,hy⟩)
  refine Or.inr (Or.inr ⟨?_,le_of_not_gt hy,?_⟩)
  · change 1-(U.card:ℝ)^5*b ≤ Z π T A x
    linarith only [hx,hsub]
  · change Z2 π T A U x y < _
    rw [← merge_splice π T hd]
    exact hz.trans_le (by linarith only [ht])

private lemma seven_le {n u : ℕ} {b : ℝ} (h : 3*u ≤ 2*n) (hb : 0 < b) :
    7*(u:ℝ)^5*b ≤ (n:ℝ)^5*b := by
  have h' : 3*(u:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast h
  have hp := pow_le_pow_left₀ (by positivity) h' 5
  apply mul_le_mul_of_nonneg_right _ hb.le
  linarith only [show 0 ≤ (u:ℝ)^5 by positivity, hp]

private lemma poor_bound {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {s : ℕ} {L R b H : ℝ}
    (hl : 1 ≤ L) (hr : 1 ≤ R) (hb : 0 < b)
    (hh : (100*radius s L R b)^5 ≤ H) (hc : Cap T L)
    (hd : DoubleUpper π ν T b H)
    (S : Finset J) (hs : S.card ≤ s) :
    (Prob.pi ν).mass (poor π T b S) ≤ (S.card:ℝ)^2 * (4*decay s R) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hpos : 0 < decay s R := Real.exp_pos _
    by_cases hz : S.card = 0
    · rw [card_eq_zero.mp hz]
      have hn : ∀ x, ¬ poor π T b ∅ x := by
        intro x hx
        simpa [zero_Z] using hx.2
      rw [mass_false _ _ hn]
      positivity
    by_cases ho : S.card = 1
    · have hn : ∀ x, ¬ poor π T b S x := by
        obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp ho
        intro x hx
        have hlo := hx.1 i (mem_singleton_self _)
        exact (not_lt_of_ge hlo) (by simpa [one_Z] using hx.2)
      rw [mass_false _ _ hn]
      positivity
    obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (show S.card / 2 ≤ S.card by omega)
    let U := S \ A
    have hU : U ⊆ S := sdiff_subset
    have hu : U.card = S.card - A.card := card_sdiff_of_subset hA
    have hAu : A.card ≤ U.card := by omega
    have hds : Disjoint A U := disjoint_sdiff
    have hss : A ∪ U = S := union_sdiff_of_subset hA
    have hch : 3*U.card ≤ 2*S.card := by omega
    have ha₀ : 1 ≤ A.card := by omega
    have hu₀ : 1 ≤ U.card := by omega
    have hsmallA : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hA, fun e =>
      by have := congrArg Finset.card e; omega⟩
    have hsmallU : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hU, fun e =>
      by have := congrArg Finset.card e; omega⟩
    have hcA : A.card ≤ s := by omega
    have hcU : U.card ≤ s := by omega
    have hb' : b ≤ (U.card:ℝ)^5*b := by
      exact le_mul_of_one_le_left hb.le (one_le_pow₀ (by exact_mod_cast hu₀))
    have hm := merge_bound hl hr hb hb' hh hc hcA hcU hd
    have hm' := merge_charges (π := π) (T := T) (ν := ν) hds hAu
      (seven_le (by rw [hss]; exact hch) hb) hb
    rw [hss] at hm'
    refine hm'.trans ((add_le_add (add_le_add (ih A hsmallA hcA) (ih U hsmallU hcU)) hm).trans ?_)
    have hsum : (S.card:ℝ) = (A.card:ℝ) + U.card := by exact_mod_cast (by omega : S.card = A.card+U.card)
    have hm₀ : 1 ≤ (A.card:ℝ) * U.card :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast ha₀) (by exact_mod_cast hu₀)
    rw [hsum]
    nlinarith only [hpos, mul_le_mul_of_nonneg_right hm₀ hpos.le]

private lemma bad_high {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {b H : ℝ} (hb : 0 < b) (hu : DoubleUpper π ν T b H) (S : Finset J) :
    (Prob.pi ν).mass (fun x => 1+b < Z π T S x) ≤ 2/b * exp (-H) := by
  have h := tail_prob ((Prob.pi ν).prod (Prob.pi ν)) (fun x => Z2 π T S ∅ x.1 x.2) hb (hu S ∅)
  have he (x : (J → V) × (J → V)) : Z2 π T S ∅ x.1 x.2 = Z π T S x.1 := by
    unfold Z Z2
    exact avg_congr π fun w => by simp [val]
  rw [← mass_prod_first (Prob.pi ν) (Prob.pi ν)]
  exact (Prob.mass_mono _ (fun x h' => by rw [he]; exact h')).trans h

private lemma decay_total (s : ℕ) (R : ℝ) (hr : 1 ≤ R) :
    (s:ℝ)^2 * (4*decay s R) + decay s R ≤ exp (-R) := by
  have h₁ : (s:ℝ)^2*4+1 ≤ exp (4*s) := by
    have h := Real.add_one_le_exp (2*(s:ℝ))
    calc
      _ ≤ (2*(s:ℝ)+1)^2 := by nlinarith
      _ ≤ (exp (2*(s:ℝ)))^2 := pow_le_pow_left₀ (by positivity) h 2
      _ = exp (4*s) := by rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  have hd : 0 < decay s R := Real.exp_pos _
  calc
    _ = ((s:ℝ)^2*4+1)*decay s R := by ring
    _ ≤ exp (4*s)*decay s R := mul_le_mul_of_nonneg_right h₁ hd.le
    _ ≤ _ := by rw [decay, ← Real.exp_add, Real.exp_le_exp]; linarith

private lemma masked {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {S : Finset J} {s : ℕ} {L R b H : ℝ} (hs : S.card ≤ s) (hs1 : 1 ≤ s)
    (hl : 1 ≤ L) (hr : 1 ≤ R) (hbr : b ∈ Set.Ioc (0:ℝ) (1/10))
    (hh : (100*radius s L R b)^5 ≤ H) (hc : Cap T L) (hu : DoubleUpper π ν T b H) :
    (Prob.pi ν).mass (fun x =>
      (∀ j ∈ S, 1-b ≤ π.avg (fun w => T j w (x j))) ∧
      (10*(s:ℝ))^5*b < |Z π T S x - 1|) ≤ exp (-R) := by
  have hb := hbr.1
  have hlow := poor_bound hl hr hb hh hc hu S hs
  have hhigh := (bad_high hb hu S).trans (upper_decay hl hr hb hh)
  have hd : 0 < decay s R := Real.exp_pos _
  have hss : (1:ℝ) ≤ s := by exact_mod_cast hs1
  have h₁ : (S.card:ℝ)^5 * b ≤ (10*(s:ℝ))^5*b := by
    have : (S.card:ℝ) ≤ 10*(s:ℝ) := by
      have : (S.card:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    gcongr
  have h₂ : b ≤ (10*(s:ℝ))^5*b :=
    le_mul_of_one_le_left hb.le (one_le_pow₀ (by linarith))
  refine (mass_add _ _ (poor π T b S) (fun x => 1+b < Z π T S x) ?_).trans ?_
  · rintro x ⟨hg,hz⟩
    rcases lt_abs.mp hz with h | h
    · exact Or.inr (by linarith only [h, h₂])
    · exact Or.inl ⟨hg, by linarith only [h,h₁]⟩
  · refine (add_le_add hlow hhigh).trans (le_trans ?_ (decay_total s R hr))
    gcongr


/- Deleting a leaf is just a resampling at one coordinate. The centre
   multiplier may use all coordinates except the ones being removed. -/
private lemma update_avg (ν : J → Prob V) (i : J) (f : (J → V) → ℝ) :
    (Prob.pi ν).avg (fun x => (ν i).avg (fun v => f (Function.update x i v))) =
      (Prob.pi ν).avg f := by
  refine Eq.trans ?_ (Prob.avg_pi_splice ν {i}ᶜ f)
  refine avg_congr _ fun x => ?_
  rw [← Prob.avg_pi_apply ν i]
  apply avg_congr
  intro y
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [splice]
  · simp [splice,h]

omit [Fintype J] [DecidableEq J] in
private lemma scaled_upper {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {δ H : ℝ} (hu : Upper π ν T δ H) (i : J) {u : W → ℝ} {v : V → ℝ}
    {C : ℝ} (hub : ∀ w, 0 ≤ u w ∧ u w ≤ exp C) (hv : Mask v) :
    (ν i).avg (fun x => v x * π.avg (fun w => u w * T i w x)) ≤
      (1+δ)*π.avg u*(ν i).avg v + exp (C-H) := by
  let u' := fun w => u w / exp C
  have hp := Real.exp_pos C
  have hu' : Mask u' := by
    intro w
    exact ⟨div_nonneg (hub w).1 hp.le, (div_le_one hp).mpr (hub w).2⟩
  have hc (w : W) : exp C * u' w = u w := by
    unfold u'
    field_simp
  have hmean : exp C * π.avg u' = π.avg u := by
    rw [← Prob.avg_const_mul]
    exact avg_congr π hc
  calc
    _ = exp C * π.avg (fun w => (ν i).avg (fun x => T i w x * u' w * v x)) := by
      rw [Prob.avg_comm π (ν i), ← Prob.avg_const_mul]
      apply avg_congr
      intro x
      rw [← Prob.avg_const_mul, ← Prob.avg_const_mul]
      apply avg_congr
      intro w
      calc
        _ = v x * (exp C*u' w) * T i w x := by rw [hc,mul_assoc]
        _ = _ := by ring
    _ ≤ exp C * ((1+δ)*π.avg u'*(ν i).avg v + exp (-H)) :=
      mul_le_mul_of_nonneg_left (hu i u' v hu' hv) hp.le
    _ = _ := by
      rw [mul_add, ← Real.exp_add, sub_eq_add_neg, ← hmean]
      ring

private def bill (π : Prob W) (ν : J → Prob V)
    (M : (J → V) → ℝ) (F : W → (J → V) → ℝ) : ℝ :=
  (Prob.pi ν).avg (fun x => M x * π.avg (fun w => F w x))

private lemma delete_one {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {δ H : ℝ} (hu : Upper π ν T δ H) (i : J)
    {M : (J → V) → ℝ} (hm : Mask M) {F : W → (J → V) → ℝ}
    {C : ℝ} (hf : ∀ w x, 0 ≤ F w x ∧ F w x ≤ exp C)
    (hind : ∀ w x v, F w (Function.update x i v) = F w x) :
    bill π ν M (fun w x => F w x * T i w (x i)) ≤
      (1+δ)*bill π ν M F + exp (C-H) := by
  unfold bill
  rw [← update_avg ν i, ← update_avg ν i (fun x => M x * π.avg (fun w => F w x))]
  conv_rhs =>
    rhs
    rw [← (Prob.pi ν).avg_const (exp (C-H))]
  rw [← Prob.avg_const_mul, ← Prob.avg_add]
  refine Prob.avg_mono _ fun x => ?_
  simp only [hind, Function.update_self, Prob.avg_mul]
  rw [mul_comm ((ν i).avg _), ← mul_assoc]
  exact scaled_upper hu i (fun w => hf w x) (fun v => hm (Function.update x i v))

private lemma power_inflation {s d : ℕ} {δ b : ℝ}
    (hd : d ≤ s) (hs : 1 ≤ s) (hb : 0 < b) (hb' : b ≤ 1/10)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ b/(100*(s:ℝ))) :
    (1+δ)^d ≤ 1+b/10 := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have h₁ : 1+δ ≤ exp δ := by linarith [Real.add_one_le_exp δ]
  refine (pow_le_pow_right₀ (by linarith : 1 ≤ 1+δ) hd).trans
    ((pow_le_pow_left₀ (by positivity) h₁ s).trans ?_)
  rw [← Real.exp_nat_mul]
  have hsmall : (s:ℝ)*δ ≤ b/100 := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 100*(s:ℝ))).mp hδ'
    linarith
  refine (Real.exp_le_exp.mpr hsmall).trans ?_
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(b/100)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(b/100)))
    (show 0 ≤ 1+b/10 by positivity)
  nlinarith

private lemma delete_bill {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {s : ℕ} {L δ H : ℝ} (hc : Cap T L) (hu : Upper π ν T δ H)
    (hl : 0 ≤ L) (hδ : 0 ≤ δ) {M : (J → V) → ℝ} (hm : Mask M)
    {F : W → (J → V) → ℝ} (hf : ∀ w x, 0 ≤ F w x ∧ F w x ≤ exp (s*L))
    (S : Finset J) (hs : S.card ≤ s)
    (hind : ∀ i ∈ S, ∀ w x v, F w (Function.update x i v) = F w x) :
    bill π ν M (fun w x => F w x * val T S x w) ≤
      (1+δ)^S.card * (bill π ν M F + S.card * exp (2*s*L-H)) := by
  induction S using Finset.induction_on with
  | empty => simp [val]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hs ⊢
    have hs' : S.card ≤ s := by omega
    let U := fun w x => F w x * val T S x w
    have hU : ∀ w x, 0 ≤ U w x ∧ U w x ≤ exp (2*s*L) := by
      intro w x
      refine ⟨mul_nonneg (hf w x).1 (val_nonneg hc S x w), ?_⟩
      have h := mul_le_mul (hf w x).2 (val_le hc hs' hl x w)
        (val_nonneg hc S x w) (Real.exp_pos _).le
      rwa [← Real.exp_add, show (s:ℝ)*L+s*L = 2*s*L by ring] at h
    have hUi : ∀ w x v, U w (Function.update x i v) = U w x := by
      intro w x v
      unfold U
      rw [hind i (mem_insert_self ..)]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    have hex : (fun w x => F w x * val T (insert i S) x w) =
        (fun w x => U w x * T i w (x i)) := by
      funext w x
      simp only [U,val,prod_insert hi]
      ring
    rw [hex]
    have ih' : bill π ν M U ≤ _ :=
      ih hs' (fun j hj => hind j (mem_insert_of_mem hj))
    refine (delete_one hu i hm hU hUi).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left ih' (by positivity : 0 ≤ 1+δ)) le_rfl).trans ?_
    have hp : 1 ≤ (1+δ)^(S.card+1) := one_le_pow₀ (by linarith)
    rw [Nat.cast_add, Nat.cast_one, pow_succ] at *
    nlinarith only [mul_le_mul_of_nonneg_right hp (Real.exp_pos (2*s*L-H)).le]


private def err (s : ℕ) (L H : ℝ) := 2*(s:ℝ)*exp (2*s*L-H)

private lemma weighted_upper {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {s : ℕ} {L δ H b : ℝ} (hc : Cap T L) (hu : Upper π ν T δ H)
    (hl : 0 ≤ L) (hδ : 0 ≤ δ) (hδ' : δ ≤ b/(100*(s:ℝ)))
    (hb : 0 < b) (hb' : b ≤ 1/10) (hs : 1 ≤ s)
    {M : (J → V) → ℝ} (hm : Mask M)
    {F : W → (J → V) → ℝ} (hf : ∀ w x, 0 ≤ F w x ∧ F w x ≤ exp (s*L))
    (S : Finset J) (hS : S.card ≤ s)
    (hind : ∀ i ∈ S, ∀ w x v, F w (Function.update x i v) = F w x) :
    (Prob.pi ν).avg (fun x => M x * π.avg (fun w => F w x * val T S x w)) ≤
      (1+b/10) * (Prob.pi ν).avg (fun x => M x * π.avg (fun w => F w x)) + err s L H := by
  have hp := power_inflation hS hs hb hb' hδ hδ'
  have hn : 0 ≤ bill π ν M F := (Prob.pi ν).avg_nonneg fun x =>
    mul_nonneg (hm x).1 (π.avg_nonneg fun w => (hf w x).1)
  refine (delete_bill hc hu hl hδ hm hf S hS hind).trans ?_
  rw [mul_add, err, ← mul_assoc ((1+δ)^S.card) (S.card:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_right hp hn)
    (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : (1+δ)^S.card ≤ 2)
      (by exact_mod_cast hS) (by positivity) (by norm_num)) (Real.exp_pos _).le)

private lemma single_upper {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {s : ℕ} {L δ H b : ℝ} (hc : Cap T L) (hu : Upper π ν T δ H)
    (hl : 0 ≤ L) (hδ : 0 ≤ δ) (hδ' : δ ≤ b/(100*(s:ℝ)))
    (hb : 0 < b) (hb' : b ≤ 1/10) (hs : 1 ≤ s)
    {M : (J → V) → ℝ} (hm : Mask M)
    (S : Finset J) (hS : S.card ≤ s) :
    (Prob.pi ν).avg (fun x => M x * Z π T S x) ≤
      (1+b/10) * (Prob.pi ν).avg M + err s L H := by
  have hF : ∀ (_ : W) (_ : J → V), 0 ≤ (1:ℝ) ∧ (1:ℝ) ≤ exp (s*L) :=
    fun _ _ => ⟨zero_le_one, Real.one_le_exp_iff.mpr (by positivity)⟩
  have h := weighted_upper (F := fun _ _ => 1) hc hu hl hδ hδ' hb hb' hs hm hF S hS
    (fun _ _ _ _ _ => rfl)
  simpa only [Z, one_mul, Prob.avg_one, mul_one] using h

private lemma split_height {s : ℕ} {L R b H : ℝ}
    (hl : 1 ≤ L) (hr : 1 ≤ R) (hb : 0 < b)
    (hh : (100*radius s L R b)^6 ≤ H) :
    (100*radius s L R b)^5 ≤ H/2 ∧ 3 * err s L H ≤ exp (-(H/2)) := by
  let X := radius s L R b
  have hb' : 0 < 1/b := by positivity
  have hx : 1 ≤ X := by unfold X radius; linarith
  have hs : (s:ℝ) ≤ X := by unfold X radius; linarith
  have hl' : L ≤ X := by unfold X radius; linarith
  have hx' : 1 ≤ 100*X := by linarith
  have hx₂ : (100*X)^2 ≤ H := (pow_le_pow_right₀ hx' (by decide : 2 ≤ 6)).trans hh
  constructor
  · change (100*X)^5 ≤ H/2
    have h : 2*(100*X)^5 ≤ (100*X)^6 := by
      rw [pow_succ _ 5, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith only [h.trans hh]
  · have hsmall : 6*s+2*s*L ≤ H/2 := by
      nlinarith only [hx₂,hs,hx,mul_le_mul hs hl' (by linarith) (by linarith)]
    rw [err, ← mul_assoc, show 3*(2*(s:ℝ))=6*s by ring]
    refine (mul_le_mul_of_nonneg_right (exp_le_cost (6*s)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hsmall]

private lemma double_upper {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {s : ℕ} {L R b δ H : ℝ} (hs : Fintype.card J ≤ s) (hs1 : 1 ≤ s)
    (hl : 1 ≤ L) (hr : 1 ≤ R) (hb : 0 < b) (hb1 : b ≤ 1/10)
    (hd : 0 ≤ δ) (hd1 : δ ≤ b/(100*(s:ℝ)))
    (hh : (100*radius s L R b)^6 ≤ H)
    (hc : Cap T L) (hu : Upper π ν T δ H) :
    DoubleUpper π ν T b (H/2) := by
  intro S U M hm
  let P := Prob.pi ν
  let M' := fun x => P.avg (fun y => M (x,y))
  have hm' : Mask M' := fun x =>
    ⟨P.avg_nonneg fun y => (hm (x,y)).1, P.avg_le fun y => (hm (x,y)).2⟩
  have hl' : 0 ≤ L := by linarith
  have hS : S.card ≤ s := (card_le_univ S).trans hs
  have hU : U.card ≤ s := (card_le_univ U).trans hs
  have hup := single_upper hc hu hl' hd hd1 hb hb1 hs1 hm' S hS
  have hcst := (split_height hl hr hb hh).2
  have he : 0 ≤ err s L H := by unfold err; positivity
  rw [Prob.avg_prod, Prob.avg_prod]
  calc
    _ ≤ P.avg (fun x => (1+b/10)*(M' x * Z π T S x) + err s L H) := by
      apply P.avg_mono
      intro x
      have hF : ∀ w (_ : J → V), 0 ≤ val T S x w ∧ val T S x w ≤ exp (s*L) :=
        fun w _ => ⟨val_nonneg hc _ _ _, val_le hc hS hl' _ _⟩
      have hy := weighted_upper (M := fun y => M (x,y)) (F := fun w _ => val T S x w)
        hc hu hl' hd hd1 hb hb1 hs1 (fun y => hm (x,y)) hF U hU (fun _ _ _ _ _ => rfl)
      rw [Prob.avg_mul] at hy
      exact hy
    _ ≤ (1+b/10)*((1+b/10)*P.avg M' + err s L H) + err s L H := by
      rw [Prob.avg_add, Prob.avg_const_mul, Prob.avg_const]
      exact add_le_add (mul_le_mul_of_nonneg_left hup (by positivity)) le_rfl
    _ ≤ (1+b/2) * P.avg M' + exp (-(H/2)) := by
      have ha : (1+b/10)^2 ≤ 1+b/2 := by nlinarith
      have ha' : 1+b/10+1 ≤ 3 := by linarith
      have hm₀ : 0 ≤ P.avg M' := P.avg_nonneg fun x => (hm' x).1
      linarith only [mul_le_mul_of_nonneg_right ha hm₀,
        mul_le_mul_of_nonneg_right ha' he, hcst]

private lemma ordinary {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    (S : Finset J) {s : ℕ} {L R b δ H : ℝ} (hs : Fintype.card J ≤ s) (hs1 : 1 ≤ s)
    (hl : 1 ≤ L) (hr : 1 ≤ R) (hb : 0 < b) (hb1 : b ≤ 1/10)
    (hd : 0 ≤ δ) (hd1 : δ ≤ b/(100*(s:ℝ)))
    (hh : (100*radius s L R b)^6 ≤ H)
    (hc : Cap T L) (hu : Upper π ν T δ H) :
    (Prob.pi ν).mass (fun x =>
      (∀ j ∈ S, 1-b ≤ π.avg (fun w => T j w (x j))) ∧
      (10*(s:ℝ))^5*b < |Z π T S x - 1|) ≤ exp (-R) :=
  masked ((card_le_univ S).trans hs) hs1 hl hr ⟨hb,hb1⟩ (split_height hl hr hb hh).1 hc
    (double_upper hs hs1 hl hr hb hb1 hd hd1 hh hc hu)


/- For a signed mark use the two masks (1 ± f)/2. Their projections are
   compared directly to the projection on the retained set A. -/
private def swing (π : Prob W) (T : J → W → V → ℝ) (f : W → (J → V) → ℝ)
    (S : Finset J) (x : J → V) :=
  π.avg (fun w => f w x * val T S x w)

private lemma projection_upper {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {s : ℕ} {L δ H b : ℝ} (hc : Cap T L) (hu : Upper π ν T δ H)
    (hl : 0 ≤ L) (hδ : 0 ≤ δ) (hδ' : δ ≤ b/(100*(s:ℝ)))
    (hb : 0 < b) (hb' : b ≤ 1/10) (hs : 1 ≤ s)
    {M : (J → V) → ℝ} (hm : Mask M)
    {S A : Finset J} (hS : S.card ≤ s) (hA : A ⊆ S)
    {f : W → (J → V) → ℝ} (hf : ∀ w, Mask (f w)) (hdep : ∀ w, Depends A (f w)) :
    (Prob.pi ν).avg (fun x => M x * swing π T f S x) ≤
      (1+b/10)*(Prob.pi ν).avg (fun x => M x * swing π T f A x) + err s L H := by
  let F := fun w x => f w x * val T A x w
  have h₁ : ∀ w x, 0 ≤ F w x ∧ F w x ≤ exp (s*L) := by
    intro w x
    exact ⟨mul_nonneg (hf w x).1 (val_nonneg hc A x w),
      (mul_le_of_le_one_left (val_nonneg hc A x w) (hf w x).2).trans
        (val_le hc ((card_le_card hA).trans hS) hl x w)⟩
  have h₂ : ∀ i ∈ S \ A, ∀ w x v, F w (Function.update x i v) = F w x := by
    intro i hi w x v
    have eq : ∀ j ∈ A, Function.update x i v j = x j :=
      fun j hj => Function.update_of_ne (show j ≠ i from
        fun e => (mem_sdiff.mp hi).2 (e ▸ hj)) _ _
    unfold F
    rw [hdep w _ _ eq]
    congr 1
    apply prod_congr rfl
    intro j hj
    rw [eq j hj]
  have h₃ : (fun w x => F w x * val T (S \ A) x w) =
      (fun w x => f w x * val T S x w) := by
    funext w x
    unfold F val
    rw [mul_assoc, mul_comm (∏ j ∈ A, T j w (x j)), prod_sdiff hA]
  have h := weighted_upper hc hu hl hδ hδ' hb hb' hs hm h₁ _
    ((card_le_card sdiff_subset).trans hS) h₂
  have h₄ (w : W) (x : J → V) := congrFun (congrFun h₃ w) x
  simp only [h₄] at h
  exact h

section
variable {X : Type} [Fintype X]

private lemma increment_tail (μ : Prob X) (g h : X → ℝ) {b A : ℝ}
    (hb : 0 < b)
    (hu : ∀ M : X → ℝ, Mask M →
      μ.avg (fun x => M x * g x) ≤ (1+b/10)*μ.avg (fun x => M x * h x) + A) :
    μ.mass (fun x => h x ≤ 1 ∧ h x+b < g x) ≤ 2/b*A := by
  let B x := h x ≤ 1 ∧ h x+b < g x
  let M x : ℝ := if B x then 1 else 0
  have hm : Mask M := by intro x; unfold M; split <;> norm_num
  have h₁ : μ.avg (fun x => M x * h x) ≤ μ.avg M := by
    apply μ.avg_mono
    intro x
    by_cases h' : B x
    · simpa [M,h'] using h'.1
    · simp [M,h']
  have h₂ : μ.avg (fun x => M x * h x) + μ.avg M*b ≤ μ.avg (fun x => M x * g x) := by
    rw [← μ.avg_mul, ← μ.avg_add]
    apply μ.avg_mono
    intro x
    by_cases h' : B x
    · simpa [M,h'] using h'.2.le
    · simp [M,h']
  change μ.mass B ≤ _
  have hid : μ.mass B = μ.avg M := by
    apply avg_congr
    intro x
    by_cases hx : B x <;> simp [M,hx]
  rw [hid]
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  have hn := μ.avg_nonneg (f := M) (fun x => (hm x).1)
  nlinarith only [h₂.trans (hu M hm), mul_le_mul_of_nonneg_right h₁ hb.le,
    mul_nonneg hn hb.le]

end

private def lightMark (d : ℝ) (f : W → (J → V) → ℝ) (w : W) (x : J → V) :=
  (1+d*f w x)/2

omit [Fintype J] [Fintype V] [DecidableEq J] [Fintype W] in
private lemma light_mask {f : W → (J → V) → ℝ} {d : ℝ}
    (hf : ∀ w x, |f w x| ≤ 1) (hd : |d| ≤ 1) (w : W) : Mask (lightMark d f w) := by
  intro x
  have h : |d*f w x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans (hf w x)
  unfold lightMark
  constructor <;> linarith [abs_le.mp h |>.1, abs_le.mp h |>.2]

omit [Fintype J] [Fintype V] [DecidableEq J] in
private lemma swing_light (π : Prob W) (T : J → W → V → ℝ) (f : W → (J → V) → ℝ)
    (S : Finset J) (x : J → V) (d : ℝ) :
    swing π T (lightMark d f) S x = (Z π T S x + d*swing π T f S x)/2 := by
  unfold swing Z
  rw [← Prob.avg_const_mul, ← Prob.avg_add, div_eq_mul_inv, ← Prob.avg_mul]
  refine avg_congr π fun w => ?_
  unfold lightMark
  ring

omit [Fintype J] [Fintype V] [DecidableEq J] in
private lemma swing_le {π : Prob W} {T : J → W → V → ℝ} {f : W → (J → V) → ℝ}
    (S : Finset J) (x : J → V) {L : ℝ} (hc : Cap T L) (hf : ∀ w, Mask (f w)) :
    swing π T f S x ≤ Z π T S x :=
  π.avg_mono fun w => mul_le_of_le_one_left (val_nonneg hc S x w) (hf w x).2

omit [Fintype J] [Fintype V] [DecidableEq J] in
private lemma retained_one {π : Prob W} {T : J → W → V → ℝ} {S A : Finset J}
    {x : J → V} (hA : A ⊆ S) (hA1 : A.card ≤ 1)
    (h : ∀ j ∈ S, π.avg (fun w => T j w (x j)) = 1) :
    Z π T A x = 1 := by
  rcases Nat.eq_zero_or_pos A.card with h₀|h₀
  · rw [card_eq_zero.mp h₀, zero_Z]
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
  rw [one_Z]
  exact h i (hA (mem_singleton_self _))


private lemma signed_height {s : ℕ} {L R b H : ℝ}
    (hl : 1 ≤ L) (hr : 1 ≤ R) (hb : 0 < b)
    (hh : (1000*radius s L R b)^8 ≤ H) :
    (100*radius s L (R+2) b)^6 ≤ H := by
  have hx : 1 ≤ radius s L R b := by unfold radius; linarith [show 0 < 1/b by positivity]
  have heq : radius s L (R+2) b = radius s L R b + 2 := by unfold radius; ring
  rw [heq]
  exact (pow_le_pow_left₀ (by positivity)
    (by linarith : 100*(radius s L R b+2) ≤ 1000*radius s L R b) 6).trans
      ((pow_le_pow_right₀ (by linarith : 1 ≤ 1000*radius s L R b) (by decide : 6 ≤ 8)).trans hh)

private lemma signed_gap {s : ℕ} {b : ℝ} (hs : 1 ≤ s) (hb : 0 < b) :
    (10*(s:ℝ))^5*b+2*b ≤ (100*(s:ℝ))^7*b := by
  have h : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hb.le
  have h₁ := one_le_pow₀ (n := 5) h
  have h₂ := pow_le_pow_right₀ h (show 5 ≤ 7 by decide)
  linarith only [h₁,h₂]

private lemma upper_event {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {S A : Finset J} {s : ℕ} {L R b δ H : ℝ}
    (hs : Fintype.card J ≤ s) (hs1 : 1 ≤ s)
    (hl : 1 ≤ L) (hr : 1 ≤ R) (hb : 0 < b) (hb1 : b ≤ 1/10)
    (hd : 0 ≤ δ) (hd1 : δ ≤ b/(100*(s:ℝ)))
    (hh : (100*radius s L R b)^6 ≤ H)
    (hc : Cap T L) (hu : Upper π ν T δ H)
    (hA : A ⊆ S) {f : W → (J → V) → ℝ}
    (hf : ∀ w, Mask (f w)) (hdep : ∀ w, Depends A (f w)) :
    (Prob.pi ν).mass (fun x =>
       swing π T f A x ≤ 1 ∧ swing π T f A x + b < swing π T f S x) ≤ exp (-R) := by
  have hS := (card_le_univ S).trans hs
  have h := increment_tail (Prob.pi ν) (swing π T f S) (swing π T f A) hb
    (A := err s L H) (fun _ hm =>
      projection_upper hc hu (by linarith) hd hd1 hb hb1 hs1 hm hS hA hf hdep)
  obtain ⟨h₁,h₂⟩ := split_height hl hr hb hh
  have hle : err s L H ≤ exp (-(H/2)) := by
    have hnn : 0 ≤ err s L H := by unfold err; positivity
    linarith only [hnn,h₂]
  have hp : 0 < 2/b := by positivity
  refine h.trans ((mul_le_mul_of_nonneg_left hle hp.le).trans
    ((upper_decay hl hr hb h₁).trans ?_))
  rw [decay, Real.exp_le_exp]
  linarith

private lemma signed {π : Prob W} {ν : J → Prob V} {T : J → W → V → ℝ}
    {S A : Finset J} {s : ℕ} {L R b δ H : ℝ}
    (hs : Fintype.card J ≤ s) (hs1 : 1 ≤ s)
    (hl : 1 ≤ L) (hr : 1 ≤ R) (hb : 0 < b) (hb1 : b ≤ 1/10)
    (hd : 0 ≤ δ) (hd1 : δ ≤ b/(100*(s:ℝ)))
    (hh : (1000*radius s L R b)^8 ≤ H)
    (hc : Cap T L) (hu : Upper π ν T δ H)
    (hA : A ⊆ S) (hA1 : A.card ≤ 1) (f : W → (J → V) → ℝ)
    (hf : ∀ w x, |f w x| ≤ 1) (hdep : ∀ w, Depends A (f w)) :
    (Prob.pi ν).mass (fun x =>
      (∀ j ∈ S, π.avg (fun w => T j w (x j)) = 1) ∧
      (100*(s:ℝ))^7*b < |swing π T f S x - swing π T f A x|) ≤ exp (-R) := by
  let hit (d : ℝ) (x : J → V) :=
    swing π T (lightMark d f) A x ≤ 1 ∧
      swing π T (lightMark d f) A x + b < swing π T (lightMark d f) S x
  let fail (x : J → V) :=
    (∀ j ∈ S, 1-b ≤ π.avg (fun w => T j w (x j))) ∧
      (10*(s:ℝ))^5*b < |Z π T S x - 1|
  have hH := signed_height hl hr hb hh
  have hr' : 1 ≤ R+2 := by linarith
  have bad : (Prob.pi ν).mass fail ≤ exp (-(R+2)) :=
    ordinary S hs hs1 hl hr' hb hb1 hd hd1 hH hc hu
  have pos (d : ℝ) (hd' : |d| ≤ 1) :
      (Prob.pi ν).mass (hit d) ≤ exp (-(R+2)) := by
    have hdep' : ∀ w, Depends A (lightMark d f w) := fun w x y e => by
      unfold lightMark
      rw [hdep w x y e]
    exact upper_event hs hs1 hl hr' hb hb1 hd hd1 hH hc hu hA (light_mask hf hd') hdep'
  refine (mass_add3 _ _ fail (hit 1) (hit (-1)) ?_).trans ?_
  · rintro x ⟨hbase,hhit⟩
    by_cases he : fail x
    · exact Or.inl he
    have he' : |Z π T S x - 1| ≤ (10*(s:ℝ))^5*b := by
      exact le_of_not_gt fun h => he ⟨fun j hj => by rw [hbase j hj]; linarith,h⟩
    have hA' := retained_one hA hA1 hbase
    have hl₁ := (abs_le.mp he').1
    have hs' := signed_gap hs1 hb
    have hmk (d : ℝ) (hd' : |d| ≤ 1) : swing π T (lightMark d f) A x ≤ 1 :=
      (swing_le A x hc (light_mask hf hd')).trans_eq hA'
    right
    rcases lt_abs.mp hhit with hx|hx
    · left
      refine ⟨hmk 1 (by norm_num), ?_⟩
      rw [swing_light, swing_light, hA']
      linarith only [hl₁,hs',hx]
    · right
      refine ⟨hmk (-1) (by norm_num), ?_⟩
      rw [swing_light, swing_light, hA']
      linarith only [hl₁,hs',hx]
  · refine (add_le_add (add_le_add bad (pos 1 (by norm_num))) (pos (-1) (by norm_num))).trans ?_
    have h₀ : 3 ≤ exp 2 := by linarith [Real.add_one_le_exp 2]
    have hh' := mul_le_mul_of_nonneg_right h₀ (Real.exp_pos (-(R+2))).le
    rw [← Real.exp_add, show 2+ -(R+2) = -R by ring] at hh'
    linarith only [hh']

end PairStar
section
variable {W J V : Type} [Fintype W] [Fintype J] [DecidableEq J] [Fintype V]

theorem pair_star_masked (π : Prob W) (ν : J → Prob V) (T : J → W → V → ℝ)
    (S : Finset J) (s : ℕ) (L R b H : ℝ) (hs : S.card ≤ s) (hs1 : 1 ≤ s)
    (hl : 1 ≤ L) (hr : 1 ≤ R) (hb : 0 < b) (hb1 : b ≤ 1/10)
    (hh : (100*((s:ℝ)+L+R+1/b))^5 ≤ H)
    (hc : PairStar.Cap T L) (hu : PairStar.DoubleUpper π ν T b H) :
    (Prob.pi ν).mass (fun x =>
      (∀ j ∈ S, 1-b ≤ π.avg (fun w => T j w (x j))) ∧
      (10*(s:ℝ))^5*b < |PairStar.Z π T S x - 1|) ≤ Real.exp (-R) := by
  exact PairStar.masked hs hs1 hl hr ⟨hb,hb1⟩ hh hc hu

theorem pair_star (π : Prob W) (ν : J → Prob V) (T : J → W → V → ℝ)
    (S : Finset J) (s : ℕ) (L R b δ H : ℝ) (hs : Fintype.card J ≤ s) (hs1 : 1 ≤ s)
    (hl : 1 ≤ L) (hr : 1 ≤ R) (hb : 0 < b) (hb1 : b ≤ 1/10)
    (hd : 0 ≤ δ) (hd1 : δ ≤ b/(100*(s:ℝ)))
    (hh : (100*((s:ℝ)+L+R+1/b))^6 ≤ H)
    (hc : PairStar.Cap T L) (hu : PairStar.Upper π ν T δ H) :
    (Prob.pi ν).mass (fun x =>
      (∀ j ∈ S, 1-b ≤ π.avg (fun w => T j w (x j))) ∧
      (10*(s:ℝ))^5*b < |PairStar.Z π T S x - 1|) ≤ Real.exp (-R) := by
  exact PairStar.ordinary S hs hs1 hl hr hb hb1 hd hd1 hh hc hu

theorem pair_star_signed (π : Prob W) (ν : J → Prob V) (T : J → W → V → ℝ)
    (S A : Finset J) (s : ℕ) (L R b δ H : ℝ) (hs : Fintype.card J ≤ s) (hs1 : 1 ≤ s)
    (hl : 1 ≤ L) (hr : 1 ≤ R) (hb : 0 < b) (hb1 : b ≤ 1/10)
    (hd : 0 ≤ δ) (hd1 : δ ≤ b/(100*(s:ℝ)))
    (hh : (1000*((s:ℝ)+L+R+1/b))^8 ≤ H)
    (hc : PairStar.Cap T L) (hu : PairStar.Upper π ν T δ H)
    (hA : A ⊆ S) (hA1 : A.card ≤ 1) (f : W → (J → V) → ℝ)
    (hf : ∀ w x, |f w x| ≤ 1) (hdep : ∀ w, Depends A (f w)) :
    (Prob.pi ν).mass (fun x =>
      (∀ j ∈ S, π.avg (fun w => T j w (x j)) = 1) ∧
      (100*(s:ℝ))^7*b <
        |π.avg (fun w => f w x * PairStar.val T S x w) -
         π.avg (fun w => f w x * PairStar.val T A x w)|) ≤ Real.exp (-R) := by
  exact PairStar.signed hs hs1 hl hr hb hb1 hd hd1 hh hc hu hA hA1 f hf hdep
end

end R3

end

/-! Finite fiber integrals for the marginal fitting step of §3 of the
manuscript submitted by Ryan Alweiss, Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

section SumTools
variable {α : Type} [Fintype α]

def W (μ f : α → ℝ) : ℝ := ∑ x, μ x * f x

lemma W_add (μ f g : α → ℝ) :
    W μ (fun x => f x + g x) = W μ f + W μ g := by
  simp only [W,mul_add,sum_add_distrib]

lemma W_sub (μ f g : α → ℝ) :
    W μ (fun x => f x - g x) = W μ f - W μ g := by
  simp only [W,mul_sub,sum_sub_distrib]

lemma W_mul (μ f : α → ℝ) (c : ℝ) :
    W μ (fun x => f x * c) = W μ f * c := by
  simp only [W,← mul_assoc,sum_mul]

lemma W_cmul (μ f : α → ℝ) (c : ℝ) :
    W μ (fun x => c * f x) = c * W μ f := by
  simp only [W,mul_sum,mul_left_comm c]

lemma W_sum {ι : Type} (μ : α → ℝ) (S : Finset ι) (f : ι → α → ℝ) :
    W μ (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, W μ (f i) := by
  simp only [W,mul_sum]
  rw [sum_comm]

lemma W_mono {μ f g : α → ℝ} (hn : ∀ x, 0 ≤ μ x)
    (h : ∀ x, 0 < μ x → f x ≤ g x) : W μ f ≤ W μ g := by
  apply sum_le_sum
  intro i _
  rcases (hn i).eq_or_lt with hi|hi
  · rw [← hi,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) hi.le

lemma W_congr {μ f g : α → ℝ} (h : ∀ x, μ x ≠ 0 → f x = g x) :
    W μ f = W μ g := by
  apply sum_congr rfl
  intro x _
  by_cases hx : μ x = 0
  · simp [hx]
  rw [h _ hx]

lemma avg_congr (Q : Prob α) {f g : α → ℝ} (h : ∀ x, 0 < Q.w x → f x = g x) :
    Q.avg f = Q.avg g :=
  le_antisymm (Q.avg_mono_w fun x hx => (h x hx).le)
    (Q.avg_mono_w fun x hx => (h x hx).ge)

lemma abs_avg_le (Q : Prob α) (f : α → ℝ) :
    |Q.avg f| ≤ Q.avg (fun x => |f x|) := by
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun x _ => by rw [abs_mul,abs_of_nonneg (Q.nn x)])

lemma avg_bd (Q : Prob α) {f : α → ℝ} {a : ℝ} (hf : ∀ x, |f x| ≤ a) :
    |Q.avg f| ≤ a := (abs_avg_le Q f).trans (Q.avg_le hf)

lemma avg_const_on (Q : Prob α) {f : α → ℝ} {a : ℝ} (hf : ∀ x, 0 < Q.w x → f x = a) :
    Q.avg f = a := (avg_congr Q hf).trans (Q.avg_const a)

end SumTools

section DependsTools
omit [Fintype I] [DecidableEq I] [Fintype V]
variable {S T : Finset I} {f g : (I → V) → ℝ}

lemma dep_mono (h : Depends S f) (hle : S ⊆ T) : Depends T f :=
  fun _ _ hxy => h _ _ fun i hi => hxy i (hle hi)

lemma dep_mul (hf : Depends S f) (hg : Depends S g) : Depends S (fun x => f x * g x) :=
  fun x y he => congrArg₂ (· * ·) (hf x y he) (hg x y he)

lemma dep_sub (hf : Depends S f) (hg : Depends S g) : Depends S (fun x => f x - g x) :=
  fun x y he => congrArg₂ (· - ·) (hf x y he) (hg x y he)

lemma dep_fun {α : Type} (hf : Depends S f) (h : ℝ → α) : Depends S (fun x => h (f x)) :=
  fun x y he => congrArg h (hf x y he)

lemma dep_const (S : Finset I) (c : ℝ) : Depends (V:=V) S (fun _ => c) :=
  fun _ _ _ => rfl

end DependsTools

def proj (S : Finset I) (x : I → V) : ↥S → V := fun i => x i

def cell (S : Finset I) (μ : (I → V) → ℝ) (z : ↥S → V) : ℝ :=
  ∑ x, if proj S x = z then μ x else 0

def slice (S : Finset I) (μ : (I → V) → ℝ) (x : I → V) : ℝ := cell S μ (proj S x)

def pick [Nonempty V] (S : Finset I) (z : ↥S → V) : I → V :=
  fun i => if h : i ∈ S then z ⟨i,h⟩ else Classical.arbitrary V

omit [Fintype I] [Fintype V] in
lemma proj_pick [Nonempty V] (S : Finset I) (z : ↥S → V) :
    proj S (pick S z) = z := by
  funext i
  simp [pick,proj,i.property]

omit [Fintype I] [DecidableEq I] [Fintype V] in
lemma proj_eq {S : Finset I} {x y : I → V} :
    proj S x = proj S y ↔ ∀ i ∈ S, x i = y i :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h i.val i.property⟩

omit [Fintype I] [DecidableEq I] [Fintype V] in
lemma dep_proj {α : Type} {S : Finset I} {f : (I → V) → α} (hf : Depends S f)
    {x y : I → V} (h : proj S x = proj S y) : f x = f y :=
  hf x y (proj_eq.mp h)

lemma dep_slice (S : Finset I) (μ : (I → V) → ℝ) : Depends S (slice S μ) :=
  fun _ _ h => congrArg (cell S μ) (proj_eq.mpr h)

lemma cell_nonneg (S : Finset I) {μ : (I → V) → ℝ} (h : ∀ x, 0 ≤ μ x) (z : ↥S → V) :
    0 ≤ cell S μ z := by
  exact sum_nonneg fun x _ => by split;exact h x;exact le_rfl

lemma cell_sum (S : Finset I) (μ : (I → V) → ℝ) :
    ∑ z, cell S μ z = ∑ x, μ x := by
  unfold cell
  rw [sum_comm]
  simp

lemma cell_mono (S : Finset I) {u v : (I → V) → ℝ}
    (h : ∀ x, u x ≤ v x) (z : ↥S → V) : cell S u z ≤ cell S v z :=
  sum_le_sum fun x _ => by split;exact h x;exact le_rfl

lemma cell_sub (S : Finset I) (u v : (I → V) → ℝ) (z : ↥S → V) :
    cell S (fun x => u x-v x) z = cell S u z-cell S v z := by
  simp only [cell,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

lemma cell_add (S : Finset I) (u v : (I → V) → ℝ) (z : ↥S → V) :
    cell S (fun x => u x+v x) z = cell S u z+cell S v z := by
  simp only [cell,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

lemma cell_pull {S : Finset I} (μ : (I → V) → ℝ) {f : (I → V) → ℝ}
    (hf : Depends S f) (x : I → V) :
    slice S (fun y => μ y * f y) x = slice S μ x * f x := by
  simp only [slice,cell,sum_mul]
  apply sum_congr rfl
  intro y _
  split
  next h => rw [dep_proj hf h]
  next => simp

lemma cell_prod (S : Finset I) (μ : (I → V) → ℝ) (f : (↥S → V) → ℝ) :
    W μ (fun x => f (proj S x)) = W (cell S μ) f := by
  simp only [W,cell,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

lemma slice_prob (Q : Prob (I → V)) (S : Finset I) :
    slice S Q.w = Q.within S := by
  funext x
  rw [Prob.within_res]
  simp only [slice,cell,Prob.res,Prob.map]
  apply sum_congr rfl
  intro y _
  split <;> split <;> first | rfl | contradiction

lemma within_nn (Q : Prob (I → V)) (S : Finset I) (x : I → V) :
    0 ≤ Q.within S x := Q.mass_nonneg _

lemma within_dep (Q : Prob (I → V)) (S : Finset I) :
    Depends S (Q.within S) := by rw [← slice_prob];exact dep_slice _ _

lemma within_singleton (Q : Prob (I → V)) (i : I) (x : I → V) :
    Q.within {i} x = (Q.marg i).w (x i) := by
  rw [Prob.marg,Prob.map_w,Prob.within]
  simp

lemma within_empty (Q : Prob (I → V)) (x : I → V) :
    Q.within ∅ x = 1 := by simp [Prob.within,Prob.mass,Q.avg_one]

lemma within_mono (Q : Prob (I → V)) {S T : Finset I} (hst : S ⊆ T) (x : I → V) :
    Q.within T x ≤ Q.within S x :=
  Q.mass_mono fun _ h i hi => h i (hst hi)

def dens (Q : Prob (I → V)) (S : Finset I) (μ : (I → V) → ℝ) (x : I → V) : ℝ :=
  slice S μ x / Q.within S x

def CE (Q : Prob (I → V)) (S : Finset I) (f : (I → V) → ℝ) (x : I → V) : ℝ :=
  dens Q S (fun y => Q.w y * f y) x

def Supported (Q : Prob (I → V)) (S : Finset I) (μ : (I → V) → ℝ) : Prop :=
  ∀ x, μ x ≠ 0 → 0 < Q.within S x

lemma dens_dep (Q : Prob (I → V)) (S : Finset I) (μ : (I → V) → ℝ) :
    Depends S (dens Q S μ) := by
  intro x y he
  unfold dens
  rw [dep_slice S μ x y he,within_dep Q S x y he]

lemma CE_dep (Q : Prob (I → V)) (S : Finset I) (f : (I → V) → ℝ) :
    Depends S (CE Q S f) := dens_dep _ _ _

lemma dens_test {Q : Prob (I → V)} {S : Finset I} {μ f : (I → V) → ℝ}
    (ha : Supported Q S μ) (hf : Depends S f) :
    Q.avg (fun x => dens Q S μ x * f x) = W μ f := by
  simp only [Prob.avg,dens,slice,cell,Finset.sum_div,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases hy : μ y = 0
  · simp [hy]
  have hq := ha y hy
  calc
    _ = ∑ x, (if proj S x = proj S y then Q.w x else 0) *
          ((μ y / Q.within S y) * f y) := by
      apply sum_congr rfl
      intro x _
      by_cases hxy : proj S x = proj S y
      · rw [ite_eq_left hxy.symm,ite_eq_left hxy,dep_proj hf hxy,dep_proj (within_dep Q S) hxy]
      · rw [ite_eq_right (Ne.symm hxy),ite_eq_right hxy]
        simp
    _ = _ := by
      rw [← sum_mul,show (∑ x, if proj S x = proj S y then Q.w x else 0) =
        Q.within S y from congrFun (slice_prob _ _) _]
      field_simp

lemma CE_test (Q : Prob (I → V)) {S : Finset I} (f : (I → V) → ℝ)
    {g : (I → V) → ℝ} (hg : Depends S g) :
    Q.avg (fun x => CE Q S f x * g x) = Q.avg (fun x => f x * g x) := by
  have hs : Supported Q S (fun y => Q.w y * f y) := by
    intro y hy
    exact Q.within_pos _ (lt_of_le_of_ne (Q.nn y) (Ne.symm (left_ne_zero_of_mul hy)))
  rw [show (fun x => CE Q S f x * g x) =
      (fun x => dens Q S (fun y => Q.w y * f y) x * g x) from rfl,dens_test hs hg]
  simp only [W,Prob.avg,mul_assoc]



lemma cell_prob (Q : Prob (I → V)) (S : Finset I) :
    cell S Q.w = (Q.res S).w := by
  funext z
  simp only [cell,Prob.res,Prob.map]
  apply sum_congr rfl
  intro y _
  split <;> split <;> first | rfl | contradiction

lemma slice_empty (μ : (I → V) → ℝ) (x : I → V) :
    slice ∅ μ x = ∑ y, μ y := by
  simp only [slice,cell]
  apply sum_congr rfl
  intro y _
  exact ite_eq_left (proj_eq.mpr fun _ h => by simp at h)

lemma CE_empty (Q : Prob (I → V)) (f : (I → V) → ℝ) (x : I → V) :
    CE Q ∅ f x = Q.avg f := by
  rw [CE,dens,within_empty,div_one,slice_empty];rfl

lemma CE_same {S : Finset I} (Q : Prob (I → V)) {f : (I → V) → ℝ}
    (hf : Depends S f) {x : I → V} (hx : 0 < Q.within S x) :
    CE Q S f x = f x := by
  rw [CE,dens,cell_pull _ hf,slice_prob]
  field_simp

lemma slice_abs (S : Finset I) (μ : (I → V) → ℝ) (x : I → V) :
    |slice S μ x| ≤ slice S (fun y => |μ y|) x := by
  simp only [slice,cell]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by split <;> simp)

lemma CE_abs (Q : Prob (I → V)) (S : Finset I) {f : (I → V) → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x, |f x| ≤ c) (x : I → V) : |CE Q S f x| ≤ c := by
  by_cases h : Q.within S x = 0
  · simpa [CE,dens,h] using hc
  have hpos := lt_of_le_of_ne (within_nn Q S x) (Ne.symm h)
  rw [CE,dens,abs_div,abs_of_pos hpos,div_le_iff₀ hpos,mul_comm c,← slice_prob]
  refine (slice_abs _ _ _).trans ?_
  rw [← cell_pull _ (dep_const S c)]
  exact cell_mono _ (fun y => by rw [abs_mul,abs_of_nonneg (Q.nn y)]
                                 exact mul_le_mul_of_nonneg_left (hf y) (Q.nn _)) _

lemma CE_avg (Q : Prob (I → V)) (S : Finset I) (f : (I → V) → ℝ) :
    Q.avg (CE Q S f) = Q.avg f := by
  simpa only [mul_one] using CE_test Q f (dep_const S 1)

lemma CE_symm (Q : Prob (I → V)) (S : Finset I) (f g : (I → V) → ℝ) :
    Q.avg (fun x => CE Q S f x * g x) = Q.avg (fun x => f x * CE Q S g x) := by
  calc
    _ = Q.avg (fun x => g x * CE Q S f x) := by simp only [mul_comm]
    _ = Q.avg (fun x => CE Q S g x * CE Q S f x) := (CE_test Q g (CE_dep _ _ _)).symm
    _ = Q.avg (fun x => CE Q S f x * CE Q S g x) := by simp only [mul_comm]
    _ = _ := CE_test Q f (CE_dep _ _ _)

lemma cell_zero {Q : Prob (I → V)} {S : Finset I} {μ : (I → V) → ℝ}
    (ha : Supported Q S μ) {z : ↥S → V} (hz : (Q.res S).w z = 0) : cell S μ z = 0 := by
  apply sum_eq_zero
  intro x _
  split
  next he =>
    by_contra h
    have hpos := ha x h
    rw [Prob.within_res] at hpos
    change 0 < (Q.res S).w (proj S x) at hpos
    rw [he,hz] at hpos
    exact lt_irrefl _ hpos
  next => rfl

lemma abs_dens_err {Q : Prob (I → V)} {S : Finset I} {μ : (I → V) → ℝ}
    (ha : Supported Q S μ) :
    Q.avg (fun x => |dens Q S μ x-1|) = ∑ z, |cell S μ z-(Q.res S).w z| := by
  rw [show (fun x => |dens Q S μ x-1|) =
    (fun x => |cell S μ (proj S x) / (Q.res S).w (proj S x) - 1|) from
      funext fun x => by rw [dens,Prob.within_res];rfl]
  rw [← Q.avg_map (proj S) (fun z => |cell S μ z / (Q.res S).w z - 1|)]
  change (Q.res S).avg _ = _
  apply sum_congr rfl
  intro z _
  by_cases hz : (Q.res S).w z = 0
  · simp [hz,cell_zero ha hz]
  convert congrArg abs (show (Q.res S).w z * (cell S μ z / (Q.res S).w z - 1) = cell S μ z - (Q.res S).w z by field_simp) using 1
  rw [abs_mul,abs_of_nonneg ((Q.res S).nn z)]


lemma Supported.mono {Q : Prob (I → V)} {S T : Finset I} {μ : (I → V) → ℝ}
    (h : Supported Q S μ) (ht : T ⊆ S) : Supported Q T μ :=
  fun x hx => lt_of_lt_of_le (h x hx) (within_mono _ ht x)

lemma Supported.mul {Q : Prob (I → V)} {S : Finset I} {μ : (I → V) → ℝ}
    (h : Supported Q S μ) (f : (I → V) → ℝ) : Supported Q S (fun x => μ x * f x) :=
  fun x hx => h x (left_ne_zero_of_mul hx)

def err (Q : Prob (I → V)) (μ : (I → V) → ℝ) (S : Finset I) (x : I → V) : ℝ :=
  dens Q S μ x-1

lemma err_dep (Q : Prob (I → V)) (μ : (I → V) → ℝ) (S : Finset I) :
    Depends S (err Q μ S) :=
  dep_sub (dens_dep _ _ _) (dep_const S 1)

lemma err_empty (Q : Prob (I → V)) (μ : (I → V) → ℝ) (x : I → V) :
    err Q μ ∅ x = ∑ y, μ y - 1 := by
  rw [err,dens,within_empty,div_one,slice_empty]

lemma err_test {Q : Prob (I → V)} {S : Finset I} {μ f : (I → V) → ℝ}
    (ha : Supported Q S μ) (hf : Depends S f) :
    Q.avg (fun x => err Q μ S x * f x) = W μ f - Q.avg f := by
  simp only [err,sub_mul,one_mul,Q.avg_sub,dens_test ha hf]

lemma err_cond {Q : Prob (I → V)} {S T : Finset I} {μ : (I → V) → ℝ}
    (ha : Supported Q S μ) (ht : T ⊆ S) (f : (I → V) → ℝ) :
    Q.avg (fun x => err Q μ S x * CE Q T f x) =
      Q.avg (fun x => err Q μ T x * f x) := by
  rw [err_test ha (dep_mono (CE_dep _ _ _) ht),
      ← err_test (ha.mono ht) (CE_dep Q T f)]
  simp_rw [mul_comm (err Q μ T _)]
  exact CE_test Q f (err_dep _ _ _)

lemma err_inner {Q : Prob (I → V)} {S T : Finset I} {μ : (I → V) → ℝ}
    (ha : Supported Q S μ) (ht : T ⊆ S) :
    Q.avg (fun x => err Q μ S x * err Q μ T x) =
      Q.avg (fun x => err Q μ T x ^ 2) := by
  simp only [sq]
  rw [err_test ha (dep_mono (err_dep _ _ _) ht),
    err_test (ha.mono ht) (err_dep _ _ _)]

lemma err_avg {Q : Prob (I → V)} {S : Finset I} {μ : (I → V) → ℝ}
    (ha : Supported Q S μ) : Q.avg (err Q μ S) = ∑ y, μ y - 1 := by
  simpa only [mul_one,Q.avg_one,W] using err_test ha (dep_const S 1)

end R3.Fitting

end

/-! Uniform numerical estimates for the profiles and layer costs.
All estimates hold simultaneously for every layer up to p. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Params

variable {p k : ℕ}

structure ScoreScale (p k : ℕ) : Prop where
  big : 1000 ≤ t p
  energy_le : energy p k ≤ sc p 8
  log_le : Real.log (sc p 20) ≤ (t p:ℝ)^2
  h2 : (t p:ℝ)^3 * Real.log (16 * sc p 10) + 11 * ((t p:ℝ)+1)^3 ≤ (t p:ℝ)^5
  cut : energy p k + (t p:ℝ)^108 + 2 * (t p:ℝ)^3 * (t p:ℝ)^2 + 1 ≤ sc p 9
  ins_le : (t p:ℝ)^150 * dCost p k ≤ ins p k / 10
  prom_le : (t p:ℝ)^150 * (1+clearCost p k) ≤ prom p k / 10
  score_le : score p k ≤ sc p 8

def AlphaRange (p : ℕ) (a : ℝ) : Prop :=
  (t p:ℝ)^2 * Real.exp (-sc p 10) ≤ a ∧ a < beta p / 2

structure AlphaScale (p k : ℕ) : Prop where
  zero : AlphaRange p (alphaZero p)
  pre : AlphaRange p (alphaPre p)
  mid : AlphaRange p (alphaMid p)
  one : AlphaRange p (alphaOne p k)
  two : AlphaRange p (alphaTwo p k)
  packet : AlphaRange p (alphaPacket p)
  beta_inv : 1 / beta p ≤ sc p 81
  sepPre : 2 * sc p 700 / beta p ≤ alphaZero p / alphaPre p
  sepOne : 2 * sc p 700 / beta p ≤ alphaOne p k / alphaTwo p k

lemma sc_log_small {i : ℕ} (hp : 1 ≤ p) (hi : i ≤ p) :
    Real.log (sc p i) ≤ sc p 2 :=
  (sc_log_le p i).trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (le_sc hp (le_refl 1)) i).trans
    (sc_pow_le hp (by decide : 1 < 2) hi))

lemma local_upper {r : ℕ} (hp : 1 ≤ p) (hk : k ≤ p) (hr : r+1 ≤ p) :
    (sc p 4)^r * dCost p k ≤ sc p 8 := by
  have ha := sc_mono hp (by decide : 4 ≤ 6)
  calc
    _ ≤ (sc p 6)^r * sc p 6 :=
      mul_le_mul (pow_le_pow_left₀ (sc_pos p 4).le ha r) (d_upper hp hk)
        (d_pos p k).le (pow_nonneg (sc_pos p 6).le _)
    _ ≤ _ := by rw [← pow_succ]; exact sc_pow_le hp (by decide : 6 < 8) hr

private lemma h2_aux {z x : ℝ} (hz : 1000 ≤ z) (hx : x ≤ 16 + z) :
    z^3*x + 11*(z+1)^3 ≤ z^5 := by
  have h : 0 ≤ z := by linarith
  calc
    _ ≤ z^3*(16+z) + 11*(2*z)^3 := add_le_add
      (mul_le_mul_of_nonneg_left hx (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by norm_num))
    _ = z^3 * (104+z) := by ring
    _ ≤ z^3 * z^2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by ring

private lemma payments {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (h : 20 * x ^ 150 ≤ y) :
    x^150*z ≤ y*z/10 ∧ x^150*(1+y^2*z) ≤ y^3*z/10 := by
  have h₁ := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ z)
  have h₂ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) hy) hz
  have h₃ := mul_le_mul_of_nonneg_left (show 1+y^2*z ≤ 2*(y^2*z) by linarith)
    (pow_nonneg (zero_le_one.trans hx) 150)
  have h₄ := mul_le_mul_of_nonneg_right h (zero_le_one.trans h₂)
  constructor
  · linarith only [h₁,mul_nonneg (pow_nonneg (zero_le_one.trans hx) 150) (zero_le_one.trans hz)]
  · linarith only [h₃,h₄]

theorem score_scale : ∀ᶠ p : ℕ in atTop, ∀ k ≤ p, ScoreScale p k := by
  filter_upwards [eventually_ge_atTop 110, sc_large (by decide : 1 ≤ 3) 1000,
    sc_absorb (by decide : 3 < 4) 20 150, sc_absorb_one (by decide : 8 < 9) 5]
    with p hp hbig hpay hcut k hk
  have ho : 1 ≤ p := by omega
  have ht : (1000:ℝ) ≤ (t p:ℝ) := hbig
  have ht' : 1 ≤ (t p:ℝ) := sc_one p 3
  have hE : energy p k ≤ sc p 8 := local_upper ho hk (by omega)
  have hlog : Real.log (sc p 20) ≤ (t p:ℝ) :=
    (sc_log_small ho (by omega : 20 ≤ p)).trans (sc_mono ho (by decide : 2 ≤ 3))
  have h10 : Real.log (sc p 10) ≤ (t p:ℝ) :=
    (sc_log_small ho (by omega : 10 ≤ p)).trans (sc_mono ho (by decide : 2 ≤ 3))
  have h16 : Real.log (16 * sc p 10) ≤ 16 + (t p:ℝ) := by
    rw [Real.log_mul (by norm_num) (sc_pos p 10).ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  obtain ⟨hi,hpr⟩ := payments (sc_one p 3) (sc_one p 4) (d_one p k) hpay
  refine ⟨by exact_mod_cast ht, hE, hlog.trans (by nlinarith only [ht']), h2_aux ht h16, ?_, hi,
    hpr, local_upper ho hk (by omega)⟩
  have h₁ : (t p:ℝ)^108 ≤ sc p 8 :=
    sc_pow_le ho (by decide : 3 < 8) (by omega)
  have h₂ : (t p:ℝ)^5 ≤ sc p 8 :=
    sc_pow_le ho (by decide : 3 < 8) (by omega)
  linarith only [hE,h₁,h₂,sc_one p 8,hcut]

lemma v_one (p : ℕ) : 1 ≤ vbase p := sc_one p 800
lemma v_pos (p : ℕ) : 0 < vbase p := sc_pos p 800

private lemma alpha_floor (hp : 901 ≤ p) (hk : k ≤ p)
    (h53 : 53 * sc p 2 ≤ sc p 10) :
    (t p:ℝ)^2 * Real.exp (-sc p 10) ≤ alphaTwo p k := by
  have ho : 1 ≤ p := by omega
  have hr := r_pos p k
  have hv := v_pos p
  have ht : 0 < (t p:ℝ) := sc_pos p 3
  have hr' : Real.log (rCost p k) ≤ sc p 2 :=
    (Real.log_le_log hr (r_upper ho hk)).trans (sc_log_small ho hp)
  have hv' : Real.log (vbase p) ≤ sc p 2 := sc_log_small ho (by omega : 800 ≤ p)
  have ht' : Real.log (t p:ℝ) ≤ sc p 2 := sc_log_small ho (by omega : 3 ≤ p)
  have h : (t p:ℝ)^2 * (rCost p k * (vbase p)^50) ≤ Real.exp (sc p 10) := by
    rw [← Real.log_le_iff_le_exp (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul hr.ne' (by positivity),
      Real.log_pow, Real.log_pow]
    norm_num
    linarith only [hr',hv',ht',h53]
  rw [alphaTwo, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [one_mul] using h

private lemma alpha_box {v r t₀ b : ℝ} (hv : 100 ≤ v) (hr : 1 ≤ r)
    (ht : 1 ≤ t₀) (ht' : t₀ ≤ v) (hb : 1 ≤ b) (hb' : b ≤ v) :
    1/(r*v^50) ≤ 1/(r*v^30) ∧ 1/(r*v^30) ≤ 1/v^22 ∧
    1/v^22 ≤ 1/v^14 ∧ 1/v^14 ≤ 1/v^10 ∧
    1/v^10 ≤ 10*t₀/v^10 ∧ 10*t₀/v^10 < b⁻¹/2 := by
  have h : 1 ≤ v := by linarith
  have hp : 0 < v := by linarith
  have hr' : 0 < r := by linarith
  have hb0 : 0 < b := by linarith
  refine ⟨one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide : 30 ≤ 50)) hr'.le),
    one_div_le_one_div_of_le (by positivity) ?_,
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h (by decide : 14 ≤ 22)),
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h (by decide : 10 ≤ 14)),
    div_le_div_of_nonneg_right (by linarith) (by positivity), ?_⟩
  · exact (pow_le_pow_right₀ h (by decide : 22 ≤ 30)).trans
      (le_mul_of_one_le_left (by positivity) hr)
  rw [← one_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  have H := mul_le_mul ht' hb' (by linarith) (by linarith)
  nlinarith [pow_le_pow_right₀ h (by decide : 3 ≤ 10),
    mul_pos (show 0 < v - 20 by linarith) (show 0 < v^2 by positivity)]

lemma alpha_order (hp : 1 ≤ p) (hv : 100 ≤ vbase p) (k : ℕ) :
    alphaTwo p k ≤ alphaOne p k ∧ alphaOne p k ≤ alphaMid p ∧
    alphaMid p ≤ alphaPre p ∧ alphaPre p ≤ alphaZero p ∧
    alphaZero p ≤ alphaPacket p ∧ alphaPacket p < beta p / 2 :=
  alpha_box hv (r_one p k) (sc_one p 3) (sc_mono hp (by decide : 3 ≤ 800))
    (sc_one p 80) (sc_mono hp (by decide : 80 ≤ 800))

lemma alpha_ratios (p k : ℕ) :
    alphaZero p / alphaPre p = vbase p ^ 4 ∧
    alphaOne p k / alphaTwo p k = vbase p ^ 20 := by
  have hv := v_pos p
  have hr := r_pos p k
  unfold alphaZero alphaPre alphaOne alphaTwo
  constructor <;> field_simp

theorem alpha_scale : ∀ᶠ p : ℕ in atTop, ∀ k ≤ p, AlphaScale p k := by
  filter_upwards [eventually_ge_atTop 901, sc_large (by decide : 1 ≤ 800) 100,
    sc_absorb_one (by decide : 2 < 10) 53] with p hp hv h53 k hk
  have ho : 1 ≤ p := by omega
  have hh : 100 ≤ vbase p := hv
  obtain ⟨a,b,c,d,e,f⟩ := alpha_order ho hh k
  have low := alpha_floor hp hk h53
  have hz := a.trans (b.trans (c.trans d))
  have sep : 2*sc p 700/beta p ≤ vbase p ^ 4 := by
    rw [beta, div_inv_eq_mul]
    have h₁ : sc p 700 ≤ vbase p := sc_mono ho (by decide : 700 ≤ 800)
    have h₂ : sc p 80 ≤ vbase p := sc_mono ho (by decide : 80 ≤ 800)
    calc
      _ ≤ vbase p * vbase p * vbase p :=
        mul_le_mul (mul_le_mul (by linarith only [hh]) h₁ (sc_pos p 700).le (v_pos p).le)
          h₂ (sc_pos p 80).le (by have := v_pos p; positivity)
      _ ≤ _ := by rw [mul_assoc, ← pow_three]; exact pow_le_pow_right₀ (v_one p) (by decide)
  refine ⟨⟨low.trans hz, e.trans_lt f⟩,
    ⟨low.trans (a.trans (b.trans c)), d.trans_lt (e.trans_lt f)⟩,
    ⟨low.trans (a.trans b), c.trans_lt (d.trans_lt (e.trans_lt f))⟩,
    ⟨low.trans a, b.trans_lt (c.trans_lt (d.trans_lt (e.trans_lt f)))⟩,
    ⟨low, hz.trans_lt (e.trans_lt f)⟩,
    ⟨low.trans (hz.trans e), f⟩, ?_, ?_, ?_⟩
  · rw [beta, one_div, inv_inv]
    exact sc_mono ho (by decide)
  · rw [(alpha_ratios p k).1]
    exact sep
  · rw [(alpha_ratios p k).2]
    exact sep.trans (pow_le_pow_right₀ (v_one p) (by decide))

end R3.Params

end

/-! Projection identities for one fixed block and a list of free edges.
See §3 of the manuscript submitted by Ryan Alweiss, Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I]

def roots (O : Finset I) (E : Finset (Finset I)) : Finset (Finset I) :=
  insert ∅ (insert O ((univ.image fun i => ({i} : Finset I)) ∪ E))

structure Frame (O : Finset I) (E : Finset (Finset I)) : Prop where
  edge : E ⊆ pairs univ
  free : ∀ e ∈ E, ¬ e ⊆ O

variable {O : Finset I} {E : Finset (Finset I)}

lemma rt_cases {S : Finset I} (h : S ∈ roots O E) :
    S = ∅ ∨ S = O ∨ (∃ i, S = {i}) ∨ S ∈ E := by
  simpa [roots, eq_comm] using h

lemma rt_empty (O : Finset I) (E : Finset (Finset I)) : ∅ ∈ roots O E :=
  mem_insert_self _ _

lemma rt_old (O : Finset I) (E : Finset (Finset I)) : O ∈ roots O E :=
  mem_insert_of_mem (mem_insert_self _ _)

lemma rt_one (O : Finset I) (E : Finset (Finset I)) (i : I) : {i} ∈ roots O E := by
  simp [roots]

lemma rt_edge {e : Finset I} (he : e ∈ E) : e ∈ roots O E := by
  simp [roots,he]

lemma rt_scope {S : Finset I} (h : S ∈ scopes O E) : S ∈ roots O E := by
  simp only [scopes,mem_union,mem_image] at h
  rcases h with ((h | ⟨i,_,rfl⟩) | h)
  · exact rt_edge h
  · exact rt_one _ _ _
  · split at h
    · simp at h
    simp only [mem_singleton] at h
    exact h.symm ▸ rt_old O E

omit [DecidableEq I] in
lemma Frame.two (G : Frame O E) {e : Finset I} (he : e ∈ E) : e.card = 2 :=
  (mem_powersetCard.mp (G.edge he)).2

lemma Frame.parts (G : Frame O E) {e : Finset I} (he : e ∈ E) :
    ∃ i j : I, i ≠ j ∧ e = {i,j} :=
  Finset.card_eq_two.mp (G.two he)

omit [DecidableEq I] in
lemma Frame.card_edge (G : Frame O E) :
    E.card ≤ (Fintype.card I)^2 := by
  refine (card_le_card G.edge).trans ?_
  rw [pairs,card_powersetCard,card_univ,Nat.choose_two_right,sq]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

lemma Frame.card_roots (G : Frame O E) :
    (roots O E).card ≤ 2 + Fintype.card I + (Fintype.card I)^2 := by
  have h := G.card_edge
  unfold roots
  have hi : (univ.image fun i : I => ({i} : Finset I)).card ≤ Fintype.card I :=
    card_image_le.trans_eq card_univ
  have h0 := card_union_le (univ.image fun i : I => ({i} : Finset I)) E
  exact (card_insert_le ..).trans ((Nat.add_le_add_right (card_insert_le ..) 1).trans (by omega))

lemma Frame.card_scopes (G : Frame O E) :
    (scopes O E).card ≤ (Fintype.card I+1)^2 := by
  have h := G.card_edge
  have hi : ((univ \ O).image fun i : I => ({i} : Finset I)).card ≤ Fintype.card I :=
    card_image_le.trans (card_le_univ _)
  have h0 := card_union_le E ((univ \ O).image fun i : I => ({i} : Finset I))
  have h1 : (if O = ∅ then (∅ : Finset (Finset I)) else {O}).card ≤ 1 := by
    split <;> simp
  refine (card_union_le ..).trans ?_
  rw [add_sq]
  omega

def correction (z : Finset I → ℝ) (e : Finset I) :=
  z e - (∑ i ∈ e, z {i}) + z ∅

def mob (O : Finset I) (E : Finset (Finset I)) (z : Finset I → ℝ) : ℝ :=
  z O + (∑ i ∈ univ \ O, (z {i}-z ∅)) + ∑ e ∈ E, correction z e

omit [Fintype I] in
lemma correction_pair (z : Finset I → ℝ) {i j : I} (hij : i ≠ j) :
    correction z {i,j} = z {i,j} - (z {i}+z {j}) + z ∅ := by
  simp [correction,hij]

omit [Fintype I] in
lemma inter_one (S : Finset I) (i : I) :
    S ∩ {i} = if i ∈ S then {i} else ∅ := by
  split <;> ext x <;> simp_all

omit [Fintype I] in
lemma correction_inter (z : Finset I → ℝ) (S e : Finset I) (he : e.card = 2) :
    correction (fun T => z (S ∩ T)) e = if e ⊆ S then correction z e else 0 := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
  rw [correction_pair _ hij,correction_pair _ hij]
  simp only [inter_one,inter_empty]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rw [inter_eq_right.mpr (by simp [insert_subset_iff,hi,hj] : ({i,j} : Finset I) ⊆ S)]
    simp [insert_subset_iff,hi,hj]
  · have hh : S ∩ {i,j} = {i} := by ext x;simp;grind
    simp [insert_subset_iff,hh,hi,hj]
  · have hh : S ∩ {i,j} = {j} := by ext x;simp;grind
    simp [insert_subset_iff,hh,hi,hj]
  · have hh : S ∩ {i,j} = ∅ := by ext x;simp;grind
    simp [insert_subset_iff,hh,hi,hj]

lemma Frame.edge_inter (G : Frame O E) (z : Finset I → ℝ)
    {S : Finset I} (hS : S ∈ roots O E) :
    (∑ e ∈ E, correction (fun T => z (S ∩ T)) e) =
      if S ∈ E then correction z S else 0 := by
  calc
    _ = ∑ e ∈ E, if e = S then correction z S else 0 := by
      apply sum_congr rfl
      intro e he
      rw [correction_inter _ _ _ (G.two he)]
      by_cases h : e ⊆ S
      · have eq : e = S := by
          rcases rt_cases hS with rfl|rfl|⟨i,rfl⟩|hs
          · have := card_le_card h
            rw [G.two he,card_empty] at this
            omega
          · exact (G.free e he h).elim
          · have := card_le_card h
            rw [G.two he,card_singleton] at this
            omega
          · exact eq_of_subset_of_card_le h ((G.two hs).trans (G.two he).symm).le
        simp [eq]
      · have hn : e ≠ S := fun h' => h (h' ▸ Subset.rfl)
        simp [h,hn]
    _ = _ := by rw [sum_ite_eq']

lemma Frame.reconstruct (G : Frame O E) (z : Finset I → ℝ)
    {S : Finset I} (hS : S ∈ roots O E) :
    mob O E (fun T => z (S ∩ T)) = z S := by
  rw [mob,G.edge_inter z hS]
  have hfree :
      (∑ i ∈ univ \ O, (z (S ∩ {i}) - z (S ∩ ∅))) = ∑ i ∈ S \ O,(z {i}-z ∅) := by
    rw [show S \ O = (univ \ O).filter (· ∈ S) by ext; simp [and_comm], sum_filter]
    apply sum_congr rfl
    intro i _
    rw [inter_one,inter_empty]
    split <;> simp
  rw [hfree]
  rcases rt_cases hS with rfl|rfl|⟨i,rfl⟩|hs
  · have h : (∅ : Finset I) ∉ E := by
      intro he
      simpa using G.two he
    simp [h]
  · have h : S ∉ E := fun he => G.free _ he Subset.rfl
    simp [h]
  · have h : ({i} : Finset I) ∉ E := by
      intro he
      simpa using G.two he
    rw [inter_comm,inter_one]
    by_cases hi : i ∈ O
    · simp [hi,h,sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hi)]
    · rw [show ({i} : Finset I) \ O = {i} by ext;simp;grind]
      simp [hi,h]
  · obtain ⟨i,j,hij,rfl⟩ := G.parts hs
    have hn := G.free _ hs
    rw [ite_eq_left hs,correction_pair _ hij]
    by_cases hi : i ∈ O <;> by_cases hj : j ∈ O
    · exact (hn (by simp [insert_subset_iff,hi,hj])).elim
    · rw [show ({i,j} : Finset I) ∩ O = {i} by ext;simp;grind,
        show ({i,j} : Finset I) \ O = {j} by ext;simp;grind]
      simp
      ring
    · rw [show ({i,j} : Finset I) ∩ O = {j} by ext;simp;grind,
        show ({i,j} : Finset I) \ O = {i} by ext;simp;grind]
      simp
      ring
    · rw [show ({i,j} : Finset I) ∩ O = ∅ by ext;simp;grind,
        show ({i,j} : Finset I) \ O = {i,j} by ext;simp;grind]
      simp [hij]
      ring


lemma mob_sum {α : Type} (O : Finset I) (E : Finset (Finset I))
    (S : Finset α) (f : α → Finset I → ℝ) :
    mob O E (fun T => ∑ i ∈ S, f i T) = ∑ i ∈ S, mob O E (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [mob,correction]
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    rw [← ih]
    simp only [mob,correction,sum_add_distrib,sum_sub_distrib]
    ring

lemma mob_congr {f g : Finset I → ℝ} (h : ∀ S ∈ roots O E, f S = g S) :
    mob O E f = mob O E g := by
  unfold mob
  rw [h _ (rt_old _ _)]
  congr 1
  · congr 1
    exact sum_congr rfl fun i _ => by rw [h _ (rt_one _ _ _),h _ (rt_empty _ _)]
  · apply sum_congr rfl
    intro e he
    unfold correction
    rw [h _ (rt_edge he),h _ (rt_empty _ _)]
    simp_rw [h _ (rt_one O E _)]

lemma Frame.mob_perturb (G : Frame O E) {f g : Finset I → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ S ∈ roots O E, |f S - g S| ≤ c) :
    mob O E g - (1+2*(Fintype.card I:ℝ)+4*(E.card:ℝ))*c ≤ mob O E f := by
  have h0 := abs_le.mp (h _ (rt_empty _ _))
  have h1 := abs_le.mp (h _ (rt_old _ _))
  have hf : (∑ i ∈ univ \ O, (g {i} - g ∅)) -
      (∑ i ∈ univ \ O, (f {i} - f ∅)) ≤ (Fintype.card I:ℝ) * (2*c) := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _i ∈ univ \ O, 2*c := by
        apply sum_le_sum
        intro i _
        linarith [abs_le.mp (h _ (rt_one _ _ i))]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
  have hg : (∑ e ∈ E, correction g e) - (∑ e ∈ E, correction f e) ≤ E.card * (4*c) := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _e ∈ E, 4*c := by
        apply sum_le_sum
        intro e he
        obtain ⟨i,j,hij,rfl⟩ := G.parts he
        rw [correction_pair _ hij,correction_pair _ hij]
        linarith [abs_le.mp (h _ (rt_one _ _ i)),abs_le.mp (h _ (rt_one _ _ j)),
          abs_le.mp (h _ (rt_edge he))]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  unfold mob
  linarith

variable [Fintype V]

def linearField (Q : Prob (I → V)) (R : Finset (Finset I)) (v : Fac I V)
    (S : Finset I) (x : I → V) := ∑ T ∈ R, CE Q (S ∩ T) (v T) x

lemma lin_dep (Q : Prob (I → V)) (R : Finset (Finset I)) (v : Fac I V) (S : Finset I) :
    Depends S (linearField Q R v S) := fun x y he => sum_congr rfl
      fun T _ => CE_dep Q (S ∩ T) (v T) x y fun _ hi => he _ (mem_inter.mp hi).1

lemma lin_abs (Q : Prob (I → V)) (R : Finset (Finset I)) {v : Fac I V} {a : ℝ}
    (ha : 0 ≤ a) (hv : ∀ T ∈ R, ∀ x, |v T x| ≤ a) (S : Finset I) (x : I → V) :
    |linearField Q R v S x| ≤ R.card * a := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (fun T hT => CE_abs Q (S ∩ T) ha (hv T hT) x)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

lemma Frame.balance (G : Frame O E) (Q : Prob (I → V)) (μ : (I → V) → ℝ)
    (hs : ∀ S ∈ roots O E, Supported Q S μ) (v : Fac I V) :
    mob O E (fun S => Q.avg (fun x =>
      err Q μ S x * linearField Q (roots O E) v S x)) =
      ∑ T ∈ roots O E, Q.avg (fun x => err Q μ T x * v T x) := by
  let Z (T S : Finset I) := Q.avg (fun x => err Q μ S x * v T x)
  have eq (S : Finset I) (hS : S ∈ roots O E) :
      Q.avg (fun x => err Q μ S x * linearField Q (roots O E) v S x) =
        ∑ T ∈ roots O E, Z T (T ∩ S) := by
    simp only [linearField,mul_sum,Q.avg_sum]
    apply sum_congr rfl
    intro T _
    rw [err_cond (hs S hS) inter_subset_left,inter_comm]
  rw [mob_congr eq, mob_sum O E _ (fun T S => Z T (T ∩ S))]
  exact sum_congr rfl fun T hT => G.reconstruct (Z T) hT

def sqErr (Q : Prob (I → V)) (μ : (I → V) → ℝ) (S : Finset I) : ℝ :=
  Q.avg fun x => err Q μ S x ^ 2

def cov (Q : Prob (I → V)) (f g : (I → V) → ℝ) :=
  Q.avg (fun x => f x * g x) - Q.avg f * Q.avg g

lemma sqErr_empty (Q : Prob (I → V)) (μ : (I → V) → ℝ) :
    sqErr Q μ ∅ = ((∑ x, μ x) - 1)^2 := by
  simp only [sqErr,err_empty,Prob.avg_const]

lemma sqErr_le {Q : Prob (I → V)} {μ : (I → V) → ℝ} {S : Finset I}
    (ha : Supported Q S μ) : sqErr Q μ ∅ ≤ sqErr Q μ S := by
  rw [sqErr_empty,← err_avg ha]
  let f := err Q μ S
  have h := Q.avg_nonneg (f := fun x => (f x-Q.avg f)^2) (fun _ => sq_nonneg _)
  simp only [sub_sq,Q.avg_add,Q.avg_sub,Q.avg_mul,Q.avg_const_mul,Q.avg_const] at h
  change (Q.avg f)^2 ≤ Q.avg (fun x => f x^2)
  nlinarith

lemma corr_nonneg {Q : Prob (I → V)} {μ : (I → V) → ℝ}
    {i j : I} (hij : i ≠ j) (ha : Supported Q {i,j} μ) :
    -2*cov Q (err Q μ {i}) (err Q μ {j}) ≤ correction (sqErr Q μ) {i,j} := by
  have hi : {i} ⊆ ({i,j} : Finset I) := by simp
  have hj : {j} ⊆ ({i,j} : Finset I) := by simp
  let a := err Q μ {i,j}
  let b := err Q μ {i}
  let c := err Q μ {j}
  let d := (∑ x, μ x)-1
  have h : 0 ≤ Q.avg (fun x =>
      a x^2 + b x^2 + c x^2 + d^2 -
        2*(a x*b x) - 2*(a x*c x) + 2*(a x*d) +
        2*(b x*c x) - 2*(b x*d) - 2*(c x*d)) := by
    apply Q.avg_nonneg
    intro x
    exact le_trans (sq_nonneg (a x-b x-c x+d)) (le_of_eq (by ring))
  have hab : Q.avg (fun x => a x*b x) = Q.avg (fun x => b x^2) := err_inner ha hi
  have hac : Q.avg (fun x => a x*c x) = Q.avg (fun x => c x^2) := err_inner ha hj
  have had : Q.avg a = d := err_avg ha
  have hbd : Q.avg b = d := err_avg (ha.mono hi)
  have hcd : Q.avg c = d := err_avg (ha.mono hj)
  simp only [Q.avg_add,Q.avg_sub,Q.avg_const_mul,Q.avg_mul,Q.avg_const,
    hab,hac,had,hbd,hcd] at h
  rw [correction_pair _ hij,sqErr_empty]
  change -2*(Q.avg (fun x => b x*c x)-Q.avg b*Q.avg c) ≤
    Q.avg (fun x => a x^2)-(Q.avg (fun x => b x^2)+Q.avg (fun x => c x^2))+d^2
  rw [hbd,hcd]
  linarith

lemma Frame.signed_variance (G : Frame O E) {Q : Prob (I → V)} {μ : (I → V) → ℝ}
    (hs : ∀ S ∈ roots O E, Supported Q S μ) {c : ℝ}
    (hp : ∀ i j, i ≠ j → ({i,j} : Finset I) ∈ E →
      cov Q (err Q μ {i}) (err Q μ {j}) ≤ c) :
    -(E.card:ℝ)*(2*c) ≤ mob O E (sqErr Q μ) := by
  have h1 : 0 ≤ sqErr Q μ O := Q.avg_nonneg (fun _ => sq_nonneg _)
  have h2 : 0 ≤ ∑ i ∈ univ \ O, (sqErr Q μ {i} - sqErr Q μ ∅) :=
    sum_nonneg fun i _ => sub_nonneg.mpr (sqErr_le (hs _ (rt_one O E i)))
  have h3 : (∑ _e ∈ E, -2*c) ≤ ∑ e ∈ E, correction (sqErr Q μ) e := by
    apply sum_le_sum
    intro e he
    obtain ⟨i,j,hij,rfl⟩ := G.parts he
    exact (mul_le_mul_of_nonpos_left (hp i j hij he) (by norm_num : (-2:ℝ) ≤ 0)).trans
      (corr_nonneg hij (hs _ (rt_edge he)))
  rw [sum_const,nsmul_eq_mul] at h3
  unfold mob
  linarith

end R3.Fitting

end

/-! Independent refreshment of the marginals, as in Section 4 of
Hexagon 2612.02598v2. All estimates include zero-mass coordinates. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Opt

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {A : OptProblem I V}

namespace OptResult
variable (Z : OptResult A)

theorem refresh_avg (f : (I → V) → ℝ) :
    Z.Qtilde.avg f = Z.Q.avg (fun x => (Prob.pi (Z.refreshAt x)).avg f) := by
  simp only [Prob.avg, Qtilde, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem refresh_map {β : Type} [Fintype β] (f : (I → V) → β) (z : β) :
    (Z.Qtilde.map f).w z =
      Z.Q.avg (fun x => ((Prob.pi (Z.refreshAt x)).map f).w z) := by
  simp only [Prob.map_w, Prob.mass, refresh_avg]

theorem Qtilde_marg (i : I) : Z.Qtilde.marg i = Z.ν i := by
  apply prob_ext
  funext v
  rw [Prob.marg, refresh_map]
  have h (x : I → V) :
      ((Prob.pi (Z.refreshAt x)).map (fun z => z i)).w v =
        (1-A.γ) * (if x i = v then 1 else 0) + A.γ * (A.π i).w v := by
    change ((Prob.pi (Z.refreshAt x)).marg i).w v = _
    rw [marg_pi]
    rfl
  simp only [h, Prob.avg_add, Prob.avg_const_mul, Prob.avg_const]
  change _ = (1-A.γ) * (Z.Q.marg i).w v + A.γ * (A.π i).w v
  rw [Prob.marg, Prob.map_w]
  rfl

theorem refresh_within (e : Finset I) (x : I → V) :
    Z.Qtilde.within e x =
      Z.Q.avg (fun y => ∏ i ∈ e, (Z.refreshAt y i).w (x i)) := by
  rw [Prob.within, Prob.mass, refresh_avg]
  apply congrArg Z.Q.avg
  funext y
  exact Prob.within_pi _ e x

theorem refresh_within_le (e : Finset I) (x : I → V) :
    (1-A.γ)^e.card * Z.Q.within e x ≤ Z.Qtilde.within e x := by
  rw [refresh_within, Prob.within, Prob.mass, ← Prob.avg_const_mul]
  apply Z.Q.avg_mono
  intro y
  have hγ := Z.good.refresh_rate
  split
  · rename_i h
    rw [mul_one, ← prod_const]
    refine prod_le_prod₀ (fun i hi => by linarith) ?_
    intro i hi
    change _ ≤ (1-A.γ) * (if y i = x i then 1 else 0) + A.γ * (A.π i).w (x i)
    rw [ite_eq_left (h i hi), mul_one]
    exact le_add_of_nonneg_right (mul_nonneg hγ.1.le ((A.π i).nn _))
  rw [mul_zero]
  exact prod_nonneg (fun i _ => (Z.refreshAt y i).nn _)

end OptResult

namespace Transfer
theorem sep_fst (Q : Prob (I → V)) (i j : I) (v : V) :
    ∑ w, (sep Q i j).w (v,w) = (Q.marg i).w v := by
  simp only [sep, Prob.marg, Prob.map, Prod.mk.injEq]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by by_cases h : x i = v <;> simp [h]

theorem sep_snd (Q : Prob (I → V)) (i j : I) (w : V) :
    ∑ v, (sep Q i j).w (v,w) = (Q.marg j).w w := by
  simp only [sep, Prob.marg, Prob.map, Prod.mk.injEq]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by by_cases h : x j = w <;> simp [h]

theorem sep_within (Q : Prob (I → V)) (i j : I) (x : I → V) :
    (sep Q i j).w (x i,x j) = Q.within {i,j} x := by
  rw [sep, Prob.map_w, Prob.within]
  apply congrArg Q.mass
  funext y
  apply propext
  simp

theorem sep_kernel (Q : Prob (I → V)) (i j : I) (hij : i ≠ j) (x : I → V) :
    (Q.marg i).w (x i) * (Q.marg j).w (x j) * kernel Q {i,j} x =
      (sep Q i j).w (x i,x j) := by
  have he := sep_within Q i j x
  unfold kernel
  rw [prod_insert (by simp [hij]), prod_singleton, ← he]
  by_cases h : (Q.marg i).w (x i) * (Q.marg j).w (x j) = 0
  · rw [h,zero_mul]
    refine le_antisymm ((sep Q i j).nn _) ?_
    rcases mul_eq_zero.mp h with h|h
    · have hi := single_le_sum (s:=univ) (f:=fun w => (sep Q i j).w (x i,w))
        (fun w _ => (sep Q i j).nn _) (mem_univ (x j))
      rw [sep_fst, h] at hi
      exact hi
    have hj := single_le_sum (s:=univ) (f:=fun v => (sep Q i j).w (v,x j))
      (fun v _ => (sep Q i j).nn _) (mem_univ (x i))
    rw [sep_snd, h] at hj
    exact hj
  exact mul_div_cancel₀ _ h

end Transfer


private theorem tv_from_minorization {X : Type} [Fintype X] (P Q : Prob X) (γ : ℝ)
    (hg : 0 < γ ∧ γ < 1/10) (h : ∀ x, (1-γ)^2 * P.w x ≤ Q.w x) :
    (∑ x, |P.w x - Q.w x|) ≤ 4*γ := by
  have ha : (1-γ)^2 ≤ 1 := by nlinarith [hg.1,hg.2]
  have h1 (x : X) : |P.w x - Q.w x| ≤ P.w x + Q.w x - 2*(1-γ)^2 * P.w x := by
    have h2 := mul_le_mul_of_nonneg_right ha (P.nn x)
    exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h x]⟩
  apply (sum_le_sum (s:=univ) fun x _ => h1 x).trans
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, P.total, Q.total]
  nlinarith only [sq_nonneg γ]

namespace OptResult
variable (Z : OptResult A)

theorem nu_ac (i : I) : (Z.ν i).ac (A.π i) := by
  intro x hx
  have hm := ac_marg Z.ac i x hx
  simp [ν,hm,hx]

theorem smooth_dom (S : Finset I) (hS : S.card ≤ 2) (x : I → V) :
    (1-A.γ)^2 * Z.Q.within S x ≤ Z.Qtilde.within S x := by
  have hγ := Z.good.refresh_rate
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by linarith : 0 ≤ 1-A.γ) (by linarith) hS)
    (Z.Q.mass_nonneg _)).trans (Z.refresh_within_le S x)

theorem smooth_le (e : Finset I) (he : e ∈ A.edges) (x : I → V) :
    Z.Q.within e x ≤ 2 * Z.Qtilde.within e x := by
  have hc : e.card ≤ 2 := (mem_powersetCard.mp (mem_filter.mp he).1).2.le
  have hγ := Z.good.refresh_rate
  have hh : 1 ≤ 2*(1-A.γ)^2 := by nlinarith [hγ.1,hγ.2]
  have h0 : 0 ≤ Z.Q.within e x := Z.Q.mass_nonneg _
  linarith only [mul_le_mul_of_nonneg_right hh h0, Z.smooth_dom e hc x]

theorem smooth_tv [Nonempty V] (S : Finset I) (hS : S.card ≤ 2) :
    tv Z.Q Z.Qtilde S ≤ 4*A.γ := by
  apply tv_from_minorization _ _ _ Z.good.refresh_rate
  intro z
  let x := fun i : I => if h : i ∈ S then z ⟨i,h⟩ else Classical.arbitrary V
  have he : (fun i : ↥S => x i) = z := by funext i; simp [x]
  have h := Z.smooth_dom S hS x
  rw [Prob.within_res,Prob.within_res,he] at h
  exact h

theorem smooth_pair (i j : I) (hij : i ≠ j) :
    Transfer.discrepancy (Transfer.sep Z.Q i j) (Transfer.sep Z.Qtilde i j) ≤ 4*A.γ := by
  apply tv_from_minorization _ _ _ Z.good.refresh_rate
  rintro ⟨v,w⟩
  let x : I → V := fun i' => if i' = i then v else w
  have hc : ({i,j} : Finset I).card ≤ 2 := by simp [hij]
  have h := Z.smooth_dom _ hc x
  rw [← Transfer.sep_within, ← Transfer.sep_within,
    show x i = v by simp [x], show x j = w by simp [x,hij.symm]] at h
  exact h

theorem K_avg (e : Finset I) (he : e ∈ A.edges)
    (f : (I → V) → ℝ) (hf : Depends e f) :
    (Prob.pi Z.ν).avg (fun x => Z.K e x * f x) = Z.Qtilde.avg f := by
  have hm : Z.Qtilde.marg = Z.ν := funext Z.Qtilde_marg
  have ha := ac_pi_marg Z.Qtilde
  rw [hm] at ha
  have h := disintegrate ha e hf
  simp only [Prob.within_pi] at h
  simp only [K,ite_eq_left he,kernel,hm]
  exact h

theorem K_sep (i j : I) (hij : i ≠ j) (he : ({i,j} : Finset I) ∈ A.edges)
    (x : I → V) :
    (Z.ν i).w (x i) * (Z.ν j).w (x j) * Z.K {i,j} x =
      (Transfer.sep Z.Qtilde i j).w (x i,x j) := by
  rw [K,ite_eq_left he,← Z.Qtilde_marg,← Z.Qtilde_marg]
  exact Transfer.sep_kernel Z.Qtilde i j hij x

theorem K_degree (i j : I) (hij : i ≠ j) (he : ({i,j} : Finset I) ∈ A.edges)
    (x : I → V) (hx : 0 < (Z.ν i).w (x i)) :
    (Z.ν j).avg (fun y => Z.K {i,j} (Function.update x j y)) = 1 := by
  have h (y : V) := Z.K_sep i j hij he (Function.update x j y)
  simp only [Function.update_of_ne hij,Function.update_self,mul_assoc] at h
  apply mul_left_cancel₀ hx.ne'
  rw [Prob.avg,mul_sum,mul_one]
  simp only [h]
  rw [Transfer.sep_fst,Z.Qtilde_marg]

private theorem refresh_mean (x : I → V) (i : I) (f : V → ℝ) :
    (Z.refreshAt x i).avg f = (1-A.γ)*f (x i) + A.γ*(A.π i).avg f := by
  simp only [Prob.avg,refreshAt,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  simp

theorem smooth_joint (i j : I) (hij : i ≠ j) (f g : V → ℝ) :
    Z.Qtilde.avg (fun x => f (x i)*g (x j)) =
      (1-A.γ)^2 * Z.Q.avg (fun x => f (x i)*g (x j)) +
      (1-A.γ)*A.γ * ((Z.Q.marg i).avg f * (A.π j).avg g +
        (A.π i).avg f * (Z.Q.marg j).avg g) +
      A.γ^2 * ((A.π i).avg f * (A.π j).avg g) := by
  rw [Z.refresh_avg]
  have h (x : I → V) : (Prob.pi (Z.refreshAt x)).avg (fun y => f (y i)*g (y j)) =
      (1-A.γ)^2 * (f (x i)*g (x j)) +
      (1-A.γ)*A.γ * (f (x i) * (A.π j).avg g + (A.π i).avg f * g (x j)) +
      A.γ^2 * ((A.π i).avg f * (A.π j).avg g) := by
    rw [Opt.pair_avg (Z.refreshAt x) hij (fun v w => f v * g w), Prob.avg_prod]
    simp only [Prob.avg_const_mul, Prob.avg_mul, refresh_mean]
    ring
  simp only [h,Prob.avg_add,Prob.avg_const_mul,Prob.avg_mul,Prob.avg_const,
    Prob.marg, Prob.avg_map]

private def flag (S : V → Prop) (x : V) : ℝ := if S x then 1 else 0

private theorem mask_pair (P : Prob (I → V)) (i j : I) (S T : V → Prop) :
    P.avg (fun x => flag S (x i) * flag T (x j)) =
      P.mass (fun x => S (x i) ∧ T (x j)) := by
  unfold Prob.mass
  apply congrArg P.avg
  funext x
  by_cases hs : S (x i) <;> by_cases ht : T (x j) <;> simp [flag,hs,ht]

theorem smooth_rect (i j : I) (hij : i ≠ j) (S T : V → Prop) :
    Z.Qtilde.mass (fun x => S (x i) ∧ T (x j)) =
    (1-A.γ)^2 * Z.Q.mass (fun x => S (x i) ∧ T (x j)) +
      (1-A.γ)*A.γ * ((Z.Q.marg i).mass S * (A.π j).mass T +
        (A.π i).mass S * (Z.Q.marg j).mass T) +
      A.γ^2 * ((A.π i).mass S * (A.π j).mass T) := by
  have h := Z.smooth_joint i j hij (flag S) (flag T)
  rw [mask_pair,mask_pair] at h
  exact h

theorem smooth_eq (i j : I) (hij : i ≠ j) (x : I → V) :
    Z.Qtilde.within {i,j} x =
    (1-A.γ)^2 * Z.Q.within {i,j} x +
      (1-A.γ)*A.γ * ((Z.Q.marg i).w (x i) * (A.π j).w (x j) +
        (A.π i).w (x i) * (Z.Q.marg j).w (x j)) +
      A.γ^2 * ((A.π i).w (x i) * (A.π j).w (x j)) := by
  have h := Z.smooth_rect i j hij (fun y => y = x i) (fun y => y = x j)
  have hw (P : Prob V) (v : V) : P.mass (fun y => y = v) = P.w v := by
    simp [Prob.mass,Prob.avg]
  have hc (P : Prob (I → V)) :
      P.mass (fun y => y i = x i ∧ y j = x j) = P.within {i,j} x := by
    simp [Prob.within]
  rw [hc,hc,hw,hw,hw,hw] at h
  exact h

end OptResult
end R3

end

/-! Compact box for the joint marginal correction. The need for the fit
is from §3 of Hexagon 2612.02598v2. Instead of successive clipping we
use a single minimizer and the signed quadratic projection estimate. -/
noncomputable section
open scoped Classical Topology
open Finset Filter
namespace R3.Fitting
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def pot (R : Finset (Finset I)) (v : Fac I V) (x : I → V) : ℝ :=
  ∑ S ∈ R, v S x

def update (ρ : (I → V) → ℝ) (R : Finset (Finset I)) (v : Fac I V) (x : I → V) : ℝ :=
  ρ x * Real.exp (pot R v x)

def obj (Q : Prob (I → V)) (ρ : (I → V) → ℝ) (R : Finset (Finset I)) (v : Fac I V) :=
  ∑ x, (update ρ R v x - Q.w x * pot R v x)

def InBox (a : ℝ) (v : Fac I V) : Prop :=
  ∀ S, Depends S (v S) ∧ ∀ x, |v S x| ≤ a

def totalErr (Q : Prob (I → V)) (μ : (I → V) → ℝ) (R : Finset (Finset I)) :=
  ∑ S ∈ R, Q.avg (fun x => |err Q μ S x|)

omit [Fintype I] [DecidableEq I] [Fintype V] in
lemma pot_bd {a : ℝ} {v : Fac I V} (R : Finset (Finset I)) (hv : InBox a v) (x : I → V) :
    |pot R v x| ≤ R.card * a := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (fun S (_ : S ∈ R) => (hv S).2 x)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

lemma totalErr_nonneg (Q : Prob (I → V)) (μ : (I → V) → ℝ)
    (R : Finset (Finset I)) : 0 ≤ totalErr Q μ R :=
  sum_nonneg fun _ _ => Q.avg_nonneg fun _ => abs_nonneg _

lemma totalErr_ge (Q : Prob (I → V)) (μ : (I → V) → ℝ)
    {R : Finset (Finset I)} {S : Finset I} (hS : S ∈ R) :
    Q.avg (fun x => |err Q μ S x|) ≤ totalErr Q μ R :=
  single_le_sum (f := fun S => Q.avg (fun x => |err Q μ S x|))
    (fun _ _ => Q.avg_nonneg fun _ => abs_nonneg _) hS

private lemma box_min [Nonempty V] (Q : Prob (I → V)) (ρ : (I → V) → ℝ)
    (R : Finset (Finset I)) {a : ℝ} (ha : 0 ≤ a) :
    ∃ v : Fac I V, InBox a v ∧ ∀ w, InBox a w → obj Q ρ R v ≤ obj Q ρ R w := by
  let box : Set (Fac I V) := Set.Icc (fun _ _ => -a) (fun _ _ => a)
  let rep (v : Fac I V) (S : Finset I) (x : I → V) := v S (pick S (proj S x))
  have hbox : IsCompact box := isCompact_Icc
  have hne : box.Nonempty := ⟨fun _ _ => 0,fun _ _ => neg_nonpos.mpr ha,fun _ _ => ha⟩
  have hcont : Continuous (fun v => obj Q ρ R (rep v)) := by
    unfold obj update pot rep
    fun_prop
  obtain ⟨v,hv,hm⟩ := hbox.exists_isMinOn hne hcont.continuousOn
  refine ⟨rep v,?_,?_⟩
  · intro S
    refine ⟨fun x y h => ?_,fun x => abs_le.mpr ⟨hv.1 S _,hv.2 S _⟩⟩
    unfold rep
    rw [proj_eq.mpr h]
  · intro w hw
    have he : rep w = w := by
      funext S x
      exact dep_proj (hw S).1 (proj_pick S (proj S x))
    have hw' : w ∈ box := ⟨fun S x => (abs_le.mp ((hw S).2 x)).1,
      fun S x => (abs_le.mp ((hw S).2 x)).2⟩
    have h := hm hw'
    change obj Q ρ R (rep v) ≤ obj Q ρ R (rep w) at h
    rwa [he] at h

private def line (v w : Fac I V) (r : ℝ) : Fac I V := fun S x => v S x + r * (w S x - v S x)

omit [Fintype I] [DecidableEq I] [Fintype V] in
private lemma box_line {a : ℝ} {v w : Fac I V} (hv : InBox a v) (hw : InBox a w)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : InBox a (line v w r) := by
  intro S
  constructor
  · intro x y he
    unfold line
    rw [(hv S).1 _ _ he,(hw S).1 _ _ he]
  · intro x
    rw [line,show v S x + r * (w S x - v S x) =
      (1-r) * v S x + r * w S x by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg (sub_nonneg.mpr hr')]
    exact (add_le_add (mul_le_mul_of_nonneg_left ((hv S).2 x) (sub_nonneg.mpr hr'))
      (mul_le_mul_of_nonneg_left ((hw S).2 x) hr)).trans_eq (by ring)

private lemma deriv_nonneg {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0)
    (hm : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → f 0 ≤ f r) : 0 ≤ d := by
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx hx'
  change 0 < x at hx
  change x < 1 at hx'
  rw [zero_add,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hx.le) (sub_nonneg.mpr (hm x hx.le hx'.le))

private lemma diff_obj (Q : Prob (I → V)) (ρ : (I → V) → ℝ) (R : Finset (Finset I))
    (v w : Fac I V) :
    HasDerivAt (fun r => obj Q ρ R (line v w r))
      (∑ x, (update ρ R v x * (pot R w x - pot R v x) -
        Q.w x * (pot R w x - pot R v x))) 0 := by
  have hpot (x : I → V) (r : ℝ) :
      pot R (line v w r) x = pot R v x + r * (pot R w x - pot R v x) := by
    simp only [pot,line,sum_add_distrib,← mul_sum,sum_sub_distrib]
  unfold obj update
  apply HasDerivAt.fun_sum
  intro x _
  have h := ((hasDerivAt_id' (0:ℝ)).mul_const (pot R w x-pot R v x)).const_add (pot R v x)
  simp only [one_mul] at h
  simpa only [hpot,zero_mul,add_zero,mul_assoc] using
    (h.exp.const_mul (ρ x)).fun_sub (h.const_mul (Q.w x))

private def opposed (a r : ℝ) := if r < 0 then a else -a

private lemma opposed_eq (a r : ℝ) : r * opposed a r = -a * |r| := by
  unfold opposed
  split
  next hr => rw [abs_of_neg hr];ring
  next hr => rw [abs_of_nonneg (le_of_not_gt hr)];ring

lemma box_balance [Nonempty V] (Q : Prob (I → V)) {ρ : (I → V) → ℝ}
    {O : Finset I} {E : Finset (Finset I)} (G : Frame O E)
    (hs : ∀ S ∈ roots O E, Supported Q S ρ)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ v : Fac I V, InBox a v ∧
      let R := roots O E
      let μ := update ρ R v
      mob O E (fun S => Q.avg (fun x => err Q μ S x * linearField Q R v S x)) ≤
        -a * totalErr Q μ R := by
  let R := roots O E
  obtain ⟨v,hv,hm⟩ := box_min Q ρ R ha
  let μ := update ρ R v
  have hs' : ∀ S ∈ R, Supported Q S μ :=
    fun S hS => (hs S hS).mul (fun x => Real.exp (pot R v x))
  let w : Fac I V := fun S x => opposed a (err Q μ S x)
  have hw : InBox a w := by
    intro S
    refine ⟨dep_fun (err_dep Q μ S) (opposed a), ?_⟩
    intro x
    unfold w opposed
    split <;> simp [abs_of_nonneg ha]
  have hmin := deriv_nonneg (diff_obj Q ρ R v w) (by
    intro r hr hr'
    have h0 : line v w 0 = v := by funext S x;simp [line]
    rw [h0]
    exact hm _ (box_line hv hw hr hr'))
  have transform (u : Fac I V) (hu : InBox a u) :
      (∑ S ∈ R, Q.avg (fun x => err Q μ S x * u S x)) =
        W μ (pot R u) - Q.avg (pot R u) := by
    unfold pot
    rw [W_sum, Prob.avg_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun S hS => err_test (hs' S hS) (hu S).1
  refine ⟨v,hv,?_⟩
  change mob O E (fun S => Q.avg (fun x => err Q μ S x * linearField Q R v S x))
      ≤ -a * totalErr Q μ R
  rw [G.balance Q μ hs' v]
  calc
    _ ≤ ∑ S ∈ R, Q.avg (fun x => err Q μ S x * w S x) := by
      rw [transform _ hv,transform _ hw]
      change 0 ≤ ∑ x, (μ x * _ - Q.w x * _) at hmin
      simp only [mul_sub,sum_sub_distrib] at hmin
      unfold W Prob.avg
      linarith
    _ = _ := by simp only [w,opposed_eq,Q.avg_const_mul,totalErr,mul_sum]

end R3.Fitting

end

/-! Finite one-sided perturbations and their exact entropy remainders. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Opt

variable {α β : Type} [Fintype α] [Fintype β]
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {P Q R : Prob α}

theorem entropy_change (hp : P.ac Q) (hq : Q.ac R) :
    KL P R = KL P Q + P.avg (fun x => Real.log (Q.w x / R.w x)) := by
  rw [KL,KL,← P.avg_add]
  apply avg_eq
  intro x hx
  have hq' := Prob.ac_pos hp hx
  have hr := Prob.ac_pos hq hq'
  rw [Real.log_div hx.ne' hr.ne',Real.log_div hx.ne' hq'.ne',
    Real.log_div hq'.ne' hr.ne']
  ring

theorem entropy_marg_change {P Q : Prob (I → V)} {π : I → Prob V}
    (hp : P.ac Q) (hq : Q.ac (Prob.pi π)) (i : I) :
    KL (P.marg i) (π i) = KL (P.marg i) (Q.marg i) +
      P.avg (fun x => Real.log ((Q.marg i).w (x i) / (π i).w (x i))) := by
  have hh : (P.marg i).ac (Q.marg i) := Prob.ac_map hp _
  rw [entropy_change hh (ac_marg hq i)]
  exact congrArg (_ + ·) (P.avg_map _ _)

def decAtom (Q : Prob α) (a : α) (s : ℝ) (hs : 0 ≤ s) (ha : s ≤ Q.w a) : Prob α where
  w x := (1+s) * Q.w x - (if a = x then s else 0)
  nn x := by
    by_cases h : a = x
    · subst x
      rw [ite_eq_left rfl]
      nlinarith
    · rw [ite_eq_right h,sub_zero]
      exact mul_nonneg (by linarith) (Q.nn _)
  total := by
    rw [sum_sub_distrib, ← mul_sum, Q.total]
    simp

variable {a : α} {s : ℝ} (hs : 0 ≤ s) (ha : s ≤ Q.w a)
include hs ha

theorem decAtom_avg (f : α → ℝ) :
    (decAtom Q a s hs ha).avg f = (1+s)*Q.avg f - s*f a := by
  simp only [Prob.avg,decAtom,sub_mul,sum_sub_distrib,ite_mul,zero_mul]
  simp [mul_assoc, mul_sum]

theorem decAtom_ac : (decAtom Q a s hs ha).ac Q := by
  intro x hx
  by_cases h : a = x
  · subst x
    have ht : s = 0 := by linarith
    simp [decAtom,hx,ht]
  · simp [decAtom,hx,h]

theorem decAtom_kl (hq : 0 < Q.w a) :
    KL (decAtom Q a s hs ha) Q ≤ s^2 / Q.w a := by
  let U := decAtom Q a s hs ha
  have he : KL U Q ≤ U.avg (fun x => s - (if a=x then s / Q.w a else 0)) := by
    apply U.avg_mono_w
    intro x hx
    have hq' := Prob.ac_pos (decAtom_ac hs ha) hx
    refine (Real.log_le_sub_one_of_pos (div_pos hx hq')).trans ?_
    by_cases he : a = x
    · subst x
      simp only [U, decAtom, ite_true, sub_div, mul_div_cancel_right₀ _ hq.ne']
      linarith
    · simp only [U,decAtom,ite_eq_right he,sub_zero,mul_div_cancel_right₀ _ hq'.ne']
      linarith
  refine he.trans ?_
  rw [Prob.avg_sub, Prob.avg_const]
  have hsum : U.avg (fun x => if a=x then s / Q.w a else 0) = U.w a * (s/Q.w a) := by
    simp [Prob.avg,mul_ite]
  rw [hsum]
  simp only [U,decAtom,ite_true]
  field_simp
  nlinarith

theorem decAtom_map (f : α → β) (y : β) :
    ((decAtom Q a s hs ha).map f).w y =
      (1+s) * (Q.map f).w y - (if f a = y then s else 0) := by
  rw [Prob.map_w, Prob.map_w, Prob.mass, decAtom_avg, Prob.mass]
  simp [mul_ite]

omit hs ha

theorem tv_ge (P Q : Prob (I → V)) (e : Finset I) : 0 ≤ tv P Q e :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem tv_le (P Q : Prob (I → V)) (e : Finset I) : tv P Q e ≤ 2 := by
  calc
    _ ≤ ∑ z, ((P.res e).w z + (Q.res e).w z) := sum_le_sum fun z _ => by
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg ((P.res e).nn _),
        abs_of_nonneg ((Q.res e).nn _)])
    _ = _ := by rw [sum_add_distrib, Prob.total, Prob.total]; norm_num

private lemma tv_step {a b c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    |(1+t)*a-c-b| ≤ |a-b| + t*a + c := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self (a-b),neg_le_abs (a-b),mul_nonneg ht ha]

private theorem diff_dec {Q : Prob α} {x : α} {s : ℝ}
    (hs : 0 ≤ s) (ha : s ≤ Q.w x) (T : Prob β) (f : α → β) :
    (∑ z, |((decAtom Q x s hs ha).map f).w z - T.w z|) ≤
      (∑ z, |(Q.map f).w z - T.w z|) + 2*s := by
  calc
    _ ≤ ∑ z, (|(Q.map f).w z - T.w z| + s*(Q.map f).w z + (if f x = z then s else 0)) :=
      sum_le_sum fun z _ => by
        rw [decAtom_map]
        exact tv_step ((Q.map f).nn z) (by split <;> simp [hs]) hs
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, Prob.total]
      simp
      ring

theorem tv_dec {Q : Prob (I → V)} {x : I → V} {s : ℝ}
    (hs : 0 ≤ s) (ha : s ≤ Q.w x) (T : Prob (I → V)) (e : Finset I) :
    tv (decAtom Q x s hs ha) T e ≤ tv Q T e + 2*s :=
  diff_dec hs ha (T.res e) (fun u (i : ↥e) => u i)

theorem targets_le (A : OptProblem I V) (h : A.Good) :
    (A.targets.card : ℝ) ≤ (A.t:ℝ)^2 := by
  have he : A.targets ⊆ (univ ×ˢ univ : Finset (I × I)).image (fun z => {z.1,z.2}) := by
    intro e hx
    have hk := (mem_powersetCard.mp (mem_filter.mp (h.target_sub hx)).1).2
    obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp hk
    exact mem_image.mpr ⟨(i,j), by simp,rfl⟩
  have hc := (card_le_card he).trans card_image_le
  rw [card_product,card_univ] at hc
  have hs : Fintype.card I ≤ A.t := Nat.le_of_lt h.size
  rw [sq]
  exact_mod_cast hc.trans (Nat.mul_le_mul hs hs)

end R3.Opt

end
