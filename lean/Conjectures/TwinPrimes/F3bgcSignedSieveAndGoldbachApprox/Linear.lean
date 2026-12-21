import Conjectures.TwinPrimes.F3bgcSignedSieveAndGoldbachApprox.Rows

/-
SPDX-License-Identifier: Apache-2.0
The content and common-slope reduction below is adapted from Normalization
by the Goldbach-Proofs contributors to F3ChowlaSmallSlopeLinearFormsAndGcdStripping.
Here the centered estimate is deduced from Chowla02.Correlation.
-/
namespace PairedLinear
def UniformDecay : Prop :=
(∃ (ε₀ δ₀ C₀ : ℝ), 0 < ε₀ ∧ 0 < δ₀ ∧ 0 < C₀ ∧
  ∀ (N : ℕ), 1 ≤ N →
    ∀ (MN : Finset (Polynomial (ZMod 3))),
      (∀ X : Polynomial (ZMod 3), X ∈ MN ↔ Polynomial.Monic X ∧ X.natDegree = N) →
    ∀ (mu : Polynomial (ZMod 3) → ℤ),
      (∀ f : Polynomial (ZMod 3),
        (f = 0 → mu f = 0) ∧
        (f ≠ 0 →
          (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
          (¬ Squarefree f → mu f = 0))) →
    ∀ (a b c d : Polynomial (ZMod 3)),
      a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
      (a.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
      (c.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
      (∀ X ∈ MN, Polynomial.Monic (a * X + b) ∧ (a * X + b).natDegree = N + a.natDegree) →
      (∀ X ∈ MN, Polynomial.Monic (c * X + d) ∧ (c * X + d).natDegree = N + c.natDegree) →
    ∀ (ψ : Polynomial (ZMod 3) → ℂ),
      ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
      (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
      ‖((3 : ℂ) ^ N)⁻¹ *
        MN.sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (mu (c * X + d) : ℂ))‖ ≤
        C₀ * (3 : ℝ) ^ (-(δ₀ * (N : ℝ))))

end PairedLinear
/- Task06Algebra.lean -/
namespace PairedLinear
open Polynomial UniqueFactorizationMonoid
open scoped Classical

abbrev R := Polynomial (ZMod 3)

def Mob (μ : R → ℤ) : Prop :=
  ∀ f, (f = 0 → μ f = 0) ∧ (f ≠ 0 →
    (Squarefree f → μ f = (-1 : ℤ) ^ (normalizedFactors f).card) ∧
    (¬ Squarefree f → μ f = 0))

variable {μ : R → ℤ} {a b c d u v g : R} {N : ℕ}

theorem Mob.bound (h : Mob μ) (f : R) : ‖(μ f : ℂ)‖ ≤ 1 := by
  by_cases hf : f = 0
  · simp [(h f).1 hf]
  by_cases hs : Squarefree f
  · simp [((h f).2 hf).1 hs]
  · simp [((h f).2 hf).2 hs]

theorem Mob.kill (h : Mob μ) {f : R} (hn : ¬ Squarefree f) : μ f = 0 := by
  by_cases hf : f = 0
  · exact (h f).1 hf
  · exact ((h f).2 hf).2 hn

theorem Mob.repeated (h : Mob μ) {P f : R} (hp : ¬ IsUnit P) (hd : P ^ 2 ∣ f) :
    μ f = 0 :=
  h.kill fun hs => hp (hs P (by rwa [← pow_two]))

theorem Mob.strip (h : Mob μ) (a b : R) :
    μ (a*b) = if IsCoprime a b then μ a * μ b else 0 := by
  split
  next hc =>
    by_cases ha : a = 0
    · simp [ha, (h 0).1 rfl]
    by_cases hb : b = 0
    · simp [hb, (h 0).1 rfl]
    by_cases hsa : Squarefree a
    · by_cases hsb : Squarefree b
      · have hs : Squarefree (a*b) := squarefree_mul_iff.mpr ⟨hc.isRelPrime,hsa,hsb⟩
        rw [((h _).2 (mul_ne_zero ha hb)).1 hs, ((h _).2 ha).1 hsa, ((h _).2 hb).1 hsb,
          normalizedFactors_mul ha hb, Multiset.card_add, pow_add]
      · rw [h.kill hsb, mul_zero]
        exact h.kill fun hs => hsb (squarefree_mul_iff.mp hs).2.2
    · rw [h.kill hsa, zero_mul]
      exact h.kill fun hs => hsa (squarefree_mul_iff.mp hs).2.1
  next hc =>
    exact h.kill fun hs => hc (isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hs).1)

/-- A centered row has value a*u+b on deg u < N. Its value b at the origin
is monic even when a has leading coefficient -1. -/
def Row (N : ℕ) (a b : R) : Prop :=
  a ≠ 0 ∧ b.Monic ∧ b.natDegree = N + a.natDegree

theorem factor_pair (ha : a ≠ 0) (b : R) :
    ∃ g A B : R, g.Monic ∧ A ≠ 0 ∧ a = g*A ∧ b = g*B ∧ IsCoprime A B := by
  let g := gcd a b
  have hg : g ≠ 0 := gcd_ne_zero_of_left ha
  have hm : g.Monic := (normalize_eq_self_iff_monic hg).mp (normalize_gcd a b)
  exact ⟨g, a / g, b / g, hm, left_div_gcd_ne_zero ha,
    (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left a b)).symm,
    (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right a b)).symm,
    isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg⟩

theorem Row.strip (h : Row N a b) :
    ∃ g A B : R, g.Monic ∧ Row N A B ∧ a = g*A ∧ b = g*B ∧ IsCoprime A B ∧
      a.natDegree = g.natDegree + A.natDegree := by
  obtain ⟨g,A,B,hg,hA,rfl,rfl,hc⟩ := factor_pair h.1 b
  have hB := hg.of_mul_monic_left h.2.1
  have ha := natDegree_mul hg.ne_zero hA
  refine ⟨g,A,B,hg,⟨hA,hB,?_⟩,rfl,rfl,hc,ha⟩
  have hh := h.2.2
  rw [ha, hg.natDegree_mul hB] at hh
  omega

theorem content_det (g u a b c d : R) :
    (g*a)*(u*d)-(u*c)*(g*b) = (g*u)*(a*d-c*b) := by ring

theorem slope_det (g a b c d : R) :
    (g*a)*d-(g*c)*b = g*(a*d-c*b) := by ring

theorem primitive_det (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hac : IsCoprime a c) : IsCoprime (c*a) (a*d-c*b) := by
  apply IsCoprime.mul_left
  · obtain ⟨s,t,h⟩ := hac.symm.mul_right hcd
    exact ⟨s + t*b,t,by linear_combination h⟩
  · obtain ⟨s,t,h⟩ := hac.mul_right hab
    exact ⟨s + t*d,-t,by linear_combination h⟩

end PairedLinear

/- Task06Fourier.lean -/
namespace PairedLinear
open Polynomial Finset
open scoped Classical
noncomputable section

def box (N : ℕ) : Finset R :=
  let _ := Fintype.ofEquiv (Fin N → ZMod 3) (degreeLTEquiv (ZMod 3) N).toEquiv.symm
  univ.image fun x : degreeLT (ZMod 3) N => x.val

@[simp] theorem mem_box {x : R} {N : ℕ} :
    x ∈ box N ↔ x.degree < (N : WithBot ℕ) := by
  simp only [box, mem_image, mem_univ, true_and]
  exact ⟨by rintro ⟨u,rfl⟩; exact mem_degreeLT.mp u.property,
    fun h => ⟨⟨x,mem_degreeLT.mpr h⟩,rfl⟩⟩

def Twist (ψ : R → ℂ) : Prop :=
  ψ 0 = 1 ∧ (∀ u v, ψ (u+v) = ψ u * ψ v) ∧ ∀ u, ‖ψ u‖ = 1

def Bound (S : Finset R) (f : R → ℂ) (B : ℝ) : Prop :=
  ∀ ψ : R → ℂ, Twist ψ → ‖∑ x ∈ S, ψ x * f x‖ ≤ B

variable {S : Finset R} {f : R → ℂ} {B : ℝ} {g : R}

theorem Bound.mono (h : Bound S f B) {L : ℝ} (hl : B ≤ L) : Bound S f L :=
  fun ψ hψ => (h ψ hψ).trans hl

theorem Bound.nonneg (h : Bound S f B) : 0 ≤ B :=
  (norm_nonneg _).trans (h (fun _ => 1) ⟨rfl,by simp,by simp⟩)

/-- Restricting an unnormalized sum to a single additive fiber costs no
factor if the original bound holds for every additive character. -/
theorem Bound.fiber (h : Bound S f B) {H : Type} [AddCommGroup H] [Fintype H]
    (q : R →+ H) (t : H) :
    Bound (S.filter (fun x => q x = t)) f B := by
  intro ψ hψ
  have hχ (χ : AddChar H ℂ) :
      ‖∑ x ∈ S, χ (q x - t) * (ψ x * f x)‖ ≤ B := by
    have ht : Twist (fun x => χ (q x) * ψ x) := by
      refine ⟨by simp [hψ.1],fun u v => ?_,fun u => ?_⟩
      · dsimp only
        rw [map_add, χ.map_add_eq_mul, hψ.2.1]
        ring
      · rw [norm_mul, χ.norm_apply, hψ.2.2, one_mul]
    calc
      _ = ‖χ (-t) * ∑ x ∈ S, (χ (q x) * ψ x) * f x‖ := by
        rw [mul_sum]
        congr 1
        exact sum_congr rfl fun x _ => by
          rw [sub_eq_add_neg, χ.map_add_eq_mul]
          ring
      _ ≤ B := by rw [norm_mul, χ.norm_apply, one_mul]; exact h _ ht
  have ht : (Fintype.card H : ℂ) * ∑ x ∈ S.filter (fun x => q x = t), ψ x * f x =
      ∑ χ : AddChar H ℂ, ∑ x ∈ S, χ (q x - t) * (ψ x * f x) := by
    rw [sum_comm, sum_filter, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, AddChar.sum_apply_eq_ite, sub_eq_zero]
    split <;> simp
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card H)).mp
  rw [← Complex.norm_natCast, ← norm_mul, ht, Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun χ _ => hχ χ)).trans ?_)
  rw [sum_const, card_univ, AddChar.card_eq, nsmul_eq_mul]

/-- Quotient coordinates, also valid for reducible g and g = 1.
Power basis construction as in Chowla02.crtField, CrtJet.lean. -/
abbrev residueFinite (hg : g.Monic) : Fintype (AdjoinRoot g) :=
  Fintype.ofEquiv (Fin g.natDegree → ZMod 3) (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm

theorem Bound.periodic (h : Bound S f B) (hg : g.Monic) (w : R → ℂ)
    (hw : ∀ x, ‖w x‖ ≤ 1) (hp : ∀ x y, g ∣ x-y → w x = w y) :
    Bound S (fun x => w x * f x) ((3:ℝ)^g.natDegree * B) := by
  let _ := residueFinite hg
  have hc : Fintype.card (AdjoinRoot g) = 3^g.natDegree := by
    rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  intro ψ hψ
  let q := (AdjoinRoot.mk g).toAddMonoidHom
  have ht (t : AdjoinRoot g) :
      ‖∑ x ∈ S.filter (fun x => q x = t), ψ x * (w x * f x)‖ ≤ B := by
    let y := AdjoinRoot.modByMonicHom hg t
    have hy : q y = t := AdjoinRoot.mk_leftInverse hg t
    calc
      _ = ‖w y * ∑ x ∈ S.filter (fun x => q x = t), ψ x * f x‖ := by
        rw [mul_sum]
        congr 1
        refine sum_congr rfl fun x hx => ?_
        have he : q x = q y := ((mem_filter.mp hx).2).trans hy.symm
        rw [hp x y (AdjoinRoot.mk_eq_mk.mp he)]
        ring
      _ ≤ B := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hw y)).trans (h.fiber q t ψ hψ)
  rw [← sum_fiberwise S q (fun x => ψ x * (w x * f x))]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun t _ => ht t)).trans ?_)
  rw [sum_const, card_univ, hc, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

end
end PairedLinear

/- Task06Content.lean -/
namespace PairedLinear
open Polynomial Finset
open scoped Classical
noncomputable section

def pair (μ : R → ℤ) (a b c d x : R) : ℂ :=
  (μ (a*x+b) : ℂ) * (μ (c*x+d) : ℂ)

def mask (μ : R → ℤ) (g a b x : R) : ℂ :=
  if IsCoprime g (a*x+b) then (μ g : ℂ) else 0

variable {μ : R → ℤ} {a b c d g t x y : R} {S : Finset R} {B : ℝ}

theorem mask_le (hμ : Mob μ) (g a b x : R) : ‖mask μ g a b x‖ ≤ 1 := by
  unfold mask
  split
  · exact hμ.bound _
  · simp

theorem coprime_mod (h : g ∣ x-y) : IsCoprime g x ↔ IsCoprime g y := by
  rw [← isRelPrime_iff_isCoprime, ← isRelPrime_iff_isCoprime]
  exact ⟨fun hc p hp hy => hc hp ((dvd_sub_left hy).mp (hp.trans h)),
    fun hc p hp hx => hc hp ((dvd_sub_right hx).mp (hp.trans h))⟩

theorem mask_periodic (μ : R → ℤ) (a b : R) (h : g ∣ x-y) :
    mask μ g a b x = mask μ g a b y := by
  have hd : g ∣ (a*x+b)-(a*y+b) := by
    rw [add_sub_add_right_eq_sub, ← mul_sub]
    exact h.mul_left a
  simp only [mask, coprime_mod hd]

theorem Mob.row_factor (hμ : Mob μ) (g a b x : R) :
    (μ (g*a*x+g*b) : ℂ) = mask μ g a b x * (μ (a*x+b) : ℂ) := by
  rw [mul_assoc, ← mul_add, hμ.strip, mask]
  split <;> simp

/-- Each content factor is treated independently, including the case of
a common prime in both contents. No condition on their multiplicities. -/
theorem Bound.restore_content (h : Bound S (pair μ a b c d) B)
    (hμ : Mob μ) (hg : g.Monic) (ht : t.Monic) :
    Bound S (pair μ (g*a) (g*b) (t*c) (t*d)) ((3:ℝ)^(g.natDegree+t.natDegree) * B) := by
  let w := fun x => mask μ g a b x * mask μ t c d x
  have he : pair μ (g*a) (g*b) (t*c) (t*d) = fun x => w x * pair μ a b c d x := by
    funext x
    dsimp only [w,pair]
    rw [hμ.row_factor, hμ.row_factor]
    ring
  rw [he, ← hg.natDegree_mul ht]
  apply h.periodic (hg.mul ht)
  · intro x
    dsimp only [w]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mask_le hμ _ _ _ _)).trans
      (mask_le hμ _ _ _ _)
  · intro x y hd
    exact congrArg₂ (· * ·)
      (mask_periodic μ a b ((dvd_mul_right g t).trans hd))
      (mask_periodic μ c d ((dvd_mul_left t g).trans hd))

end
end PairedLinear

/- Task06Center.lean -/
namespace PairedLinear
open Polynomial Finset
open scoped Classical
noncomputable section

def Monics (N : ℕ) (S : Finset R) : Prop :=
  ∀ x, x ∈ S ↔ x.Monic ∧ x.natDegree = N

variable {N : ℕ} {x a b c d : R} {S : Finset R}

theorem center_mem : x - X^N ∈ box N ↔ x.Monic ∧ x.natDegree = N := by
  have hm : (X^N : R).Monic := monic_X_pow _
  have hd : (X^N : R).degree = (N : WithBot ℕ) := degree_X_pow _
  rw [mem_box, ← hd]
  constructor
  · intro h
    have ht := hm.add_of_left h
    have hn := (natDegree_add_eq_left_of_degree_lt h).trans (natDegree_X_pow _)
    rw [add_sub_cancel] at ht hn
    exact ⟨ht,hn⟩
  · rintro ⟨hx,hn⟩
    apply degree_sub_lt_right _ hm.ne_zero (hx.leadingCoeff.trans hm.leadingCoeff.symm)
    rw [degree_eq_natDegree hx.ne_zero,hn,hd]

def monics (N : ℕ) : Finset R := (box N).image fun u => u+X^N

theorem monics_spec (N : ℕ) : Monics N (monics N) := by
  intro x
  rw [monics,mem_image,← center_mem]
  exact ⟨by rintro ⟨u,hu,rfl⟩; simpa using hu,
    fun hx => ⟨_,hx,sub_add_cancel _ _⟩⟩

theorem Monics.recenter (h : Monics N S) (μ : R → ℤ) (a b c d : R) (ψ : R → ℂ) :
    (∑ x ∈ S, ψ (x-X^N) * (μ (a*x+b) : ℂ) * (μ (c*x+d) : ℂ)) =
      ∑ u ∈ box N, ψ u * pair μ a (a*X^N+b) c (c*X^N+d) u := by
  refine sum_bij (fun x _ => x-X^N) (fun x hx => center_mem.mpr ((h x).mp hx))
    (fun _ _ _ _ he => sub_left_inj.mp he) ?_ ?_
  · intro u hu
    refine ⟨u+X^N, (h _).mpr (center_mem.mp ?_), add_sub_cancel_right _ _⟩
    simpa only [add_sub_cancel_right] using hu
  · intro x _
    rw [pair, mul_assoc, show a*(x-X^N)+(a*X^N+b) = a*x+b by ring,
      show c*(x-X^N)+(c*X^N+d) = c*x+d by ring]

theorem center_det (a b c d t : R) :
    a*(c*t+d)-c*(a*t+b) = a*d-c*b := by ring

def scale (N : ℕ) (δ C : ℝ) : ℝ := C * (3:ℝ)^((N:ℝ)-δ*(N:ℝ))

theorem normalized_iff (N : ℕ) (δ C : ℝ) (z : ℂ) :
    ‖((3:ℂ)^N)⁻¹ * z‖ ≤ C * (3:ℝ)^(-(δ*(N:ℝ))) ↔ ‖z‖ ≤ scale N δ C := by
  rw [norm_mul,norm_inv,norm_pow,Complex.norm_ofNat,inv_mul_le_iff₀ (by positivity),
    scale, sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<3),Real.rpow_natCast,mul_left_comm]

end
end PairedLinear

/- Task06Slope.lean -/
namespace PairedLinear
open Polynomial Finset
open scoped Classical
noncomputable section

variable {N : ℕ} {μ : R → ℤ} {a b c d g x : R} {f : R → ℂ} {B : ℝ}

theorem mul_mem_box (hg : g ≠ 0) :
    g*x ∈ box (N + g.natDegree) ↔ x ∈ box N := by
  by_cases hx : x = 0
  · simp [hx]
  rw [mem_box, mem_box, degree_eq_natDegree (mul_ne_zero hg hx), natDegree_mul hg hx,
    degree_eq_natDegree hx, Nat.cast_lt, Nat.cast_lt]
  omega

theorem Row.unscale (hg : g.Monic) (h : Row N (g*a) b) :
    Row (N+g.natDegree) a b := by
  have ha := (mul_ne_zero_iff.mp h.1).2
  exact ⟨ha,h.2.1,by rw [h.2.2, natDegree_mul hg.ne_zero ha, add_assoc]⟩

theorem Row.neg (h : Row N a b) : Row N (-a) b :=
  ⟨neg_ne_zero.mpr h.1,h.2.1,by rw [natDegree_neg,h.2.2]⟩

theorem Row.value (h : Row N a b) (hx : x ∈ box N) :
    (a*x+b).Monic ∧ (a*x+b).natDegree = N+a.natDegree := by
  have hd : (a*x).degree < b.degree := by
    rw [degree_eq_natDegree h.2.1.ne_zero,h.2.2]
    exact mem_box.mp ((mul_mem_box h.1).mpr hx)
  rw [add_comm]
  exact ⟨h.2.1.add_of_left hd, (natDegree_add_eq_left_of_degree_lt hd).trans h.2.2⟩

/-- Orthogonality restricts v to multiples of g. The quotient map extends
the original twist from this subgroup to the full enlarged box. -/
theorem Bound.pull_mul (hg : g.Monic) (h : Bound (box (N+g.natDegree)) f B) :
    Bound (box N) (fun x => f (g*x)) B := by
  intro ψ hψ
  let _ := residueFinite hg
  let q := (AdjoinRoot.mk g).toAddMonoidHom
  let χ := fun x : R => ψ (x /ₘ g)
  have hc : Twist χ := by
    refine ⟨by simpa only [χ,zero_divByMonic] using hψ.1,?_,fun _ => hψ.2.2 _⟩
    intro u v
    dsimp only [χ]
    rw [add_divByMonic,hψ.2.1]
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.fiber q 0 χ hc)
  refine sum_bij (fun x _ => g*x) (fun x hx => ?_)
    (fun _ _ _ _ he => mul_left_cancel₀ hg.ne_zero he) ?_ (fun x _ => ?_)
  · exact mem_filter.mpr ⟨(mul_mem_box hg.ne_zero).mpr hx,AdjoinRoot.mk_eq_zero.mpr (dvd_mul_right g x)⟩
  · intro y hy
    obtain ⟨hd,he⟩ := mem_filter.mp hy
    obtain ⟨u,rfl⟩ := AdjoinRoot.mk_eq_zero.mp he
    exact ⟨u,(mul_mem_box hg.ne_zero).mp hd,rfl⟩
  · simp only [χ, mul_divByMonic_cancel_left _ hg]

theorem Bound.restore_slope (hg : g.Monic)
    (h : Bound (box (N+g.natDegree)) (pair μ a b c d) B) :
    Bound (box N) (pair μ (g*a) b (g*c) d) B := by
  have he : pair μ (g*a) b (g*c) d = fun x => pair μ a b c d (g*x) := by
    funext x
    rw [pair,pair,mul_comm g a,mul_comm g c,mul_assoc a,mul_assoc c]
  rw [he]
  exact h.pull_mul hg

theorem Bound.reflect (h : Bound (box N) (pair μ (-a) b (-c) d) B) :
    Bound (box N) (pair μ a b c d) B := by
  intro ψ hψ
  have hc : Twist (fun x => ψ (-x)) :=
    ⟨by simpa using hψ.1, fun u v => by simpa only [neg_add] using hψ.2.1 (-u) (-v),
      fun _ => hψ.2.2 _⟩
  refine le_trans (le_of_eq (congrArg norm ?_)) (h _ hc)
  refine sum_bij (fun x _ => -x) (fun x hx => by simpa using hx)
    (fun _ _ _ _ he => neg_injective he) ?_ (fun x _ => ?_)
  · exact fun x hx => ⟨-x, by simpa using hx, neg_neg _⟩
  · simp only [pair, neg_mul_neg, neg_neg]

theorem monic_or_neg (ha : a ≠ 0) : a.Monic ∨ (-a).Monic := by
  have hz := leadingCoeff_ne_zero.mpr ha
  have ht : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ -z = 1 := by decide
  rw [Monic, Monic, leadingCoeff_neg]
  exact ht _ hz

end
end PairedLinear

/- Task06Reduction.lean -/
namespace PairedLinear
open Polynomial Finset
open scoped Classical
noncomputable section

/-- Only a primitive, centered estimate with a monic first slope is required.
The second slope may have either sign. -/
def Core (ε δ C : ℝ) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (μ : R → ℤ), Mob μ → ∀ a b c d : R,
    Row N a b → Row N c d → a.Monic →
    IsCoprime a b → IsCoprime c d → IsCoprime a c →
    a*d-c*b ≠ 0 → IsCoprime (c*a) (a*d-c*b) →
    (a.natDegree : ℝ) ≤ ε*N → (c.natDegree : ℝ) ≤ ε*N →
    Bound (box N) (pair μ a b c d) (scale N δ C)

def PrimitiveDecay : Prop := ∃ ε δ C, 0 < ε ∧ 0 < δ ∧ 0 < C ∧ Core ε δ C

variable {N : ℕ} {μ : R → ℤ} {a b c d : R} {ε δ C : ℝ}

theorem Core.both_signs (H : Core ε δ C) (hN : 1 ≤ N) (hμ : Mob μ)
    (ha : Row N a b) (hc : Row N c d)
    (hab : IsCoprime a b) (hcd : IsCoprime c d) (hac : IsCoprime a c)
    (hd : a*d-c*b ≠ 0) (hda : (a.natDegree:ℝ) ≤ ε*N) (hdc : (c.natDegree:ℝ) ≤ ε*N) :
    Bound (box N) (pair μ a b c d) (scale N δ C) := by
  rcases monic_or_neg ha.1 with hm | hm
  · exact H N hN μ hμ a b c d ha hc hm hab hcd hac hd (primitive_det hab hcd hac) hda hdc
  · have ht : -a*d- -c*b ≠ 0 := by rw [show -a*d- -c*b = -(a*d-c*b) by ring]; exact neg_ne_zero.mpr hd
    have hp := hac.neg_left.neg_right
    exact Bound.reflect (H N hN μ hμ (-a) b (-c) d ha.neg hc.neg hm
      hab.neg_left hcd.neg_left hp ht (primitive_det hab.neg_left hcd.neg_left hp)
      (by rwa [natDegree_neg]) (by rwa [natDegree_neg]))

theorem loss_budget {i j s e f : ℕ}
    (ha : i + (s+e) = a.natDegree) (hc : j + (s+f) = c.natDegree) :
    i + j + s + s ≤ a.natDegree + c.natDegree := by omega

theorem absorb {i j s : ℕ} (hδ : 0 < δ) (hC : 0 < C)
    (h : ((i+j+s:ℕ):ℝ) ≤ δ/2*N) :
    (3:ℝ)^(i+j) * scale (N+s) δ C ≤ scale N (δ/2) C := by
  unfold scale
  rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<3)]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast at h ⊢
  linarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) s)]

theorem Core.general (H : Core ε δ C) (hε : 0 < ε) (hδ : 0 < δ) (hC : 0 < C)
    (hN : 1 ≤ N) (hμ : Mob μ) (ha : Row N a b) (hc : Row N c d)
    (hd : a*d-c*b ≠ 0) (hda : (a.natDegree:ℝ) ≤ min ε (δ/4)*N)
    (hdc : (c.natDegree:ℝ) ≤ min ε (δ/4)*N) :
    Bound (box N) (pair μ a b c d) (scale N (δ/2) C) := by
  obtain ⟨i,a₁,b₁,hi,h₁,rfl,rfl,hp,di⟩ := ha.strip
  obtain ⟨j,c₁,d₁,hj,h₂,rfl,rfl,hq,dj⟩ := hc.strip
  obtain ⟨g,A,D,hg,hA,rfl,rfl,hAD⟩ := factor_pair h₁.1 c₁
  have H₁ := h₁.unscale hg
  have H₂ := h₂.unscale hg
  rw [natDegree_mul hg.ne_zero hA] at di
  rw [natDegree_mul hg.ne_zero H₂.1] at dj
  rw [content_det, slope_det] at hd
  have hdet := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).2).2
  have ht (x y : ℕ) (hy : x ≤ y) (h : (y:ℝ) ≤ min ε (δ/4)*N) :
      (x:ℝ) ≤ ε*((N+g.natDegree:ℕ):ℝ) :=
    (Nat.cast_le.mpr hy).trans (h.trans (mul_le_mul (min_le_left _ _) (Nat.cast_le.mpr
      (Nat.le_add_right N _)) (Nat.cast_nonneg _) hε.le))
  have hb := H.both_signs (by omega : 1 ≤ N+g.natDegree) hμ H₁ H₂
    hp.of_mul_left_right hq.of_mul_left_right hAD hdet
    (ht _ _ (by omega) hda) (ht _ _ (by omega) hdc)
  apply ((hb.restore_slope hg).restore_content hμ hi hj).mono
  apply absorb hδ hC
  have hdeg := loss_budget di.symm dj.symm
  refine (Nat.cast_le.mpr (show i.natDegree + j.natDegree + g.natDegree ≤
      (i*(g*A)).natDegree + (j*(g*D)).natDegree by omega)).trans ?_
  rw [Nat.cast_add]
  have ht' := mul_le_mul_of_nonneg_right (min_le_right ε (δ/4)) (Nat.cast_nonneg (α:=ℝ) N)
  linarith

theorem primitive_to_uniform (H : PrimitiveDecay) : UniformDecay := by
  obtain ⟨ε,δ,C,hε,hδ,hC,h⟩ := H
  refine ⟨min ε (δ/4), δ/2, C, lt_min hε (by positivity), by positivity, hC, ?_⟩
  intro N hN S hS μ hμ a b c d ha hc hd hda hdc h₁ h₂ ψ hz had hn
  have hs : Monics N S := hS
  have hx : (X^N : R) ∈ S := (hs _).mpr ⟨monic_X_pow _,natDegree_X_pow _⟩
  have ha' : Row N a (a*X^N+b) := ⟨ha,h₁ _ hx⟩
  have hc' : Row N c (c*X^N+d) := ⟨hc,h₂ _ hx⟩
  rw [hs.recenter, normalized_iff]
  exact h.general hε hδ hC hN hμ ha' hc' (by rwa [center_det]) hda hdc ψ ⟨hz,had,hn⟩

end
end PairedLinear

namespace PairedLinear
open Polynomial Finset Chowla02
open scoped Classical

theorem signedSlope {c : R} (hc : c ≠ 0) :
    ∃ (lam : ZMod 3) (D : R), (lam = 1 ∨ lam = -1) ∧ D.Monic ∧ C lam * D = c := by
  rcases monic_or_neg hc with hm|hm
  · exact ⟨1,c,.inl rfl,hm,by simp⟩
  exact ⟨-1,-c,.inr rfl,hm,by simp⟩

theorem core : PrimitiveDecay := by
  obtain ⟨K,δ,hK,hδ,h⟩ := (Chowla02.remaining.mp Chowla02.task02) (1/2)
    (by norm_num) (by norm_num)
  refine ⟨1/100,δ,K,by norm_num,hδ,hK,?_⟩
  intro N hN μ hμ a b c d ha hc hm _ _ hac hd hcop hda hdc ψ hψ
  obtain ⟨l,D,hl,hD,he⟩ := signedSlope hc.1
  have hdc' : D.natDegree=c.natDegree := by rw [← he,natDegree_C_mul (Paired.sign_ne hl)]
  have h₁ : IsCoprime D a := by
    rw [← he] at hac
    exact ((isCoprime_mul_unit_left_right (Paired.sign_unit hl) a D).mp hac).symm
  have h₂ : IsCoprime (D*a) (a*d-c*b) := by
    rw [← he, mul_assoc (C l) D] at hcop
    rw [← he]
    exact (isCoprime_mul_unit_left_left (Paired.sign_unit hl) _ _).mp hcop
  let n := N+D.natDegree+a.natDegree
  have hj : 1 ≤ n := by unfold n;omega
  have hh : D.natDegree+a.natDegree ≤ n := by unfold n;omega
  have hx : n-D.natDegree-a.natDegree=N := by unfold n;omega
  have hy : 19*((D.natDegree:ℝ)+a.natDegree)+6*min (D.natDegree:ℝ) a.natDegree ≤
      (1-1/2)*n := by
    unfold n
    push_cast
    rw [hdc']
    linarith [min_le_left (c.natDegree:ℝ) a.natDegree,Nat.cast_nonneg (α := ℝ) N]
  have hS : ∀ x : R, x ∈ monics N ↔ x.Monic ∧ x.natDegree = n-D.natDegree-a.natDegree := by
    rw [hx]; exact monics_spec N
  have ht (s t : R) (hr : Row N s t) (x : R) (hx : x ∈ monics N) :
      (s*x+(t-s*X^N)).Monic ∧ (s*x+(t-s*X^N)).natDegree = N+s.natDegree := by
    rw [show s*x+(t-s*X^N) = s*(x-X^N)+t by ring]
    exact hr.value (center_mem.mpr ((monics_spec N x).mp hx))
  have hv := h n D.natDegree a.natDegree hj hh hy (monics N) hS μ hμ
    D a (b-a*X^N) (d-c*X^N) (a*d-c*b) l hl hd hD rfl hm rfl h₁ h₂
    (by rw [he];ring) (by
      intro x hxm
      rw [he,show n-D.natDegree=N+a.natDegree by unfold n;omega,
        show n-a.natDegree=N+c.natDegree by unfold n;omega]
      exact ⟨(ht a b ha x hxm).1,(ht a b ha x hxm).2,ht c d hc x hxm⟩)
    ψ hψ.1 hψ.2.1 hψ.2.2
  rw [he,hx,(monics_spec N).recenter,add_sub_cancel,add_sub_cancel] at hv
  apply (normalized_iff N δ K _).mp
  refine hv.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by unfold n;omega)) hδ.le)

theorem uniform : UniformDecay := primitive_to_uniform core

end PairedLinear

namespace Paired
open Polynomial Finset Chowla02 Chowla05
open scoped Classical ComplexConjugate
noncomputable section

variable {n x y N k d e i j r s p u z b L : ℕ} {lam : ZMod 3}
variable {f h a g D M t v : R3} {u₀ w₀ : R3 → ℂ}
variable {δ η K : ℝ}

theorem join_mem (hd : D ∈ box d) (hM : M ∈ box e) (ht : t ∈ basisBox (d+e))
    (hn : d+e+N=n) (hv : v ∈ box N) : D*M*v+t ∈ box n := by
  subst n
  exact box_add (box_mul (box_mul hd hM) hv)
    (((basisBox_mem _ _).mp ht).trans_le (Nat.cast_le.mpr (by omega)))

theorem join_sum (hd : D ∈ box d) (hM : M ∈ box e) (hn : d+e+N=n) (w : R3 → ℂ) :
    ∑ f ∈ box n, w f = ∑ t ∈ basisBox (d+e), ∑ v ∈ box N, w (D*M*v+t) := by
  rw [← sum_product']
  symm
  have h := box_mul hd hM
  have hm := (box_spec.mp h).1
  refine sum_bij (fun i _ => D*M*i.2+i.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ hi => join_mem hd hM (mem_product.mp hi).1 hn (mem_product.mp hi).2
  · rintro ⟨t,v⟩ hi ⟨t',v'⟩ hi' he
    change D*M*v+t=D*M*v'+t' at he
    have ht : t=t' := by
      have hh : D*M ∣ t-t' := ⟨v'-v,by linear_combination he⟩
      by_contra hne
      have ht := (basisBox_mem _ _).mp (mem_product.mp hi).1
      have ht' := (basisBox_mem _ _).mp (mem_product.mp hi').1
      have hr : (t-t').degree < ↑(D*M).natDegree := by
        rw [(box_spec.mp h).2]
        exact (degree_sub_le _ _).trans_lt (max_lt ht ht')
      exact residue_ne (sub_ne_zero.mpr hne) hr (AdjoinRoot.mk_eq_zero.mpr hh)
    subst t'
    exact Prod.ext rfl (mul_left_cancel₀ hm.ne_zero (add_right_cancel he))
  intro f hf
  refine ⟨(f %ₘ (D*M),f /ₘ (D*M)),mem_product.mpr ⟨residue h f,?_⟩,?_⟩
  · simpa only [show n-(d+e)=N by omega] using quotient h hf (by omega)
  exact (add_comm _ _).trans (modByMonic_add_div f (D*M))

def fixedProduct (lam : ZMod 3) (h D M f : R3) : ℂ :=
  if D ∣ f ∧ M ∣ shift lam h f then
    mob (f /ₘ D) * (mob (shift lam h f /ₘ M) : ℂ) else 0

theorem join_test (D M t v h : R3) (lam : ZMod 3) :
    (D ∣ D*M*v+t ∧ M ∣ shift lam h (D*M*v+t)) ↔
      D ∣ t ∧ M ∣ shift lam h t := by
  rw [dvd_add_right ((dvd_mul_right D M).mul_right v),shift,mul_add,add_assoc,
    dvd_add_right (((dvd_mul_left M D).mul_right v).mul_left (C lam))]
  rfl

theorem join_eval (hD : D.Monic) (hM : M.Monic)
    (h₁ : D ∣ t) (h₂ : M ∣ shift lam h t) (v : R3) :
    (D*M*v+t) /ₘ D = M*v+t /ₘ D ∧
      shift lam h (D*M*v+t) /ₘ M = C lam*D*v+shift lam h t /ₘ M := by
  have he : D*M*v+t=D*(M*v+t /ₘ D) := by rw [mul_add,mul_quot hD h₁,mul_assoc]
  have he' : shift lam h (D*M*v+t)=M*(C lam*D*v+shift lam h t /ₘ M) := by
    rw [mul_add,mul_quot hM h₂]
    unfold shift; ring
  constructor
  · rw [he,mul_divByMonic_cancel_left _ hD]
  rw [he',mul_divByMonic_cancel_left _ hM]

def ShortPair (n p : ℕ) :=
  ∀ N : ℕ, N ≤ n → n ≤ N+6*p → ∀ a b c d : R3,
    a ≠ 0 → c ≠ 0 → a*d-c*b ≠ 0 → a.natDegree ≤ 3*p → c.natDegree ≤ 3*p →
    (∀ v ∈ box N, a*v+b ∈ box (N+a.natDegree)) →
    (∀ v ∈ box N, c*v+d ∈ box (N+c.natDegree)) →
    ‖∑ v ∈ box N, mob (a*v+b) * (mob (c*v+d) : ℂ)‖ ≤ 3^n/3^(25*p)

theorem pair_threshold : ∃ s₀ n₀, ∀ n p : ℕ, n₀ ≤ n → s₀*p ≤ n → 1 ≤ p →
    n+1 ≤ 3^p → ShortPair n p := by
  obtain ⟨η,δ,K,hη,hδ,hK,h⟩ := PairedLinear.uniform
  obtain ⟨s,hs⟩ := exists_nat_gt (3/η+26/δ)
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt K
  refine ⟨s+7,n₀,?_⟩
  intro n p hn hp hp' hpow N hN hN' a b c d ha hc had hda hdc h₁ h₂
  have hsN : s*p ≤ N := by rw [add_mul] at hp;omega
  have hN₀ : 1 ≤ N := by rw [add_mul] at hp;omega
  have hx : 3*(p:ℝ) ≤ η*N := by
    have hy := (div_lt_iff₀ hη).mp (show 3/η < (s:ℝ) by linarith [show (0:ℝ) < 26/δ by positivity])
    have hb : (s:ℝ)*p ≤ N := by exact_mod_cast hsN
    nlinarith [mul_le_mul_of_nonneg_right hy.le (Nat.cast_nonneg (α := ℝ) p)]
  have hz : 26*(p:ℝ) ≤ δ*N := by
    have hy := (div_lt_iff₀ hδ).mp (show 26/δ < (s:ℝ) by linarith [show (0:ℝ) < 3/η by positivity])
    have hb : (s:ℝ)*p ≤ N := by exact_mod_cast hsN
    nlinarith [mul_le_mul_of_nonneg_right hy.le (Nat.cast_nonneg (α := ℝ) p)]
  have he := h N hN₀ _ (countMonicBox_mem _) mob mob_ok a b c d ha hc had
    (le_trans (by exact_mod_cast hda) hx) (le_trans (by exact_mod_cast hdc) hx)
    (fun _ hv => box_spec.mp (h₁ _ hv)) (fun _ hv => box_spec.mp (h₂ _ hv))
    (fun _ => 1) rfl (fun _ _ => (one_mul _).symm) (fun _ => norm_one)
  simp only [one_mul,norm_mul,norm_inv,norm_pow,Complex.norm_ofNat,
    inv_mul_le_iff₀ (by positivity : 0 < (3:ℝ)^N)] at he
  have hK' : K ≤ 3^p := hn₀.le.trans (by exact_mod_cast (show n₀ ≤ 3^p by omega))
  have hv : (3:ℝ)^(-(δ*N)) ≤ ((3:ℝ)^(26*p))⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hz)
  refine he.trans ((mul_le_mul (pow_le_pow_right₀ (by norm_num) hN)
    (mul_le_mul hK' hv (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_)
  rw [show 26*p=p+25*p by omega,pow_add]
  field_simp

theorem stripe (T : ShortPair n p) (H : Shifted n lam h)
    (hd : D ∈ box d) (hm : M ∈ box e) (ht : t ∈ basisBox (d+e))
    (hn : d+e+N=n) (hd' : d ≤ 3*p) (he' : e ≤ 3*p) :
    ‖∑ v ∈ box N, fixedProduct lam h D M (D*M*v+t)‖ ≤ 3^n/3^(25*p) := by
  simp only [fixedProduct,join_test]
  by_cases hh : D ∣ t ∧ M ∣ shift lam h t
  · simp only [hh]
    obtain ⟨hD,hx⟩ := box_spec.mp hd
    obtain ⟨hM,hy⟩ := box_spec.mp hm
    have he := join_eval hD hM hh.1 hh.2
    simp only [(he _).1,(he _).2]
    have ht' : M*(shift lam h t /ₘ M) - C lam*D*(t /ₘ D) ≠ 0 := by
      rw [mul_quot hM hh.2,mul_assoc,mul_quot hD hh.1,shift,add_sub_cancel_left]
      exact H.2.1
    refine T N (by omega) (by omega) _ _ _ _ hM.ne_zero
      (mul_ne_zero (C_ne_zero.mpr (sign_ne H.1)) hD.ne_zero) ht' (by omega)
      (by rw [natDegree_C_mul (sign_ne H.1),hx];exact hd') ?_ ?_
    · intro v hv
      rw [← (he v).1,hy,show N+e=n-d by omega]
      exact div_box (join_mem hd hm ht hn hv) hd ((join_test _ _ _ _ _ _).mpr hh).1
    intro v hv
    rw [← (he v).2,natDegree_C_mul (sign_ne H.1),hx,show N+d=n-e by omega]
    exact div_box (H.2.2 _ (join_mem hd hm ht hn hv)) hm ((join_test _ _ _ _ _ _).mpr hh).2
  simp only [ite_eq_right hh,sum_const_zero,norm_zero]
  positivity

theorem fixed_bound (T : ShortPair n p) (H : Shifted n lam h)
    (hd : D ∈ box d) (hm : M ∈ box e) (hn : d+e ≤ n) (hd' : d ≤ 3*p) (he' : e ≤ 3*p) :
    ‖∑ f ∈ box n, fixedProduct lam h D M f‖ ≤ 3^(d+e)*(3^n/3^(25*p)) := by
  rw [join_sum hd hm (Nat.add_sub_of_le hn)]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun _ ht =>
    stripe T H hd hm ht (Nat.add_sub_of_le hn) hd' he')).trans_eq ?_)
  rw [nsmul_eq_mul,basisBox_card]
  push_cast
  rfl

theorem open_pair (H : Shifted n lam h) (d e : ℕ) (a b : R3 → ℂ) :
    corr n lam h (gamma mob d a) (gamma mob e b) =
      ∑ D ∈ box d, ∑ M ∈ box e, a D*b M*∑ f ∈ box n, fixedProduct lam h D M f := by
  have h₁ (f : R3) (hf : f ∈ box n) : gamma mob d a f * gamma mob e b (shift lam h f) =
      ∑ D ∈ box d, ∑ M ∈ box e, a D*b M * fixedProduct lam h D M f := by
    rw [gamma_slice (box_spec.mp hf).1,gamma_slice (box_spec.mp (H.2.2 _ hf)).1,slice,slice,sum_mul]
    refine sum_congr rfl fun D _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun M _ => ?_
    by_cases hd : D ∣ f <;> by_cases hm : M ∣ shift lam h f <;> simp [fixedProduct,hd,hm]; ring
  rw [corr,sum_congr rfl h₁,sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

theorem tau_count (hf : f ∈ box n) : tau f ≤ 3^(n+1) := by
  have hd : divs f ⊆ basisBox (n+1) := by
    intro D hd
    obtain ⟨hm,hx⟩ := box_spec.mp hf
    have hi := natDegree_le_of_dvd ((divs_mem hm).mp hd).2 hm.ne_zero
    exact (basisBox_mem _ _).mpr (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega)))
  unfold tau
  exact_mod_cast (card_le_card hd).trans_eq (basisBox_card _)

theorem pair_save (T : ShortPair n p) (H : Shifted n lam h) (hp : 1 ≤ p)
    (hpow : (n+1)^L ≤ 3^p) (hn : d+e ≤ n) (hd : d ≤ 3*p) (he : e ≤ 3*p)
    (ha : mild d u₀) (hb : mild e w₀) :
    saving n L (corr n lam h (gamma mob d u₀) (gamma mob e w₀)) := by
  let B := (3:ℝ)^(d+1)*3^(e+1)*(3^(d+e)*(3^n/3^(25*p)))
  have hu (D : R3) (hD : D ∈ box d) (M : R3) (hM : M ∈ box e) :
      ‖u₀ D*w₀ M*∑ f ∈ box n, fixedProduct lam h D M f‖ ≤ B := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul ((ha _ hD).trans (tau_count hD)) ((hb _ hM).trans (tau_count hM))
      (norm_nonneg _) (by positivity)) (fixed_bound T H hD hM hn hd he) (norm_nonneg _) (by positivity)
  have hv : ‖corr n lam h (gamma mob d u₀) (gamma mob e w₀)‖ ≤ 3^d*(3^e*B) := by
    rw [open_pair H]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (3^e*B) ?_).trans_eq ?_)
    · intro D hD
      exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (hu D hD)).trans_eq
        (by rw [nsmul_eq_mul,box_real]))
    rw [nsmul_eq_mul,box_real]
  have ht : tax n L ≤ 3^p := by unfold tax;exact_mod_cast hpow
  refine (mul_le_mul hv ht (tax_pos _ _).le (by unfold B;positivity)).trans ?_
  unfold B
  simp only [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<3^(25*p))]
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def opposite (lam : ZMod 3) (h : R3) := -(C lam*h)

theorem opposite_eq (hl : lam = 1 ∨ lam = -1) (h f : R3) :
    shift lam (opposite lam h) (shift lam h f) = f := by
  rw [shift,shift,opposite,mul_add,sign_mul hl,add_neg_cancel_right]

theorem Shifted.flip (H : Shifted n lam h) : Shifted n lam (opposite lam h) := by
  refine ⟨H.1,neg_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr (sign_ne H.1)) H.2.1),?_⟩
  intro f hf
  obtain ⟨g,hg,rfl⟩ := mem_image.mp (show f ∈ (box n).image (shift lam h) by rwa [H.perm])
  rwa [opposite_eq H.1]

theorem corr_flip (H : Shifted n lam h) (a b : R3 → ℂ) :
    corr n lam h a b = corr n lam (opposite lam h) b a := by
  rw [corr,corr,← H.reindex (fun f => b f * a (shift lam (opposite lam h) f))]
  exact sum_congr rfl fun f _ => by rw [opposite_eq H.1,mul_comm]

theorem corr_congr (H : Shifted n lam h) {a b a' b' : R3 → ℂ}
    (ha : ∀ f ∈ box n, a f = a' f) (hb : ∀ f ∈ box n, b f = b' f) :
    corr n lam h a b = corr n lam h a' b' :=
  sum_congr rfl fun f hf => congrArg₂ (· * ·) (ha f hf) (hb _ (H.2.2 _ hf))

theorem corr_sum_left {α : Type*} (I : Finset α) (a : α → R3 → ℂ) (b : R3 → ℂ) :
    corr n lam h (fun f => ∑ i ∈ I, a i f) b = ∑ i ∈ I, corr n lam h (a i) b := by
  simp only [corr,sum_mul]
  rw [sum_comm]

theorem corr_sum_right {α : Type*} (I : Finset α) (a : R3 → ℂ) (b : α → R3 → ℂ) :
    corr n lam h a (fun f => ∑ i ∈ I, b i f) = ∑ i ∈ I, corr n lam h a (b i) := by
  simp only [corr,mul_sum]
  rw [sum_comm]

theorem carry_mild (ha : light i u₀) (e : ℕ) : mild (i+2*e) (carry i e u₀) :=
  fun _ hf => carry_bound (box_spec.mp hf).1 ha e

theorem signed_error (ha : light i u₀) (hf : f.Monic) (hp : p ≤ n) :
    ‖signedDiv i u₀ f - approx i p u₀ f‖ ≤ tax n 1*tau f^2 := by
  have ht : tau f ≤ tau f^2 := by
    simpa using pow_le_pow_right₀ (one_le_tau hf) (by decide : 1 ≤ 2)
  refine (norm_sub_le _ _).trans ((add_le_add ((signed_bound hf ha).trans ht)
    (approx_bound hf ha p)).trans ?_)
  rw [tax,pow_one,add_mul,one_mul,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (sq_nonneg _)) le_rfl

theorem signed_transfer {v : R3 → ℂ} (H : Shifted n lam h) (hn : 1 ≤ n) (hp : p ≤ n)
    (hv : ∀ f ∈ box n, ‖v f‖ ≤ tax n 1*tau f^2)
    (hw : rare n (loss 2 (L+1)) (wild p)) (ha : light i u₀)
    (hs : saving n (L+1) (corr n lam h v (approx i p u₀))) :
    saving n L (corr n lam h v (signedDiv i u₀)) := by
  have he : saving n (L+1) (corr n lam h v (signedDiv i u₀) - corr n lam h v (approx i p u₀)) := by
    rw [corr,corr,← sum_sub_distrib]
    refine save_rare H hn (hw.pull H) _ ?_ ?_
    · exact fun f hf hclean => by rw [signed_eq (box_spec.mp (H.2.2 _ hf)).1 hclean,sub_self]
    intro f hf
    rw [← mul_sub,norm_mul]
    refine (mul_le_mul (hv _ hf) (signed_error ha (box_spec.mp (H.2.2 _ hf)).1 hp)
      (norm_nonneg _) (mul_nonneg (tax_pos _ _).le (sq_nonneg _))).trans_eq ?_
    rw [major,show 2=1+1 from rfl,tax_add]
    ring
  simpa only [sub_add_cancel] using he.add hs hn

theorem mild_limit (ha : mild n u₀) (f : R3) (hf : f ∈ box n) :
    ‖u₀ f‖ ≤ tax n 1*tau f^2 := by
  refine (ha _ hf).trans (le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) (tax_one _ _)))
  simpa using pow_le_pow_right₀ (one_le_tau (box_spec.mp hf).1) (by decide : 1 ≤ 2)

theorem small_signed (T : ShortPair n p) (H : Shifted n lam h) (hp : 1 ≤ p)
    (hpow : (n+1)^(L+4) ≤ 3^p) (hn : 6*p ≤ n)
    (hw : rare n (loss 2 (L+2)) (wild p)) (hi : i ≤ p) (hj : j ≤ p)
    (ha : light i u₀) (hb : light j w₀) :
    saving n L (corr n lam h (signedDiv i u₀) (signedDiv j w₀)) := by
  have hv : mild n (signedDiv i u₀) := fun _ hf => signed_bound (box_spec.mp hf).1 ha
  refine signed_transfer H (by omega) (by omega) (mild_limit hv)
    (hw.weaken (by unfold loss;omega)) hb ?_
  rw [corr_flip H]
  refine signed_transfer H.flip (by omega) (by omega) ?_ hw ha ?_
  · exact fun f hf => (approx_bound (box_spec.mp hf).1 hb p).trans
      (mul_le_mul_of_nonneg_right (by rw [tax,pow_one];exact_mod_cast (by omega : p ≤ n+1))
        (sq_nonneg _))
  unfold approx
  rw [corr_sum_left]
  refine save_sum (by rw [card_range];omega) fun d hd => ?_
  rw [corr_sum_right]
  refine save_sum (by rw [card_range];omega) fun e he => ?_
  have := mem_range.mp hd
  have := mem_range.mp he
  exact pair_save T H.flip hp hpow (by omega) (by omega) (by omega)
    (carry_mild hb d) (carry_mild ha e)

theorem Settings.power3 {a : ℕ} (S : Settings n a b p L) (j : ℕ)
    (hj : j ≤ 1+loss 3 (L+7)) : (n+1)^j ≤ 3^p :=
  (Nat.pow_le_pow_right (by omega) hj).trans (S.power.trans
    ((Nat.pow_le_pow_left (by decide) _).trans (Nat.pow_le_pow_right (by decide) (Nat.sqrt_le_self _))))

theorem Settings.tail {a : ℕ} (S : Settings n a b p L) (j : ℕ)
    (hj : j ≤ loss 3 (L+7)) : rare n j (wild p) :=
  rare_wild (by have := S.hb;omega) (S.power3 _ (by omega))

theorem C_tiny {a : ℕ} (S : Settings n a b p L) (T : ShortPair n p)
    (H : Shifted n lam h) (hi : i ≤ p) (hy : y ≤ p) (hg : light y w₀) :
    saving n (L+3) (corr n lam h (baseTerm i p.sqrt parity) (signedDiv y w₀)) :=
  small_signed T H S.hp (S.power3 _ (by unfold loss;omega)) (by have := S.hb;omega)
    (S.tail _ (by unfold loss;omega)) hi hy (fun _ _ => tiny_norm _ _) hg

def pieceWeight (n x j : ℕ) (h : R3) (g : R3 → ℂ) :=
  ∃ (a b : R3 → ℂ) (i l : R3 → ℕ), light x a ∧ light j b ∧
    (∀ D ∈ box x, a D ≠ 0 → IsCoprime D h) ∧
    (∀ D ∈ box x, i D ≤ 3^(n+1)) ∧ (∀ T ∈ box j, l T ≤ 3^(n+1)) ∧
    ∀ E ∈ box (x+j), g E = slice x (fun D T => if i D ≤ l T then a D*b T else 0) E

def ordered (n p y : ℕ) (h : R3) (g : R3 → ℂ) :=
  ∃ (S : Finset (ℕ×ℕ)) (w : ℕ×ℕ → R3 → ℂ), S.card ≤ (n+1)^2 ∧
    (∀ i ∈ S, p ≤ i.1 ∧ 8*i.1 ≤ n ∧ i.1 ≤ y ∧ pieceWeight n i.1 (y-i.1) h (w i)) ∧
    ∀ E ∈ box y, g E = ∑ i ∈ S, w i E

def machine (n p L : ℕ) :=
  ∀ x z, p ≤ x → 8*x ≤ n → z ≤ 3*p → SingleBound n x z 1 L

theorem machine_large (s L : ℕ) : ∃ N, ∀ n p, N ≤ n → n ≤ s*p → 200*p ≤ n →
    machine n p L := by
  obtain ⟨N,Y,h⟩ := short_row (1/100) (by norm_num) (by norm_num) 1 L
  obtain ⟨N',h'⟩ := sqrt_power s Y
  refine ⟨N+N',?_⟩
  intro n p hn hs hp x z hx hx' hz
  apply h n x z (by omega)
  · exact (h' n p (by omega) hs).trans ((Nat.pow_le_pow_left (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) ((Nat.sqrt_le_self p).trans hx)))
  have h₁ : 100*(7*x+6*z) ≤ 99*n := by omega
  linarith [show 100*(7*(x:ℝ)+6*z) ≤ 99*n by exact_mod_cast h₁]

theorem short_source (H : Shifted n lam h) (T : SingleBound n x z 1 L)
    (hx : x ≤ n) (hu : light x u₀) (hcop : ∀ D ∈ box x, u₀ D ≠ 0 → IsCoprime D h)
    (hv : mild (n-x) w₀) {g : R3 → ℂ} (hg : mild z g) :
    saving n L (corr n lam h (source x u₀ w₀) (gamma mob z g)) := by
  have he := T lam h mob u₀ w₀ g (fun _ => 1) H.1 H.2.1 H.2.2 mob_ok
    ⟨rfl,fun _ _ => by simp,fun _ => norm_one⟩ hcop (hu.mild.rated _) (hv.rated _) (hg.rated _)
  rw [corr,source_sum hx _ _ (fun f => gamma mob z g (shift lam h f)),← save_aux]
  simp only [singleSum,mul_one] at he
  simpa only [tax,box,shift,mul_assoc,mul_left_comm,mul_comm] using he

def remnant (lam : ZMod 3) (h : R3) (N : ℕ) (v : R3 → ℂ) (E : R3) :=
  ∑ Z ∈ box N, parity (E*Z) * v (shift lam h (E*Z))

theorem signed_sum (hy : y ≤ n) (a v : R3 → ℂ) :
    corr n lam h (signedDiv y a) v =
    ∑ E ∈ box y, a E * remnant lam h (n-y) v E := by
  unfold corr
  trans ∑ f ∈ box n, divisor y a f * (parity f * v (shift lam h f))
  · exact sum_congr rfl fun _ _ => by rw [signedDiv];ring
  unfold divisor
  rw [sum_slice_mul hy]
  simp only [remnant,mul_sum]

theorem opened (hx : x+j ≤ n) (w : R3 → R3 → ℂ) (v : R3 → ℂ) :
    corr n lam h (signedDiv (x+j) (slice x w)) v =
      ∑ D ∈ box x, ∑ M ∈ box j, w D M * remnant lam h (n-(x+j)) v (D*M) := by
  rw [signed_sum hx,sum_slice_mul (Nat.le_add_right x j),Nat.add_sub_cancel_left]

theorem merge_signed (hf : f.Monic) (x j : ℕ) (a b : R3 → ℂ) :
    signedDiv (x+j) (merge x a b) f =
      source x (fun D => a D*parity D) (signedDiv j b) f := by
  have he : divisor (x+j) (merge x a b) f =
      slice x (fun D M => a D * divisor j b M) f := by
    unfold divisor merge
    rw [← split_slice x j (fun D M _ => a D*b M)]
    refine slice_congr hf fun D _ M _ _ => ?_
    simp only [slice,mul_sum,mul_ite,mul_zero]
  rw [signedDiv,he,slice_eq hf,mul_sum,source,slice_eq hf]
  refine sum_congr rfl fun D hd => ?_
  obtain ⟨hm,he⟩ := (divs_mem hf).mp (mem_filter.mp hd).1
  have hh := parity_mul hm (div_monic hf hm he)
  rw [mul_quot hm he] at hh
  rw [hh,signedDiv];ring

theorem source_reversed (H : Shifted n lam h) (T : SingleBound n x z 1 L)
    (hx : x+j ≤ n) (hu : light x u₀) (hcop : ∀ D ∈ box x, u₀ D ≠ 0 → IsCoprime D h)
    (hv : light j w₀) {g : R3 → ℂ} (hg : mild z g) :
    saving n L (corr n lam h (signedDiv (x+j) (merge x u₀ w₀)) (gamma mob z g)) := by
  rw [corr_congr H (fun _ hf => merge_signed (box_spec.mp hf).1 x j u₀ w₀) (fun _ _ => rfl)]
  refine short_source H T (by omega) ?_ ?_ (fun _ hf => signed_bound (box_spec.mp hf).1 hv) hg
  · intro D hd
    rw [norm_mul,parity_norm,mul_one];exact hu D hd
  intro D hd hne
  exact hcop D hd (left_ne_zero_of_mul hne)

theorem piece_reversed (H : Shifted n lam h) (hn : 1 ≤ n) (T : SingleBound n x z 1 (L+3))
    (hx : x+j ≤ n) (hu : pieceWeight n x j h u₀) {g : R3 → ℂ} (hg : mild z g) :
    saving n L (corr n lam h (signedDiv (x+j) u₀) (gamma mob z g)) := by
  obtain ⟨a,b,i,l,ha,hb,hc,hi,hl,hu⟩ := hu
  let w := fun D M => a D*b M*remnant lam h (n-(x+j)) (gamma mob z g) (D*M)
  have hw (u v : R3 → ℂ) (hu : ∀ D, ‖u D‖ ≤ 1) (hv : ∀ M, ‖v M‖ ≤ 1) :
      saving n (L+3) (∑ D ∈ box x, ∑ M ∈ box j, u D*v M*w D M) := by
    have ha' : light x (fun D => u D*a D) := by
      intro D hd
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans (ha _ hd)
    have hb' : light j (fun M => v M*b M) := by
      intro M hm
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv _)).trans (hb _ hm)
    have ht := source_reversed H T hx ha' (fun D hd hne =>
      hc D hd (right_ne_zero_of_mul hne)) hb' hg
    unfold merge at ht
    rw [opened hx] at ht
    refine Eq.mpr (congrArg (saving _ _) ?_) ht
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    unfold w;ring
  have he := factor_compare hn hw i l hi hl
  rw [signed_sum hx,sum_congr rfl (fun D hd => congrArg (· * remnant lam h (n-(x+j))
    (gamma mob z g) D) (hu D hd)),sum_slice_mul (Nat.le_add_right x j),Nat.add_sub_cancel_left]
  simpa only [ite_mul,zero_mul,w] using he

theorem save_sum_poly {α : Type*} {I : Finset α} {a : α → ℂ} (hI : I.card ≤ (n+1)^k)
    (hs : ∀ i ∈ I, saving n (L+k) (a i)) : saving n L (∑ i ∈ I, a i) := by
  apply le_of_mul_le_mul_right _ (tax_pos n k)
  rw [mul_assoc,← tax_add]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (tax_pos _ _).le).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ ((3:ℝ)^n) hs).trans ?_
  rw [nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by unfold tax;exact_mod_cast hI) (by positivity)

theorem ordered_rev (H : Shifted n lam h) (hn : 1 ≤ n) (T : machine n p (L+5))
    (hy : y ≤ n) (hu : ordered n p y h u₀) (hz : z ≤ 3*p)
    {g : R3 → ℂ} (hg : mild z g) :
    saving n L (corr n lam h (signedDiv y u₀) (gamma mob z g)) := by
  obtain ⟨S,w,hs,hw,hu⟩ := hu
  have he : corr n lam h (signedDiv y u₀) (gamma mob z g) =
      ∑ i ∈ S, corr n lam h (signedDiv y (w i)) (gamma mob z g) := by
    simp only [signed_sum hy]
    rw [sum_comm (s := S)]
    exact sum_congr rfl fun D hd => by rw [hu D hd,sum_mul]
  rw [he]
  refine save_sum_poly hs fun i hi => ?_
  obtain ⟨hp,hx,hi',ht⟩ := hw i hi
  have h' := piece_reversed (L := L+2) H hn (T _ _ hp hx hz) (by omega : i.1+(y-i.1) ≤ n) ht hg
  rwa [Nat.add_sub_of_le hi'] at h'

theorem ordered.flip (hu : ordered n p y h u₀) (hl : lam=1 ∨ lam= -1) :
    ordered n p y (opposite lam h) u₀ := by
  obtain ⟨S,w,hs,hw,hg⟩ := hu
  refine ⟨S,w,hs,?_,hg⟩
  intro i hi
  obtain ⟨hp,hi',hy,a,b,j,l,ha,hb,hc,hj,hl',he⟩ := hw _ hi
  exact ⟨hp,hi',hy,a,b,j,l,ha,hb,fun D hd hn =>
    ((isCoprime_mul_unit_left_right (sign_unit hl) _ _).mpr (hc D hd hn)).neg_right,hj,hl',he⟩

structure SignedSetup (n a b p L : ℕ) : Prop extends Settings n a b p L where
  short : ShortPair n p
  mid : machine n p (L+10)

theorem signed_threshold (L : ℕ) : ∃ s₀ : ℕ, ∀ s : ℕ, ∃ N : ℕ,
    ∀ n a b p : ℕ, N ≤ n → s₀*p ≤ n → n ≤ s*p →
      19*a+200*p ≤ 3*n → 6*b+200*p ≤ n → p ≤ a → SignedSetup n a b p L := by
  obtain ⟨s₀,n₀,hT⟩ := pair_threshold
  refine ⟨s₀,fun s => ?_⟩
  obtain ⟨N,hN⟩ := settings s L
  obtain ⟨M,hM⟩ := machine_large s (L+10)
  refine ⟨n₀+N+M,?_⟩
  intro n a b p hn hp hs ha hb hpa
  have S := hN n a b p (by omega) hs ha hb hpa
  exact ⟨S,hT n p (by omega) hp S.hp (by simpa using S.power3 1 (by omega)),
    hM n p (by omega) hs (by omega)⟩

variable {a₁ : ℕ}

theorem SignedSetup.base_sign (S : SignedSetup n a₁ b p L) (H : Shifted n lam h)
    (hi : i ≤ p) (hy : y ≤ b) (hg : light y w₀)
    (ho : p < y → ordered n p y h w₀) :
    saving n (L+3) (corr n lam h (baseTerm i p.sqrt parity) (signedDiv y w₀)) := by
  by_cases h₀ : y ≤ p
  · exact C_tiny S.toSettings S.short H hi h₀ hg
  have hb := S.hb
  rw [corr_flip H]
  change saving n (L+3) (corr n lam (opposite lam h) (signedDiv y w₀) (signedDiv i (tiny p.sqrt)))
  refine signed_transfer H.flip S.hn (by omega : p ≤ n)
    (mild_limit (fun _ hf => signed_bound (box_spec.mp hf).1 hg))
    (S.toSettings.tail _ (by unfold loss;omega)) (fun _ _ => tiny_norm _ _) ?_
  unfold approx
  rw [corr_sum_right]
  refine save_sum (by rw [card_range];omega) fun e he => ?_
  have := mem_range.mp he
  exact ordered_rev (L := L+5) H.flip S.hn S.mid (by omega)
    ((ho (lt_of_not_ge h₀)).flip H.1) (by omega)
    (carry_mild (show light i (tiny p.sqrt) from fun _ _ => tiny_norm _ _) e)

theorem SignedSetup.parity (S : SignedSetup n a₁ b p L) (H : Shifted n lam h)
    (hy : y ≤ b) (hg : light y w₀) (hfact : factorable b y w₀)
    (ho : p < y → ordered n p y h w₀) :
    saving n L (corr n lam h (sift a₁ Paired.parity) (signedDiv y w₀)) :=
  S.toSettings.complete H hy (parity_peels _ _) hg hfact (fun _ hi => S.base_sign H hi hy hg ho)

theorem SignedSetup.divisor (S : SignedSetup n a₁ b p L) (H : Shifted n lam h)
    (hy : y ≤ b) (hg : light y w₀) (hfact : factorable b y w₀)
    (ha : roughWeight a₁ d u₀)
    (hbase : ∀ i ≤ p, ∀ v, mild (i+d) v →
      saving n (L+3) (corr n lam h (Paired.divisor (i+d) v) (signedDiv y w₀))) :
    saving n L (corr n lam h (sift a₁ (Paired.divisor d u₀)) (signedDiv y w₀)) := by
  apply S.toSettings.complete H hy (divisor_peels n ha) hg hfact
  intro i hi
  rw [corr_congr H (fun _ hf => base_divisor ha S.hr i (box_spec.mp hf).1) (fun _ _ => rfl)]
  exact hbase i hi _ (merge_bound (fun _ _ => tiny_norm _ _) ha.1)
