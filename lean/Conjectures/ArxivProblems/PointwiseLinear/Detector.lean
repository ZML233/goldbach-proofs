import Conjectures.ArxivProblems.PointwiseLinear.LawTools
import Conjectures.ArxivProblems.PointwiseLinear.Hull
import Conjectures.ArxivProblems.PointwiseLinear.ToAtom
import Conjectures.ArxivProblems.PointwiseLinear.Crop

noncomputable section
open Filter
open scoped Classical
namespace Multi

/- The number of shifts used by the dual tests obeys d(n+1)=2d(n)+1.
This permits a two-copy construction followed by the uniformization
of one direction at a time. -/
namespace Detection

variable {p : ℕ} [Fact p.Prime]

def cor {n : ℕ} (f : ZMod p → ℝ) (g : Fin n → ZMod p → ℝ)
    (s : Fin n → ZMod p) (u : ZMod p) : ℝ :=
  (U p).expect fun x => f x * ∏ j, g j (x+s j*u)

def Found (n : ℕ) (f : ZMod p → ℝ) (R δ : ℝ) : Prop :=
  ∃ B : Fin n → Box p, (∀ i, (B i).cost R) ∧
    ∃ b : Test p n, δ ≤ (U p).expect (fun x => f x * b.eval B x)

def Strong (n C : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R δ : ℝ), 2 ≤ R → 1/R ≤ δ → δ ≤ 1 →
    ∀ (A : Finset (ZMod p)) (ha : A.Nonempty), Real.exp (-R) * p ≤ (A.card : ℝ) →
    ∀ s : Fin n → ZMod p, (∀ i, s i ≠ 0) →
    ∀ (f : ZMod p → ℝ) (g : Fin n → ZMod p → ℝ), UnitFn f → (∀ i, UnitFn (g i)) →
      δ ≤ (Law.uniform A ha).expect (cor f g s) → Found (dirs n) f (R^C) ((δ/2)^C)

def rate (C : ℕ) (δ : ℝ) : ℝ := δ^2/8 * ((δ^2/2)/2)^C
def scalePow (C : ℕ) := 100*C+8100
def nextPow (C H : ℕ) := scalePow C*(H+3)*900 + (4*C+9)*H

def twin (f : ZMod p → ℝ) (w x : ZMod p) : ℝ := f x * f (x+w)

def paired (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ)
    (B V : Box p) (c : ZMod p) : ℝ :=
  V.ν.expect fun v => B.ν.expect fun u => (U p).expect fun x =>
    twin f (v-c) x * e u x * e (u+(v-c)) (x+(v-c))

def Uniformize (m H : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R ρ : ℝ), 2 ≤ R → 1/R ≤ ρ → ρ ≤ 1 →
    ∀ (V : Law (ZMod p)) (F : ZMod p → ZMod p → ℝ), (∀ θ, UnitFn (F θ)) →
    ∀ (I : Type) [Fintype I] (P : Law I) (K : Fin m → I → Box p),
    (∀ q i, (K q i).cost R) → ∀ t : ZMod p → Fin m → I → I,
    (∀ θ ∈ V.support, ∀ q, (P.map (t θ q)).Close P (1/R^H)) →
    ∀ b : ZMod p → I → Test p m,
    ρ ≤ V.expect (fun θ => P.expect fun i => (U p).expect fun x =>
      F θ x * (b θ i).eval (fun q => K q (t θ q i)) x) →
    ∃ B : Fin m → Box p, (∀ q, (B q).cost (R^H)) ∧
    ∃ b' : ZMod p → Test p m, (ρ/2)^H ≤
      V.expect (fun θ => (U p).expect fun x => F θ x * (b' θ).eval B x)

end Detection

namespace Detection
variable {p : ℕ} [Fact p.Prime]
private lemma rate_estimate (C : ℕ) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    0 < rate C δ ∧ rate C δ ≤ 1 ∧
    (δ/2)^(4*C+9) ≤ (rate C δ ^ 2/4)/2 := by
  have hhalf : δ/2 ≤ 1 := by linarith
  have htwo : δ^2 ≤ 1 := pow_le_one₀ hδ.le h1
  have he : (δ/2)^(2*C+3) ≤ rate C δ := by
    rw [pow_add, pow_mul, rate, show (δ/2)^2 = δ^2/2/2 by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg δ)]) (by positivity)
  have hp : 0 < rate C δ := by unfold rate; positivity
  have hu : rate C δ ≤ 1 := by
    unfold rate
    refine (mul_le_of_le_one_right (by positivity) ?_).trans (by linarith)
    exact pow_le_one₀ (by positivity) (by linarith)
  refine ⟨hp, hu, ?_⟩
  calc
    _ = ((δ/2)^(2*C+3))^2 * (δ/2)^3 := by
      rw [← pow_mul, ← pow_add, show (2*C+3)*2+3=4*C+9 by omega]
    _ ≤ rate C δ ^ 2 * ((1:ℝ)/2)^3 := by gcongr
    _ = _ := by ring

private lemma rate_scale (C : ℕ) {R δ : ℝ}
    (hR : 2 ≤ R) (hδ : 1/R ≤ δ) (h1 : δ ≤ 1) :
    1 / R^(scalePow C) ≤ rate C δ ^ 2 / 4 := by
  have hr : 0 < R := by linarith
  have hδp : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hb : 1 / R^2 ≤ δ/2 := by
    calc
      _ ≤ (1/R)/2 := by field_simp; linarith
      _ ≤ _ := by gcongr
  calc
    _ ≤ 1 / R^(2*(4*C+9)) := by
      gcongr
      · linarith
      · unfold scalePow; omega
    _ = (1/R^2)^(4*C+9) := by rw [div_pow, one_pow, ← pow_mul]
    _ ≤ (δ/2)^(4*C+9) := pow_le_pow_left₀ (by positivity) hb _
    _ ≤ _ := (rate_estimate C hδp h1).2.2.trans (by linarith [sq_nonneg (rate C δ)])

private lemma widen_scale {Q ρ : ℝ} (hQ : 2 ≤ Q)
    (hρ : 1/Q ≤ ρ^2/4) (H : ℕ) (hH : 1 ≤ H) :
    2/Q^(H+3) ≤ 1/Q^H ∧ 16/Q^(H+3) ≤ ρ^2 := by
  have hq : 0 < Q := by linarith
  have h1 : 1 ≤ Q := by linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (hQ.trans (le_self_pow₀ h1 (by decide))) (by positivity)
  · have hq4 : 4 * Q ≤ Q^(H+3) := by
      calc
        _ ≤ Q^2 * Q := by gcongr; nlinarith
        _ = Q^3 := by ring
        _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
    calc
      _ ≤ 16/(4*Q) := by gcongr
      _ = 4*(1/Q) := by ring
      _ ≤ _ := by linarith

theorem step_bounds (C H : ℕ) (hC : 1 ≤ C) (hH : 1 ≤ H)
    {R δ : ℝ} (hR : 2 ≤ R) (hδ : 1/R ≤ δ) (h1 : δ ≤ 1) :
    let Q := R^(scalePow C)
    let W := Q^(H+3)
    let ρ := rate C δ
    let σ := ρ^2/4
    2 ≤ Q ∧ 2 ≤ W ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 1/Q ≤ σ ∧ σ ≤ 1 ∧
      (R^100)^C ≤ Q ∧ (R^100)^80 ≤ W^80 ∧ 2/W ≤ 1/Q^H ∧ 16/W ≤ ρ^2 ∧
      (δ/2)^nextPow C H ≤ (σ/2)^H ∧ W^900 ≤ R^nextPow C H ∧ Q^H ≤ R^nextPow C H := by
  intro Q W ρ σ
  have hr : 1 ≤ R := by linarith
  have hr₀ : 0 < R := by linarith
  have hδp : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hq : R ≤ Q := le_self_pow₀ hr (by unfold scalePow; omega)
  have hQ : 2 ≤ Q := hR.trans hq
  have hw : Q ≤ W := le_self_pow₀ (hr.trans hq) (by omega)
  obtain ⟨hρ,hρ₁,hl⟩ := rate_estimate C hδp h1
  have hσ : 1/Q ≤ σ := rate_scale C hR hδ h1
  obtain ⟨hw₁,hw₂⟩ := widen_scale hQ (ρ := ρ) hσ _ hH
  have hcost : scalePow C * (H+3) * 900 ≤ nextPow C H := Nat.le_add_right ..
  refine ⟨hQ,hQ.trans hw,hρ,hρ₁,hσ,?_,?_,?_,hw₁,hw₂,?_,?_,?_⟩
  · exact (show ρ^2/4 ≤ 1 from by linarith [pow_le_one₀ hρ.le hρ₁ (n:=2)])
  · rw [← pow_mul]
    exact pow_le_pow_right₀ hr (by unfold scalePow; omega)
  · have h100 : 100 ≤ scalePow C :=
      (Nat.le_mul_of_pos_right 100 hC).trans (Nat.le_add_right ..)
    have hb : R^100 ≤ Q := pow_le_pow_right₀ hr h100
    exact pow_le_pow_left₀ (by positivity) (hb.trans hw) _
  · have hx : (4*C+9)*H ≤ nextPow C H := Nat.le_add_left ..
    calc
      _ ≤ (δ/2)^((4*C+9)*H) := pow_le_pow_of_le_one (by positivity) (by linarith) hx
      _ = ((δ/2)^(4*C+9))^H := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hl _
  · dsimp only [W,Q]
    rw [← pow_mul R (scalePow C) (H+3), ← pow_mul]
    exact pow_le_pow_right₀ hr hcost
  · dsimp only [Q]
    rw [← pow_mul]
    refine pow_le_pow_right₀ hr (le_trans ?_ hcost)
    calc
      _ ≤ scalePow C * (H+3) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by decide)

/- A single direction only needs spectral smoothing. The test reads the
translated mean, so its dependence is exactly through x plus that shift. -/
private def singleColumn (G : ZMod p → ℝ) (hG : UnitFn G) : Test p 1 where
  b q x v := G (x + v q)
  bd _ _ _ := hG _
  miss _ _ _ _ _ h _ := congrArg G h

private theorem singleColumn_eval (G : ZMod p → ℝ) (hG : UnitFn G)
    (K : Box p) (x : ZMod p) :
    (singleColumn G hG).eval (fun _ => K) x =
      K.ν.expect (fun t => G (x+t)) := by
  have h := Law.expect_pi_prod (fun _ : Fin 1 => K.ν) (fun _ z => G (x+z))
  rw [Fin.prod_univ_one] at h
  exact h

private theorem shift_single {F G : ZMod p → ℝ} (hf : UnitFn F)
    (K : Box p) (δ e : ℝ)
    (h : δ ≤ (U p).expect (fun x => F x * G x))
    (hs : ∀ t, K.near t →
      (U p).expect (fun x => |G (x+t)-G x|) ≤ e) :
    δ-e ≤ (U p).expect (fun x => F x * K.ν.expect (fun t => G (x+t))) := by
  have he : (U p).expect (fun x => F x * K.ν.expect (fun t => G (x+t))) =
      K.ν.expect (fun t => (U p).expect (fun x => F x * G (x+t))) := by
    rw [← Law.expect_swap (U p) K.ν (fun x t => F x * G (x+t))]
    exact (U p).expect_congr fun x _ => (Law.mul_expect _ _ _).symm
  rw [he]
  apply K.ν.le_expect
  intro t ht
  have hd : (U p).expect (fun x => F x * G x) -
      (U p).expect (fun x => F x * G (x+t)) ≤ e := by
    rw [← Law.expect_sub]
    apply le_trans _ (hs t (box_support K ht))
    refine (U p).expect_mono ?_
    intro x _
    rw [← mul_sub, abs_sub_comm (G (x+t))]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf x))
  linarith only [h,hd]

theorem one_step : Strong 1 24 := by
  intro p hp R δ hR hδ h1 A ha hd s hs f g hf hg hc
  have hR0 : 0 < R := by linarith
  have hδ0 := (one_div_pos.mpr hR0).trans_le hδ
  let A' := A.image (fun u => s 0 * u)
  have ha' : A'.Nonempty := ha.image _
  have hi : Function.Injective (fun u => s 0 * u) := mul_right_injective₀ (hs 0)
  have hcard : A'.card = A.card := Finset.card_image_of_injective _ hi
  have hR2 : 2*R ≤ R^2 := by nlinarith
  have hd' : Real.exp (-(R^2)) * p ≤ (A'.card:ℝ) := by
    rw [hcard]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (Nat.cast_nonneg p)).trans hd
  let G := fun x => (Law.uniform A' ha').expect (fun z => g 0 (x+z))
  have hG : UnitFn G := fun _ =>
    Law.abs_expect_le_of_bound _ (fun _ _ => hg 0 _)
  have hmean (x : ZMod p) :
      G x = (Law.uniform A ha).expect (fun u => g 0 (x+s 0*u)) := by
    dsimp only [G]
    rw [Law.expect_uniform, Law.expect_uniform, hcard]
    exact congrArg (fun y => (A.card:ℝ)⁻¹*y) (Finset.sum_image hi.injOn)
  have hbase : δ ≤ (U p).expect (fun x => f x * G x) := by
    apply hc.trans_eq
    unfold cor
    simp only [Fin.prod_univ_one]
    rw [Law.expect_swap (Law.uniform A ha) (U p) (fun u x => f x * g 0 (x+s 0*u))]
    exact (U p).expect_congr fun x _ => by rw [Law.mul_expect, hmean]
  obtain ⟨K,hK,ht⟩ := spectrum (R := R^2) (by linarith) A' ha' hd' (g 0) (hg 0)
  rw [← pow_mul] at hK
  change Found 1 f (R^24) ((δ/2)^24)
  refine ⟨fun _ => K, fun _ => hK, singleColumn G hG, ?_⟩
  simp only [singleColumn_eval]
  apply le_trans _ (shift_single hf K δ (1/R^2) hbase ht)
  apply (pow_le_of_le_one (show 0 ≤ δ/2 by positivity) (by linarith) (by decide)).trans
  have hi' := one_div_le_one_div_of_le (by positivity : 0 < 2*R) hR2
  rw [show 1 / (2*R) = 1/R/2 by ring] at hi'
  linarith only [hδ,hi']

theorem test_unit {m : ℕ} (b : Test p m) (B : Fin m → Box p) :
    UnitFn (b.eval B) := by
  intro x
  unfold Test.eval
  apply Law.abs_expect_le_of_bound
  intro v _
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => b.bd q x v

/- First differencing of the bounded real correlation, following the strategy
of Qiu, Hexagon 2612.03576v1, Section 3.  The shift is chosen so that the
inner average on a difference fiber can be fed directly to spectrum. -/

private theorem beg_translate (t : ZMod p) (f : ZMod p → ℝ) :
    (U p).expect (fun x => f (x+t)) = (U p).expect f := by
  unfold U
  rw [Law.expect_uniform, Law.expect_uniform]
  exact congrArg ((↑(Finset.univ : Finset (ZMod p)).card : ℝ)⁻¹ * ·)
    (Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ => rfl)

private theorem beg_square {α β : Type} (P : Law α) (Q : Law β)
    (q : α → β → ℝ) (h : β → ℝ) (hh : UnitFn h) {δ : ℝ} (hd : 0 ≤ δ)
    (hc : δ ≤ P.expect (fun x => Q.expect (fun z => q x z * h z))) :
    δ^2 ≤ P.expect (fun u => P.expect (fun v =>
      Q.expect (fun z => q u z * q v z))) := by
  have hs := hc
  rw [P.expect_swap Q (fun x z => q x z * h z)] at hs
  simp only [Law.expect_mul] at hs
  let v := fun z => P.expect (fun x => q x z)
  have hsq : Q.expect (fun z => h z ^ 2) ≤ 1 := by
    apply Q.expect_le
    intro z _
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hh z)
  have hpos : 0 ≤ Q.expect (fun z => v z ^ 2) :=
    Q.expect_nonneg fun _ _ => sq_nonneg _
  have hb : δ ^ 2 ≤ Q.expect (fun z => v z ^ 2) := by
    refine (pow_le_pow_left₀ hd hs 2).trans ?_
    exact (Q.cauchy v h).trans (mul_le_of_le_one_right hpos hsq)
  refine hb.trans_eq ?_
  calc
    _ = Q.expect (fun z => P.expect (fun u => P.expect (fun w => q u z * q w z))) := by
      simp only [v, Law.mul_expect, Law.expect_mul, sq]
    _ = _ := by
      rw [Q.expect_swap P (fun z u => P.expect (fun w => q u z * q w z))]
      exact P.expect_congr fun u _ => Q.expect_swap P (fun z w => q u z * q w z)

private theorem beg_mul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha

private def beg_fiber (A : Finset (ZMod p)) (r : ZMod p) :=
  A.filter fun u => u-r ∈ A

private theorem beg_fibers (A : Finset (ZMod p)) (ha : A.Nonempty)
    (q : ZMod p → ZMod p → ℝ) :
    (Law.uniform A ha).expect (fun u => (Law.uniform A ha).expect (fun v =>
      q (u-v) u)) =
    ((A.card:ℝ)^2)⁻¹ * ∑ r, ∑ u ∈ beg_fiber A r, q r u := by
  have h (u : ZMod p) :
      (∑ v ∈ A, q (u-v) u) = ∑ r, if u-r ∈ A then q r u else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun v _ => u-v) (fun r _ => u-r)
      ?_ ?_ ?_ ?_ ?_
    · exact fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩
    · exact fun _ hr => (Finset.mem_filter.mp hr).2
    · exact fun _ _ => sub_sub_cancel _ _
    · exact fun _ _ => sub_sub_cancel _ _
    · exact fun _ _ => rfl
  simp only [Law.expect_uniform, h, beg_fiber, Finset.sum_filter]
  rw [← Finset.mul_sum, Finset.sum_comm (s := A), sq, mul_inv, mul_assoc]

private theorem beg_constants {R δ : ℝ} (hR : 2 ≤ R) (hδ : 1/R ≤ δ) :
    2 ≤ R^100 ∧ 1/(R^100) ≤ δ^2/4 ∧ Real.exp (-(R^100)) ≤
      δ^2/4 * Real.exp (-R)^2 := by
  have hr : 0 < R := by linarith
  have h2 : 1 ≤ R := by linarith
  have hw : 8*R^2 ≤ R^100 := by
    have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hR 3
    calc
      _ ≤ R^3 * R^2 := mul_le_mul_of_nonneg_right (by norm_num at h3; exact h3) (sq_nonneg R)
      _ = R^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ h2 (by decide)
  have ht : 4*R^2 ≤ R^100 - 2*R := by nlinarith
  have hc : 1/(4*R^2) ≤ δ^2/4 := by
    have hh := pow_le_pow_left₀ (by positivity) hδ 2
    rw [one_div_pow] at hh
    rw [show 1/(4*R^2) = (1/R^2)/4 by ring]
    exact div_le_div_of_nonneg_right hh (by norm_num)
  refine ⟨by nlinarith, (one_div_le_one_div_of_le (by positivity)
    (show 4*R^2 ≤ R^100 by linarith)).trans hc, ?_⟩
  have he : 4*R^2 ≤ Real.exp (R^100 - 2*R) :=
    ht.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [show -(R^100) = -(R^100 - 2*R) + (-R + -R) by ring,
      Real.exp_add, Real.exp_neg (R^100 - 2*R), Real.exp_add, ← sq]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_inv₀ (by positivity) (by positivity)).mpr he |>.trans (by simpa using hc))
      (sq_nonneg _)

omit [Fact p.Prime] in
private theorem beg_dense_loss {R δ : ℝ} (hR : 2 ≤ R) (hδ : 1/R ≤ δ)
    (A : Finset (ZMod p)) (ha : A.Nonempty) (hd : Real.exp (-R) * p ≤ (A.card:ℝ)) :
    ((A.card:ℝ)^2)⁻¹ * ((p:ℝ) * (Real.exp (-(R^100))*p)) ≤ δ^2/4 := by
  have hc : 0 < (A.card:ℝ) := by exact_mod_cast ha.card_pos
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  calc
    _ = Real.exp (-(R^100)) * (p:ℝ)^2 := by ring
    _ ≤ (δ^2/4 * Real.exp (-R)^2) * (p:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (beg_constants hR hδ).2.2 (sq_nonneg _)
    _ = δ^2/4 * (Real.exp (-R) * (p:ℝ))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (by positivity)

private theorem beg_good {R δ : ℝ} (hR : 2 ≤ R) (hδ : 1/R ≤ δ)
    (A : Finset (ZMod p)) (ha : A.Nonempty) (hd : Real.exp (-R) * p ≤ (A.card:ℝ))
    (q : ZMod p → ZMod p → ℝ) (hq : ∀ r u, q r u ≤ 1)
    (he : δ^2 ≤ (Law.uniform A ha).expect (fun u => (Law.uniform A ha).expect
      (fun v => q (u-v) u))) :
    ∃ D : Finset (ZMod p),
      (∀ r ∈ D, Real.exp (-(R^100)) * p ≤ ((beg_fiber A r).card:ℝ) ∧
        δ^2/2 * (beg_fiber A r).card ≤ ∑ u ∈ beg_fiber A r, q r u) ∧
      δ^2/4 ≤ (Law.uniform A ha).expect (fun u => (Law.uniform A ha).expect
        (fun v => if u-v ∈ D then 1 else 0)) := by
  let b := Real.exp (-(R^100)) * p
  let D := Finset.univ.filter fun r => b ≤ ((beg_fiber A r).card:ℝ) ∧
    δ^2/2 * (beg_fiber A r).card ≤ ∑ u ∈ beg_fiber A r, q r u
  let test := fun r (_ : ZMod p) => (if r ∈ D then (1:ℝ) else 0)
  let ct := fun (_ _ : ZMod p) => δ^2/2
  have hbound (r : ZMod p) : ∑ u ∈ beg_fiber A r, q r u ≤
      b + (∑ u ∈ beg_fiber A r, ct r u) + ∑ u ∈ beg_fiber A r, test r u := by
    have hcard : ∑ u ∈ beg_fiber A r, q r u ≤ ((beg_fiber A r).card:ℝ) := by
      simpa using (Finset.sum_le_sum (s := beg_fiber A r) (fun u _ => hq r u))
    have hc : 0 ≤ (δ^2/2) * (beg_fiber A r).card := by positivity
    have hb : 0 ≤ b := by unfold b; positivity
    by_cases h : r ∈ D
    · simp only [test, h, ite_true, ct, Finset.sum_const, nsmul_eq_mul, mul_one]
      nlinarith
    · have hneg : ¬ (b ≤ ((beg_fiber A r).card:ℝ) ∧
          δ^2/2 * (beg_fiber A r).card ≤ ∑ u ∈ beg_fiber A r, q r u) := by
        simpa only [D, Finset.mem_filter, Finset.mem_univ, true_and] using h
      simp only [test, h, ite_false, ct, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      by_cases hr : b ≤ ((beg_fiber A r).card:ℝ)
      · have hlt := lt_of_not_ge (fun e => hneg ⟨hr,e⟩)
        nlinarith
      · nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hbound r)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul] at hs
  have hle := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ((A.card:ℝ)^2)⁻¹)
  rw [mul_add, mul_add, ← beg_fibers A ha q, ← beg_fibers A ha ct, ← beg_fibers A ha test] at hle
  simp only [ct, Law.expect_const] at hle
  have hl : ((A.card:ℝ)^2)⁻¹ * ((p:ℝ) * b) ≤ δ^2/4 := beg_dense_loss hR hδ A ha hd
  refine ⟨D, fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
  change δ^2/4 ≤ (Law.uniform A ha).expect (fun u => (Law.uniform A ha).expect
    (fun v => test (u-v) u))
  linarith only [hl, hle, he]


private def kernel {n : ℕ} (s : Fin n → ZMod p) (g : Fin n → ZMod p → ℝ)
    (r : ZMod p) (i : Fin n) (x : ZMod p) : ℝ :=
  g i (x-r) * g i (x-s i*r)

private def shiftPair {n : ℕ} (s : Fin n → ZMod p) (f : ZMod p → ℝ)
    (g : Fin n → ZMod p → ℝ) (r u : ZMod p) : ℝ :=
  cor (fun x => f (x-r)*f x) (kernel s g r) s u

private theorem kernel_unit {n : ℕ} (s : Fin n → ZMod p) (g : Fin n → ZMod p → ℝ)
    (hg : ∀ i, UnitFn (g i)) (r : ZMod p) : ∀ i, UnitFn (kernel s g r i) :=
  fun i _ => beg_mul (hg i _) (hg i _)

private theorem shiftPair_le {n : ℕ} (s : Fin n → ZMod p) (f : ZMod p → ℝ)
    (g : Fin n → ZMod p → ℝ) (hf : UnitFn f) (hg : ∀ i, UnitFn (g i))
    (r u : ZMod p) : shiftPair s f g r u ≤ 1 := by
  unfold shiftPair cor
  apply (U p).expect_le
  intro y _
  apply le_trans (le_abs_self _)
  apply beg_mul (beg_mul (hf _) (hf _))
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    (fun i _ => kernel_unit s g hg r i _)

private def scaled {n : ℕ} (s : Fin (n+1) → ZMod p) (i : Fin n) : ZMod p :=
  s i.succ / s 0

private theorem scaled_corr {n : ℕ} (s : Fin (n+1) → ZMod p) (hs : s 0 ≠ 0)
    (f : ZMod p → ℝ) (g : Fin (n+1) → ZMod p → ℝ) (u : ZMod p) :
    cor f g s u =
      (U p).expect (fun z => (f (z-s 0*u) *
        (∏ i : Fin n, g i.succ (z-s 0*u+scaled s i*(s 0*u)))) * g 0 z) := by
  rw [← beg_translate (s 0*u)]
  unfold cor
  apply (U p).expect_congr
  intro x _
  rw [Fin.prod_univ_succ]
  have h (i : Fin n) : scaled s i * (s 0*u) = s i.succ * u := by
    rw [scaled,← mul_assoc,div_mul_cancel₀ _ hs]
  simp only [h,add_sub_cancel_right]
  ring

private theorem seed_energy {n : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    (A : Finset (ZMod p)) (ha : A.Nonempty)
    (s : Fin (n+1) → ZMod p) (hs : s 0 ≠ 0)
    (f : ZMod p → ℝ) (g : Fin (n+1) → ZMod p → ℝ)
    (hg : UnitFn (g 0)) (hc : δ ≤ (Law.uniform A ha).expect (cor f g s)) :
    let B := A.image (fun u => s 0*u)
    let P := Law.uniform B (ha.image _)
    δ^2 ≤ P.expect (fun u => P.expect (fun v =>
      shiftPair (scaled s) f (fun i => g i.succ) (u-v) u)) := by
  let B := A.image (fun u => s 0*u)
  let P := Law.uniform B (ha.image _)
  let q (u z : ZMod p) := f (z-u) * ∏ i : Fin n, g i.succ (z-u+scaled s i*u)
  have hq : δ ≤ P.expect (fun u => (U p).expect (fun z => q u z * g 0 z)) := by
    apply hc.trans_eq
    have hi : Function.Injective (fun u => s 0*u) := fun _ _ h => mul_left_cancel₀ hs h
    unfold P B
    rw [Law.expect_uniform, Law.expect_uniform, Finset.card_image_of_injective _ hi,
      Finset.sum_image hi.injOn]
    congr 1
    exact Finset.sum_congr rfl fun u _ => scaled_corr s hs f g u
  apply (beg_square P (U p) q (g 0) hg hd hq).trans_eq
  apply P.expect_congr
  intro u _
  apply P.expect_congr
  intro v _
  rw [← beg_translate v]
  unfold shiftPair cor
  apply (U p).expect_congr
  intro x _
  have ha' (i : Fin n) :
      x + scaled s i*u - (u-v) = x-(u-v)+scaled s i*u := by abel
  have hb' (i : Fin n) :
      x + scaled s i*u - scaled s i*(u-v) = x+scaled s i*v := by ring
  simp only [q,kernel, Finset.prod_mul_distrib, add_sub_cancel_right,
    show x+v-u=x-(u-v) by abel,ha',hb']
  ring

private theorem seed_null {W : ℝ} (hW : 0 ≤ W) (n : ℕ) (hn : 1 ≤ n)
    (f : ZMod p → ℝ) : Found (dirs n) f W 0 := by
  have hd : 1 ≤ dirs n := by
    have h := Nat.pow_le_pow_right (n:=2) (by decide) hn
    unfold dirs
    omega
  let T : Test p (dirs n) :=
    ⟨fun _ _ _ => 0,fun _ _ _ => by norm_num,fun _ _ _ _ _ _ _ => rfl⟩
  let B : Fin (dirs n) → Box p := fun _ => ⟨∅,1,one_pos,le_rfl⟩
  have ht (x : ZMod p) : T.eval B x = 0 := by
    unfold Test.eval
    rw [← Law.expect_zero (Law.pi fun q => (B q).ν)]
    apply Law.expect_congr
    exact fun _ _ => Finset.prod_eq_zero (Finset.mem_univ (⟨0,hd⟩ : Fin (dirs n))) (by rfl)
  refine ⟨B,?_,T,?_⟩
  · exact fun _ => ⟨by simpa [B] using hW, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hW)⟩
  · simp only [ht,mul_zero,Law.expect_zero,le_refl]

private theorem seed_aux {n C : ℕ} (hn : 1 ≤ n) (ih : Strong n C)
    {W δ : ℝ} (hW : 2 ≤ W) (hδ : 1/W ≤ δ^2/4) (h1 : δ^2 ≤ 1)
    (A D : Finset (ZMod p)) (s : Fin n → ZMod p) (hs : ∀ i, s i ≠ 0)
    (f : ZMod p → ℝ) (g : Fin n → ZMod p → ℝ) (hf : UnitFn f) (hg : ∀ i, UnitFn (g i))
    (hD : ∀ r ∈ D, Real.exp (-W) * p ≤ ((beg_fiber A r).card:ℝ) ∧
      δ^2/2 * (beg_fiber A r).card ≤ ∑ u ∈ beg_fiber A r, shiftPair s f g r u)
    (r : ZMod p) :
    Found (dirs n) (fun x => f (x-r)*f x) (W^C)
      (((δ^2/2)/2)^C * if r ∈ D then 1 else 0) := by
  by_cases hr : r ∈ D
  · rw [ite_eq_left hr,mul_one]
    obtain ⟨hpos,hsum⟩ := hD r hr
    have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have ha : 0 < ((beg_fiber A r).card:ℝ) := lt_of_lt_of_le (by positivity) hpos
    have hna : (beg_fiber A r).Nonempty := Finset.card_pos.mp (by exact_mod_cast ha)
    refine ih p W (δ^2/2) hW (by linarith [sq_nonneg δ]) (by linarith) _ hna hpos
      s hs (fun x => f (x-r)*f x) (kernel s g r) (fun x => beg_mul (hf _) (hf _))
      (kernel_unit s g hg r) ?_
    rw [Law.expect_uniform, ← div_eq_inv_mul, le_div_iff₀ ha]
    exact hsum
  · rw [ite_eq_right hr,mul_zero]
    have hw : 0 < W := by linarith
    exact seed_null (by positivity) n hn _

theorem seed {n C : ℕ} (hn : 1 ≤ n) (ih : Strong n C)
    {R δ : ℝ} (hR : 2 ≤ R) (hδ : 1/R ≤ δ) (h1 : δ ≤ 1)
    (A : Finset (ZMod p)) (ha : A.Nonempty) (hd : Real.exp (-R) * p ≤ (A.card : ℝ))
    (s : Fin (n+1) → ZMod p) (hs : ∀ i, s i ≠ 0)
    (f : ZMod p → ℝ) (g : Fin (n+1) → ZMod p → ℝ)
    (hf : UnitFn f) (hg : ∀ i, UnitFn (g i))
    (hc : δ ≤ (Law.uniform A ha).expect (cor f g s)) :
    ∃ (h₀ : ZMod p) (B : Box p) (K : ZMod p → Fin (dirs n) → Box p)
      (e : ZMod p → Test p (dirs n)), B.cost ((R^100)^80) ∧
      (∀ u q, (K u q).cost ((R^100)^C)) ∧
      rate C δ ≤ B.ν.expect (fun u =>
        (U p).expect (fun x => f (x-h₀-u) * f x * (e u).eval (K u) x)) := by
  have hr : 0 < R := by linarith
  have hδ' : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hsq := pow_le_one₀ hδ'.le h1 (n:=2)
  let A' := A.image (fun u => s 0*u)
  have ha' : A'.Nonempty := ha.image _
  have hi : Function.Injective (fun u => s 0*u) := fun _ _ h => mul_left_cancel₀ (hs 0) h
  have hd' : Real.exp (-R) * p ≤ (A'.card:ℝ) := by
    unfold A'
    rw [Finset.card_image_of_injective _ hi]
    exact hd
  let q := shiftPair (scaled s) f (fun i => g i.succ)
  have he := seed_energy hδ'.le A ha s (hs 0) f g (hg 0) hc
  obtain ⟨D,hD,hprob⟩ := beg_good hR hδ A' ha' hd' q
    (shiftPair_le _ _ _ hf (fun i => hg i.succ)) he
  obtain ⟨hW,hτ,_⟩ := beg_constants hR hδ
  have hRR : R ≤ R^100 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ R by linarith) (by decide : 1 ≤ 100)
  have hd'' : Real.exp (-(R^100)) * p ≤ (A'.card:ℝ) :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hRR)) (by positivity)).trans hd'
  obtain ⟨h₀,B,hB,hb⟩ := event_box hW hτ (by linarith) A' D ha' hd'' hprob
  have hs' (i : Fin n) : scaled s i ≠ 0 := div_ne_zero (hs _) (hs _)
  have hall := seed_aux hn ih hW hτ hsq A' D (scaled s) hs' f (fun i => g i.succ)
    hf (fun i => hg i.succ) hD
  unfold Found at hall
  choose K hK using hall
  choose e he' using fun r => (hK r).2
  refine ⟨h₀,B,fun u => K (h₀+u),fun u => e (h₀+u),hB,
    fun u => (hK (h₀+u)).1,?_⟩
  calc
    rate C δ = ((δ^2/2)/2)^C * (δ^2/4/2) := by unfold rate; ring
    _ ≤ ((δ^2/2)/2)^C * B.ν.expect (fun u => if h₀+u ∈ D then 1 else 0) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ _ := by
      rw [← Law.mul_expect]
      refine B.ν.expect_mono fun u _ => ?_
      exact (he' (h₀+u)).trans_eq ((U p).expect_congr fun x _ => by simp only [sub_add_eq_sub_sub])

/- Adapting our three-term detection argument inspired by Qiu, Hexagon
2612.03576v1 §3, a simultaneous shift of both arguments preserves the
first argument of f. After averaging, a single square produces two copies. -/

private theorem widen_box {W : ℝ} (hW : 2 ≤ W) (B : Box p) (hB : B.cost (W^80)) :
    ∃ V : Box p, V.cost (W^900) ∧
      ∀ v ∈ V.ν.support, (B.ν.shift v).Close B.ν (1/W) := by
  have hW₁ : 1 ≤ W := by linarith
  have hp : 0 < W := by linarith
  have hpow (n : ℕ) (hn : 1 ≤ n) : W ≤ W^n := by
    simpa only [pow_one] using pow_le_pow_right₀ hW₁ hn
  let V : Box p := ⟨B.Γ, Real.exp (-(W^900)), Real.exp_pos _,
    Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))⟩
  refine ⟨V, ⟨hB.1.trans (pow_le_pow_right₀ hW₁ (by norm_num)), le_rfl⟩, ?_⟩
  intro v hv
  apply (box_close B (hW.trans (hpow 80 (by norm_num))) hB v).mono
  have hv' : Box.phase B.Γ v ≤ Real.exp (-(W^900)) := box_support V hv
  refine (mul_le_mul_of_nonneg_left hv' (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← pow_mul]
  have hlarge : W^(80*10) + W ≤ W^900 := by
    have h₁ := hpow (80*10) (by norm_num)
    have h₂ : W^(80*10) * W ≤ W^900 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hW₁ (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ W^(80*10))]
  apply le_trans (Real.exp_le_exp.mpr (by linarith : W^(80*10) + -(W^900) ≤ -W))
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hp (by linarith [Real.add_one_le_exp W])

private theorem widen_diff (P : Law (ZMod p)) (v c : ZMod p) {W : ℝ}
    (hv : (P.shift v).Close P (1/W)) (hc : (P.shift c).Close P (1/W)) :
    (P.shift (v-c)).Close P (2/W) := by
  intro f hf
  have h := (hv.trans hc.symm) (fun y => f (y-c)) (fun _ => hf _)
  rw [Law.expect_shift, Law.expect_shift] at h
  rw [Law.expect_shift]
  simpa only [add_sub_assoc, sub_self, add_zero, ← add_div, one_add_one_eq_two] using h

private theorem widen_move {t : ZMod p} {B : Law (ZMod p)} {ε : ℝ}
    (ht : (B.shift t).Close B ε) (F : ZMod p × ZMod p → ℝ) (hF : UnitFn F) :
    |(B.prod (U p)).expect (fun z => F (z.1+t,z.2+t)) -
      (B.prod (U p)).expect F| ≤ ε := by
  have hu (g : ZMod p → ℝ) : (U p).expect (fun x => g (x+t)) = (U p).expect g := by
    rw [U, Law.expect_uniform, Law.expect_uniform]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  have he : (B.prod (U p)).expect (fun z => F (z.1+t,z.2+t)) =
      (B.shift t).expect (fun u => (U p).expect (fun x => F (u,x))) := by
    rw [Law.expect_prod, Law.expect_shift]
    exact B.expect_congr fun u _ => hu (fun x => F (u+t,x))
  rw [he, Law.expect_prod]
  exact ht _ fun u => (U p).abs_expect_le_of_bound fun x _ => hF (u,x)

private theorem widen_mul {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

private theorem widen_square {α β : Type} (P : Law α) (Q : Law β)
    (f : α → ℝ) (hf : UnitFn f) (G : β → α → ℝ) :
    (P.expect (fun x => f x * Q.expect (fun y => G y x)))^2 ≤
      Q.expect (fun c => Q.expect (fun v => P.expect (fun x => G c x * G v x))) := by
  let g := fun x => Q.expect (fun y => G y x)
  have he (x : α) : (g x)^2 = Q.expect (fun c => Q.expect (fun v => G c x * G v x)) := by
    simp_rw [Q.mul_expect]
    rw [Q.expect_mul, sq]
  calc
    _ ≤ P.expect (fun x => (f x * g x)^2) := P.sq_expect_le _
    _ ≤ P.expect (fun x => (g x)^2) := by
      refine P.expect_mono fun x _ => ?_
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_le.mp (hf x)])
    _ = _ := by
      simp_rw [he]
      rw [P.expect_swap Q (fun x c => Q.expect (fun v => G c x * G v x))]
      exact Q.expect_congr fun c _ => P.expect_swap Q (fun x v => G c x * G v x)

private def widenTau (v : ZMod p) (z : ZMod p × ZMod p) := (z.1+v,z.2+v)

private theorem widen_gain {W ρ : ℝ} (hW : 2 ≤ W) (hρ : 0 < ρ) (h1 : ρ ≤ 1)
    (ht : 16/W ≤ ρ^2) (B Q : Law (ZMod p))
    (hq : ∀ v ∈ Q.support, (B.shift v).Close B (1/W))
    (H G : ZMod p × ZMod p → ℝ) (hh : UnitFn H) (hg : UnitFn G)
    (hτ : ∀ v z, H (widenTau v z) = H z)
    (hc : ρ ≤ (B.prod (U p)).expect (fun z => H z * G z)) :
    ∃ c ∈ Q.support, ρ^2/4 + 1/W ≤
      Q.expect (fun v => (B.prod (U p)).expect (fun z => G z * G (widenTau (v-c) z))) := by
  let P := B.prod (U p)
  let A := fun v z => G (widenTau v z)
  have hu : ρ - 1/W ≤ P.expect (fun z => H z * Q.expect (fun v => A v z)) := by
    simp_rw [← Q.mul_expect]
    rw [P.expect_swap Q (fun z v => H z * A v z)]
    refine Q.le_expect fun v hv => ?_
    have h := widen_move (hq v hv) (fun z => H z * G z)
      (fun z => widen_mul (hh z) (hg z))
    change |P.expect (fun z => H (widenTau v z) * A v z) -
      P.expect (fun z => H z * G z)| ≤ 1/W at h
    simp_rw [hτ] at h
    change ρ ≤ P.expect (fun z => H z * G z) at hc
    linarith [(abs_le.mp h).1]
  have hp : 0 ≤ 1/W := div_nonneg zero_le_one (by linarith)
  have ht' : 16 * (1/W) ≤ ρ^2 := by rw [← mul_div_assoc, mul_one]; exact ht
  have hpos : 0 ≤ ρ - 1/W := by nlinarith
  have hcost : ρ^2/4 + 1/W + 1/W ≤ (ρ - 1/W)^2 := by
    nlinarith [mul_le_of_le_one_left hp h1, sq_nonneg (1/W)]
  have hl := hcost.trans ((pow_le_pow_left₀ hpos hu 2).trans (widen_square P Q H hh A))
  obtain ⟨c, hc', hmax⟩ := Q.exists_expect_le
    (fun c => Q.expect (fun v => P.expect (fun z => A c z * A v z)))
  refine ⟨c, hc', le_of_add_le_add_right ((hl.trans hmax).trans ?_)⟩
  rw [← Q.expect_const (1/W), ← Q.expect_add]
  refine Q.expect_mono fun v _ => ?_
  have h := widen_move (hq c hc') (fun z => G z * G (widenTau (v-c) z))
    (fun z => widen_mul (hg z) (hg _))
  change |P.expect (fun z => A c z * G (widenTau (v-c) (widenTau c z))) -
    P.expect (fun z => G z * G (widenTau (v-c) z))| ≤ 1/W at h
  have he (z : ZMod p × ZMod p) : widenTau (v-c) (widenTau c z) = widenTau v z := by
    ext <;> simp only [widenTau] <;> abel
  simp_rw [he] at h
  exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) h)

theorem widen {W ρ : ℝ} (hW : 2 ≤ W) (hρ : 0 < ρ) (h1 : ρ ≤ 1) (ht : 16/W ≤ ρ^2)
    (f : ZMod p → ℝ) (e : ZMod p → ZMod p → ℝ) (hf : UnitFn f) (he : ∀ i, UnitFn (e i))
    (a : ZMod p) (B : Box p) (hB : B.cost (W^80))
    (hc : ρ ≤ B.ν.expect (fun u => (U p).expect (fun x => f (x-a-u) * f x * e u x))) :
    ∃ (V : Box p) (c : ZMod p), V.cost (W^900) ∧
      (∀ v ∈ V.ν.support, (B.ν.shift (v-c)).Close B.ν (2/W)) ∧
      ρ^2/4 + 1/W ≤ paired f e B V c := by
  obtain ⟨V, hV, hq⟩ := widen_box hW B hB
  let H := fun z : ZMod p × ZMod p => f (z.2-a-z.1)
  let G := fun z : ZMod p × ZMod p => f z.2 * e z.1 z.2
  have hτ (v : ZMod p) (z : ZMod p × ZMod p) : H (widenTau v z) = H z := by
    show f (z.2+v-a-(z.1+v)) = f (z.2-a-z.1)
    congr 1
    abel
  have h₀ : ρ ≤ (B.ν.prod (U p)).expect (fun z => H z * G z) := by
    rw [Law.expect_prod]
    simpa only [H, G, mul_assoc] using hc
  obtain ⟨c, hc', Hc⟩ := widen_gain hW hρ h1 ht B.ν V.ν hq H G (fun z => hf _)
    (fun z => widen_mul (hf _) (he _ _)) hτ h₀
  refine ⟨V, c, hV, fun v hv => widen_diff B.ν v c (hq v hv) (hq c hc'), Hc.trans_eq ?_⟩
  unfold paired
  refine V.ν.expect_congr fun v _ => ?_
  rw [Law.expect_prod]
  refine B.ν.expect_congr fun u _ => (U p).expect_congr fun x _ => ?_
  change f x * e u x * (f (x+(v-c)) * e (u+(v-c)) (x+(v-c))) = _
  rw [twin]
  ring

/- Concatenate independent directions, then use the outside shift as the
new leading direction.  The two coordinates of each pair are updated
before averaging, so the translated second label is shared throughout. -/

private def glueTest {m : ℕ} (u v : Test p m) (w : ZMod p) : Test p (m+m) where
  b q x h := Fin.append
    (fun j => u.b j x (fun i => h (Fin.castAdd m i)))
    (fun j => v.b j (x+w) (fun i => h (Fin.natAdd m i))) q
  bd q x h := by
    induction q using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact u.bd _ _ _
    | right j =>
      rw [Fin.append_right]
      exact v.bd _ _ _
  miss q x y s t he h := by
    induction q using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left]
      exact u.miss _ _ _ _ _ he fun k hk =>
        h _ (fun e => hk (Fin.castAdd_injective m m e))
    | right j =>
      rw [Fin.append_right, Fin.append_right]
      refine v.miss _ _ _ _ _ ?_ (fun k hk => h _ (fun e => hk (Fin.natAdd_injective m m e)))
      calc
        _ = (x + s (Fin.natAdd m j)) + w := by abel
        _ = (y + t (Fin.natAdd m j)) + w := by rw [he]
        _ = _ := by abel

private theorem glueEval {m : ℕ} (u v : Test p m) (w : ZMod p)
    (K L : Fin m → Box p) (x : ZMod p) :
    (glueTest u v w).eval (Fin.append K L) x = u.eval K x * v.eval L (x+w) := by
  unfold Test.eval
  rw [Law.expect_pi_append]
  simp only [Fin.append_left, Fin.append_right]
  let P := Law.pi fun i => (K i).ν
  let Q := Law.pi fun i => (L i).ν
  rw [← P.expect_mul]
  refine P.expect_congr fun a _ => ?_
  rw [← Q.mul_expect]
  refine Q.expect_congr fun b _ => ?_
  rw [Fin.prod_univ_add]
  simp only [glueTest, Fin.append_left, Fin.append_right]

private def glueHead {n : ℕ} (f : ZMod p → ℝ) (hf : UnitFn f)
    (c : ZMod p) (b : ZMod p → Test p n) : Test p (n+1) where
  b q x h := Fin.cons (α := fun _ => ℝ) (f (x + h 0 - c)) (fun j => (b (h 0)).b j x (Fin.tail h)) q
  bd q x h := by
    induction q using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      exact hf _
    | succ j =>
      rw [Fin.cons_succ]
      exact (b _).bd _ _ _
  miss q x y s t he h := by
    induction q using Fin.cases with
    | zero => rw [Fin.cons_zero, Fin.cons_zero, he]
    | succ j =>
      rw [Fin.cons_succ, Fin.cons_succ, h 0 (Fin.succ_ne_zero _).symm]
      exact (b _).miss _ _ _ _ _ he fun k hk =>
        h _ (fun e => hk (Fin.succ_injective n e))

private theorem glueHeadEval {n : ℕ} (f : ZMod p → ℝ) (hf : UnitFn f)
    (c : ZMod p) (b : ZMod p → Test p n) (V : Box p) (L : Fin n → Box p) (x : ZMod p) :
    (glueHead f hf c b).eval (Fin.cons V L) x =
      V.ν.expect (fun v => f (x+(v-c)) * (b v).eval L x) := by
  unfold Test.eval
  rw [Law.expect_pi_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]
  refine V.ν.expect_congr fun v _ => ?_
  rw [← Law.mul_expect]
  refine Law.expect_congr _ fun h _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [glueHead, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, add_sub_assoc]

theorem attach {m H : ℕ} (hu : Uniformize (m+m) H)
    {Q σ : ℝ} (hQ : 2 ≤ Q) (hσ : 1/Q ≤ σ) (hs : σ ≤ 1)
    (f : ZMod p → ℝ) (hf : UnitFn f)
    (e : ZMod p → Test p m) (K : ZMod p → Fin m → Box p) (hk : ∀ i j, (K i j).cost Q)
    (B V : Box p) (c : ZMod p)
    (hb : ∀ v ∈ V.ν.support, (B.ν.shift (v-c)).Close B.ν (1/Q^H))
    (hpair : σ ≤ paired f (fun i => (e i).eval (K i)) B V c)
    {R : ℝ} (hV : V.cost R) (hR : Q^H ≤ R) :
    Found (m+m+1) f R ((σ/2)^H) := by
  let F := fun v => twin f (v-c)
  let Ks := fun j i => K i j
  let κ := Fin.append Ks Ks
  let T := fun v => Fin.append (fun _ : Fin m => (id : ZMod p → ZMod p))
    (fun _ : Fin m => fun i : ZMod p => i+(v-c))
  let tests := fun v i => glueTest (e i) (e (i+(v-c))) (v-c)
  have hF : ∀ v, UnitFn (F v) := by
    intro v x
    unfold F twin
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (hf _)
  have hκ : ∀ q i, (κ q i).cost Q := by
    intro q i
    induction q using Fin.addCases with
    | left j => simp only [κ, Fin.append_left]; exact hk _ _
    | right j => simp only [κ, Fin.append_right]; exact hk _ _
  have hT : ∀ v ∈ V.ν.support, ∀ q, (B.ν.map (T v q)).Close B.ν (1/Q^H) := by
    intro v hv q
    induction q using Fin.addCases with
    | left j =>
      simp only [T, Fin.append_left]
      intro g _
      rw [Law.expect_map]
      change |B.ν.expect g - B.ν.expect g| ≤ _
      rw [sub_self, abs_zero]
      have hp : 0 < Q := by linarith
      positivity
    | right j =>
      simp only [T, Fin.append_right]
      exact hb v hv
  have hfit : σ ≤ V.ν.expect (fun v => B.ν.expect fun i => (U p).expect fun x =>
      F v x * (tests v i).eval (fun q => κ q (T v q i)) x) := by
    refine hpair.trans_eq (V.ν.expect_congr fun v _ => B.ν.expect_congr fun i _ =>
      (U p).expect_congr fun x _ => ?_)
    have he : (fun q => κ q (T v q i)) = Fin.append (K i) (K (i+(v-c))) := by
      funext q
      induction q using Fin.addCases <;> simp only [κ, Ks, T, Fin.append_left, Fin.append_right, id_eq]
    rw [he]
    unfold tests F
    rw [glueEval, mul_assoc]
  obtain ⟨L, hL, b, hl⟩ :=
    hu p Q σ hQ hσ hs V.ν F hF (ZMod p) B.ν κ hκ T hT tests hfit
  refine ⟨Fin.cons V L, ?_, glueHead f hf c b, hl.trans_eq ?_⟩
  · intro j
    induction j using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact hV
    | succ j =>
      rw [Fin.cons_succ]
      exact ⟨(hL j).1.trans hR,
        (Real.exp_le_exp.mpr (neg_le_neg hR)).trans (hL j).2⟩
  · rw [V.ν.expect_swap (U p) (fun v x => F v x * (b v).eval L x)]
    refine (U p).expect_congr fun x _ => ?_
    rw [glueHeadEval, ← V.ν.mul_expect]
    exact V.ν.expect_congr fun _ _ => mul_assoc _ _ _

private theorem step_dirs (n : ℕ) : dirs (n+1) = dirs n + dirs n + 1 := by
  have h : 0 < (2:ℕ)^n := by positivity
  unfold dirs
  rw [pow_succ]
  omega

private theorem relax_pair {a b W : ℝ} (hW : 2 ≤ W) (he : a+1/W ≤ b) : a ≤ b :=
  (le_add_of_nonneg_right (one_div_nonneg.mpr (by linarith : 0 ≤ W))).trans he

private theorem next_pos (C H : ℕ) : 1 ≤ nextPow C H := by
  have ha : 0 < scalePow C := Nat.add_pos_right (100*C) (by decide : 0 < 8100)
  have hb : 0 < H + 3 := Nat.add_pos_right H (by decide : 0 < 3)
  have hc : 0 < scalePow C*(H+3)*900 := Nat.mul_pos (Nat.mul_pos ha hb) (by decide)
  exact Nat.add_pos_left hc ((4*C+9)*H)

private theorem fold_detection {n C H : ℕ} (hn : 1 ≤ n) (ih : Strong n C)
    (hh : Uniformize (dirs n + dirs n) H) (hc : 1 ≤ C) (hH : 1 ≤ H) :
    Strong (n+1) (nextPow C H) := by
  intro p _ R δ hR hδ h1 A ha hd s hs f g hf hg hfg
  obtain ⟨hQ,hW,hpos,hρ,hσ,hσ',hK,hB,hζ,ht,hgain,hV,hcost⟩ :=
    step_bounds C H hc hH hR hδ h1
  obtain ⟨h₀,B,K,e,hB',hK',hseed⟩ := seed hn ih hR hδ h1 A ha hd s hs f g hf hg hfg
  have hside : B.cost (((R^scalePow C)^(H+3))^80) :=
    ⟨hB'.1.trans hB, (Real.exp_le_exp.mpr (neg_le_neg hB)).trans hB'.2⟩
  exact (by
    obtain ⟨V,c,hv,hb,hpair⟩ :=
      widen hW hpos hρ ht f (fun u => (e u).eval (K u)) hf
        (fun u => test_unit (e u) (K u)) h₀ B hside hseed
    have hkc (u : ZMod p) (q : Fin (dirs n)) : (K u q).cost (R^scalePow C) :=
      ⟨(hK' u q).1.trans hK, (Real.exp_le_exp.mpr (neg_le_neg hK)).trans (hK' u q).2⟩
    have hvc : V.cost (R^nextPow C H) :=
      ⟨hv.1.trans hV, (Real.exp_le_exp.mpr (neg_le_neg hV)).trans hv.2⟩
    have hpair' := relax_pair hW hpair
    obtain ⟨B',hB'',t,hval⟩ := attach hh hQ hσ hσ' f hf e K hkc B V c
      (fun v hx => (hb v hx).mono hζ) hpair' hvc hcost
    rw [step_dirs]
    exact ⟨B',hB'',t,hgain.trans hval⟩)

theorem detect_all (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℕ, 1 ≤ C ∧ Strong n C := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨24, by decide, one_step⟩
  | succ n hprev ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨H,hH,hu⟩ := hull (dirs n + dirs n)
    exact ⟨nextPow C H, next_pos C H,fold_detection hprev h hu hC hH⟩

private theorem nat_le_pow_two (k : ℕ) : (k : ℝ) ≤ (2 : ℝ)^k := by
  have h : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) k]
  linarith

private theorem cost_level {k n : ℕ} (h : k ≤ n) {R : ℝ} (hR : 2 ≤ R) :
    (k : ℝ) ≤ R^n :=
  (nat_le_pow_two k).trans ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hR k).trans
    (pow_le_pow_right₀ (by linarith) h))

private theorem det_crop_cut {M : ℕ} (hm : 1 ≤ M) {R τ : ℝ} (hR : 2 ≤ R)
    (hM : (M : ℝ) ≤ R) (ht : 1 ≤ R * τ) :
    1/R^32 ≤ τ/(4096*M) := by
  have hr : 0 < R := by linarith
  have ha : 0 < (M : ℝ) := by exact_mod_cast hm
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ R^12 * R := mul_le_mul
      (le_trans (by norm_num : (4096:ℝ) ≤ 2^12)
        (pow_le_pow_left₀ (by norm_num) hR _)) hM ha.le (by positivity)
    _ = R^13 := by ring
    _ ≤ R^31 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ R^31 * (R * τ) := le_mul_of_one_le_right (by positivity) ht
    _ = _ := by ring

private theorem det_final_rate {M : ℕ} (hm : 1 ≤ M) {τ : ℝ} (ht : 0 < τ) (h1 : τ ≤ 1) :
    (τ/2)^(4096*M+2) ≤ τ/(4096*M)/2 := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast hm
  have hu : (4096:ℝ)*M ≤ 2^(4096*M+1) := by
    have h := nat_le_pow_two (4096*M+1)
    push_cast at h
    linarith
  calc
    _ = (τ/2)^(4096*M+1)*(τ/2) := pow_succ _ _
    _ ≤ ((1:ℝ)/2)^(4096*M+1) * (τ/2) := by gcongr
    _ = 1/(2^(4096*M+1)) * (τ/2) := by rw [div_pow,one_pow]
    _ ≤ 1/((4096:ℝ)*M) * (τ/2) := by gcongr
    _ = _ := by ring

private theorem det_atom_raise {m : ℕ} {R S : ℝ} {f : ℤ → ℝ}
    (h : Atom m R f) (hs : R ≤ S) : Atom m S f := by
  obtain ⟨hf,Γ,hΓ,A,P,b,hb,he⟩ := h
  refine ⟨hf,Γ,hΓ.trans hs,A,P,b,hb,fun ρ hρ z s hx => ?_⟩
  exact (he ρ hρ z s hx).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) hρ)

end Detection

open Detection in
theorem local_detect (P : Profile) : LocalDetection P := by
  have hP := P.hk
  obtain ⟨C,hC,det⟩ := detect_all (P.k-1) (by omega)
  let a := P.M+P.m+2
  let D := a*32*C*12 + (4096*P.M+2)*C
  have hcost : a*32*C*12 ≤ D := Nat.le_add_right ..
  have hgain : (4096*P.M+2)*C ≤ D := Nat.le_add_left ..
  have hD : 1 ≤ D := le_trans (Nat.mul_pos (by omega) hC) hgain
  refine ⟨D,hD,?_⟩
  intro R τ hR hrt ht j base N hN hN' f i hi hk J hbad
  let R₀ := R^a
  have hr : 1 ≤ R := by linarith
  have hR₀ : R ≤ R₀ := le_self_pow₀ hr (by unfold a; omega)
  have h2 := hR.trans hR₀
  have hM : (P.M:ℝ) ≤ R₀ := cost_level (by unfold a; omega) hR
  have hm : (P.m:ℝ) ≤ R₀ := cost_level (by unfold a; omega) hR
  have hτ : 0 < τ := pos_of_mul_pos_right (by linarith : 0 < R*τ) (by linarith)
  have hδ : 1 ≤ R₀ * τ := hrt.trans (mul_le_mul_of_nonneg_right hR₀ hτ.le)
  have hb := (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg hR₀)) (Nat.cast_nonneg (α := ℝ) J.card)).trans hbad
  obtain ⟨p,hp,H⟩ := crop P h2 hM hδ ht j base N hN hN' f i hi hk hb
  obtain ⟨A,s,F,G,hA,hd,hsize,hs,hF,hG,hcor,he⟩ := H
  have hmp : (1:ℝ) ≤ P.M := by exact_mod_cast P.hM
  have hδ₁ : τ/(4096*P.M) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : 0 < (4096:ℝ)*P.M)]
    linarith
  have h32 : R₀ ≤ R₀^32 := le_self_pow₀ (hr.trans hR₀) (by decide)
  have hbig := h32.trans (le_self_pow₀ ((hr.trans hR₀).trans h32) (Nat.ne_of_gt hC))
  have hc : τ/(4096*P.M) ≤ (Law.uniform A hA).expect (cor F G s) :=
    Law.le_expect _ fun u hu => hcor u ((Law.mem_support_uniform A hA u).mp hu)
  obtain ⟨B,hB,b,hb'⟩ := det p _ _ (h2.trans h32)
    (det_crop_cut P.hM h2 hM hδ) hδ₁ A hA hd s hs F G hF hG hc
  have hAtom := Test.to_atom (h2.trans hbig) (hm.trans hbig) B hB b
  refine ⟨fun z : ℤ => b.eval B (z : ZMod p), det_atom_raise hAtom ?_, ?_⟩
  · dsimp only [R₀]
    rw [← pow_mul R a 32, ← pow_mul R _ C, ← pow_mul]
    exact pow_le_pow_right₀ hr hcost
  · have hlower : (τ/2)^D ≤ (τ/(4096*P.M)/2)^C := by
      calc
        _ ≤ (τ/2)^((4096*P.M+2)*C) :=
          pow_le_pow_of_le_one (by positivity) (by linarith) hgain
        _ = ((τ/2)^(4096*P.M+2))^C := pow_mul _ _ _
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (det_final_rate P.hM hτ ht) _
    have ht' := hlower.trans hb'
    have hprod := mul_le_mul ht' hsize (by positivity)
      ((by positivity : 0 ≤ (τ/2)^D).trans ht')
    simp only [Int.cast_natCast]
    rw [← he (b.eval B), mul_comm (2*(p:ℝ))]
    exact hprod

namespace Detection

end Detection

end Multi
