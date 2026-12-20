import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.PairComplete
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.BBFinal

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, revision aad9fe7,
PortWangSieveSbbSameBandPairLowerPremise.
Source modules: MomentIndex, MomentGood, MomentFinal.
Short variable at most 0.334, combined exponent at most 0.613071,
dual exponent at most 0.24979. The profile construction and spectral
estimates are reused through the verified module.
-/

section
/- MomentDefs -/
section

/-!
The shape is adapted from RoughSemiprimeJointTenth.SpectralMoment and
PortWangSieveS2SecondCutoffBaseLower.SpectralMoment (Apache-2.0).
The right-hand weight has two representations with distinct upper bounds.
-/

open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace BB.SW613.Rates

structure Shape (H J R W T : ℕ) (ell : ℕ → ℕ → ℂ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  c : ∀ n, |a n| ≤ (n.divisors.card:ℝ)^J
  d : ∀ n, |b n| ≤ (n.divisors.card:ℝ)^J
  s : ∀ n, a n ≠ 0 → PrimeSupport H n
  t : ∀ n, b n ≠ 0 → PrimeSupport H n
  w : InBox W a
  v : InBox T b
  conv : ∀ r ∈ r4Rs H R, ell 1 r = (divisorConvolution a b r:ℂ)

structure Fit (H M N Q R A K : ℕ) : Prop where
  mp : 0 < M
  np : 0 < N
  qp : 0 < Q
  rp : 0 < R
  ap : 0 < A
  kp : 0 < K
  ml : H ≤ 10000000*M*N
  mu : M*N ≤ H
  ad : R ≤ 4*A*K ∧ A*K ≤ 2*R
  nlo : 0.024 ≤ r6Log H N
  nhi : r6Log H N ≤ 0.334
  qhi : r6Log H Q + 0.000009 ≤ r6Log H N
  total : r6Log H N + r6Log H R ≤ 0.613071
  diag : 2*(r6Log H N+r6Log H R)-1+0.00015 ≤ r6Log H K
  dual : r6Log H K+(r6Log H N-r6Log H Q)/2 ≤ 0.24979

def Contract (H J M N Q R : ℕ) (ell : ℕ → ℕ → ℂ) : Prop :=
  ∃ A K : ℕ, Fit H M N Q R A K ∧ Nonempty (Shape H J R R 1 ell) ∧
    ∃ y : Shape H J R A K ell, ∀ n, y.b n ≠ 0 → Squarefree n

end BB.SW613.Rates

end

end

/- MomentInput -/
section

open Goldbach.Dyadic2k.HighModulus Finset
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.Rates

def pulse (L K : ℕ) (t : ℤ) (v B : ℝ) (f x c d : ℕ) : ℂ :=
  if (x*d).Coprime c then
    ∑' j : ℤ, if j = 0 then 0 else
      𝓕 (Separate.test (v*((d:ℝ)/K)) : ℝ → ℂ) ((j:ℝ)/B) *
      dispersionInversePhase c ((L:ℤ)*t*f*j) (x*d)
  else 0

def moment (L F V C K : ℕ) (t : ℤ) (v B : ℝ) (S : Finset ℕ) (b : ℕ → ℂ) :=
  ∑ f ∈ Icc 1 F, ∑ x ∈ Ioc V (4*V), ∑ c ∈ Icc C (4*C),
    ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖^2

def MomentAt (H m : ℕ) : Prop :=
  ∀ {M N Q R A K L : ℕ}, Fit H M N Q R A K → H ≤ 2*L → L ≤ H →
    ∀ (t : ℤ), (t = 1 ∨ t = -1) → ∀ (v : ℝ) (S : Finset ℕ) (b : ℕ → ℂ),
    (∀ d ∈ S, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
    (∀ d ∈ S, ‖b d‖ ≤ 1) →
    moment L (N/Q) (N*A) (N*R) K t v ((Q:ℝ)*R^2/M) S b ≤
      (1+|v|)^m * (H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2

end BB.SW613.Rates

end

end

/- MomentLarge -/
section

open Finset
noncomputable section
namespace BB.SW613.Rates

def LargeAt (H m : ℕ) : Prop :=
  ∀ {M N Q R A K L : ℕ}, Fit H M N Q R A K → H ≤ 2*L → L ≤ H →
    (H:ℝ)^(-(1/10000000:ℝ)) ≤ (Q:ℝ)*R^2/M →
    ∀ (t : ℤ), (t = 1 ∨ t = -1) → ∀ (v : ℝ) (S : Finset ℕ) (b : ℕ → ℂ),
    (∀ d ∈ S, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
    (∀ d ∈ S, ‖b d‖ ≤ 1) →
    moment L (N/Q) (N*A) (N*R) K t v ((Q:ℝ)*R^2/M) S b ≤
      (1+|v|)^m * (H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2

end BB.SW613.Rates

end

end

/- MomentPrice -/
section

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset Real
noncomputable section
namespace BB.SW613.Rates

def quota (H N R A K : ℕ) :=
  (H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2

def price (H M N Q R A K J : ℕ) (D : ℝ) :=
  (((Q:ℝ)*R^2/M)⁻¹) *
    ((r5DispU H N)^2 * (r5DispV J 1 R)^2 * (r5DispV J 1 R)^2 *
      √(mass (4*H^2) (Icc 1 (N/Q)) (r4Band Q) (Ioc N (2*N))
        (Icc R (2*R)) (Icc A (2*A)) (quota H N R A K)) * D)

end BB.SW613.Rates

end

end

/- MomentIndex -/
section

/-!
The outer Cauchy estimate retains the full frequency sum. Adapted from
RoughSemiprimeJointTenth.OuterAverages, 5612b251809fbc85ad69ce026046599dcc768c52,
Apache-2.0.
-/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset Real
open scoped Classical
noncomputable section
namespace BB.SW613.Rates

variable {H M N Q R A K L m : ℕ} {t : ℤ} {S : Finset R3Outer} {U P : Finset ℕ}

def scene (L K : ℕ) (t : ℤ) (v B : ℝ) (P : Finset ℕ) (b : ℕ → ℂ) (i : Ind) :=
  ∑ d ∈ P, b d * pulse L K t v B i.1 i.2.1 i.2.2 d

def budget (H N Q R A K : ℕ) : ℝ :=
  √(mass (4*H^2) (Icc 1 (N/Q)) (r4Band Q) (Ioc N (2*N))
    (Icc R (2*R)) (Icc A (2*A)) (quota H N R A K))

theorem outer_cs (h : Fit H M N Q R A K) (hL : H ≤ 2*L) (hl : L ≤ H)
    (hM : MomentAt H m) (ht : t = 1 ∨ t = -1)
    (hs : ∀ p ∈ S, R3Admissible 1 1 t (Icc 1 (N/Q)) (r4Band Q)
      (Ioc N (2*N)) (Icc R (2*R)) p)
    (hu : U ⊆ Icc A (2*A))
    (hn : ∀ n ∈ Ioc (N*A) (4*(N*A)), 0 < n ∧ n ≤ 4*H^2)
    (hc : ∀ c ∈ Icc (N*R) (4*(N*R)), 0 < c ∧ c ≤ 4*H^2)
    (hi : ∀ p ∈ S, ∀ u ∈ U,
      p.b*u ∈ Ioc (N*A) (4*(N*A)) ∧ p.n*p.w ∈ Icc (N*R) (4*(N*R)))
    (hp : ∀ d ∈ P, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d)
    (v : ℝ) {a : Outer → ℂ} {b : ℕ → ℂ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (ha : ∀ z ∈ S ×ˢ U, ‖a z‖ ≤ α) (hb : ∀ d ∈ P, ‖b d‖ ≤ β) :
    ‖∑ z ∈ S ×ˢ U, a z * scene L K t v ((Q:ℝ)*R^2/M) P b (index z)‖ ≤
      α * β * budget H N Q R A K * (1 + |v|)^m := by
  let b' : ℕ → ℂ := fun d => b d / (β:ℂ)
  have hb' : ∀ d ∈ P, ‖b' d‖ ≤ 1 := by
    intro d hd
    unfold b'
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ]
    exact (div_le_one hβ).2 (hb d hd)
  have ht' : t ≠ 0 := by rcases ht with h | h <;> omega
  let F := scene L K t v ((Q:ℝ)*R^2/M) P b'
  have hid (i : Ind) : scene L K t v ((Q:ℝ)*R^2/M) P b i = (β:ℂ)*F i := by
    simp only [F,scene,b',mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [← mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hβ.ne')]
  have hsum : (∑ z ∈ S ×ˢ U, ‖F (index z)‖^2) ≤
      (r3Tau (4*H^2):ℝ)^2 * ((1+|v|)^m * quota H N R A K) := by
    refine (group_index one_pos one_pos ht' hs
      (fun _ h₀ => h.ap.trans_le (mem_Icc.mp (hu h₀)).1) hn hc hi F).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa only [moment,F,scene,quota,mul_assoc] using hM h hL hl t ht v P b' hp hb'
  have hcard : ((S ×ˢ U).card:ℝ) ≤ ((Icc 1 (N/Q)).card:ℝ)*(r4Band Q).card*
      (Ioc N (2*N)).card*(Icc R (2*R)).card*(Icc A (2*A)).card := by
    rw [card_product]
    exact_mod_cast Nat.mul_le_mul (r3_outer_count hs) (card_le_card hu)
  have hcs : (∑ z ∈ S ×ˢ U, ‖F (index z)‖)^2 ≤
      ((S ×ˢ U).card:ℝ) * ∑ z ∈ S ×ˢ U, ‖F (index z)‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (S ×ˢ U) (fun _ => (1:ℝ)) (fun z => ‖F (index z)‖)
  have hq : 0 ≤ quota H N R A K := by unfold quota; positivity
  have hcs' := hcs.trans (mul_le_mul hcard hsum (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity))
  have hn' : (∑ z ∈ S ×ˢ U, ‖F (index z)‖) ≤ budget H N Q R A K * (1+|v|)^m := by
    apply le_of_sq_le_sq _ (by unfold budget; positivity)
    rw [mul_pow, budget, sq_sqrt (by unfold mass; positivity)]
    refine hcs'.trans ?_
    have hw : 1 ≤ (1+|v|)^m := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
    unfold mass
    rw [sq ((1+|v|)^m)]
    exact (le_mul_of_one_le_right (by positivity) hw).trans_eq (by ring)
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc (α * β)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn' (mul_nonneg hα hβ.le))
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [hid,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ,mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha _ hz) (by positivity)

end BB.SW613.Rates

end

end
end

section
/- MomentPulse -/
section

/-!
We integrate before taking the outer mean square. Absolute convergence justifies
the order of the full frequency sum and the integral used for separation.
-/

open Goldbach.Dyadic2k.HighModulus MeasureTheory Filter
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.Rates

def amp (l τ v : ℝ) : ℂ :=
  ((l⁻¹ : ℝ) : ℂ) * 𝓕 (Move.G : ℝ → ℂ) (v/l) * crossCuspExp (v*τ/l)

theorem amp_decay (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ l ∈ Set.Icc (1/4:ℝ) 16, ∀ τ v : ℝ,
      ‖amp l τ v‖ ≤ C / (1 + |v|)^k := by
  obtain ⟨C,hC,h⟩ := Separate.weight_bound Move.G k
  refine ⟨C,hC,?_⟩
  intro l hl τ v
  have hs (x : ℝ) : ‖crossCuspExp x‖ = 1 := by
    rw [crossCuspExp, show 2 * ↑Real.pi * Complex.I * (x:ℂ) =
        (↑(2*Real.pi*x) : ℂ)*Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [amp,norm_mul,hs,mul_one]
  exact h _ hl _

theorem kernel_integrable : Integrable (fun x : ℝ => ((1+|x|)^2)⁻¹) := by
  have h : Integrable (fun x : ℝ => (1+‖x‖)^(-(2:ℝ))) :=
    integrable_one_add_norm (by norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs,Real.rpow_neg (by positivity : 0 ≤ 1+|x|),
    Real.rpow_two]

private theorem weighted_tsum {W : ℤ → ℝ → ℂ}
    (hW : ∀ j, Integrable (W j)) {D : ℝ}
    (hb : ∀ j x, ‖W j x‖ ≤ (|(j:ℝ)|^2)⁻¹ * (D * ((1+|x|)^2)⁻¹)) :
    Integrable (fun v => ∑' j, W j v) ∧
      (∑' j, ∫ v, W j v) = ∫ v, ∑' j, W j v := by
  let f := fun j : ℤ => (|(j:ℝ)|^2)⁻¹
  have hs : Summable f := by
    convert Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2) using 1
    ext j
    unfold f
    rw [Real.rpow_neg (abs_nonneg _)]
    norm_cast
  let g := fun x : ℝ => D * ((1+|x|)^2)⁻¹
  have hm : ∀ j, AEStronglyMeasurable (W j) := fun j => (hW j).1
  have hn v : Summable fun j => ‖W j v‖ :=
    (hs.mul_right (g v)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hb j v)
  have hi := (kernel_integrable.const_mul D).const_mul (∑' j, f j)
  refine ⟨hi.mono' (.tsum hm) (Eventually.of_forall fun v => ?_),?_⟩
  · refine (norm_tsum_le_tsum_norm (hn v)).trans ?_
    exact ((hn v).tsum_le_tsum (fun j => hb j v) (hs.mul_right (g v))).trans_eq tsum_mul_right
  · refine (hasSum_integral_of_dominated_convergence (fun j v => f j * g v) hm
      (fun j => Eventually.of_forall (hb j)) (Eventually.of_forall fun v => hs.mul_right (g v))
      ?_ (Eventually.of_forall fun v => (hn v).of_norm.hasSum)).tsum_eq
    simp_rw [tsum_mul_right]
    exact hi

variable {l τ d B : ℝ}

private theorem pulse_integral (hl : l ∈ Set.Icc (1/4:ℝ) 16)
    (hd : d ∈ Set.Icc (1:ℝ) 2) (hB : 0 < B)
    (w : ℤ → ℂ) (hw : ∀ j, ‖w j‖ = 1) :
    let F := fun j : ℤ => fun v : ℝ =>
      if j = 0 then (0:ℂ) else amp l τ v *
        (𝓕 (Separate.test (v*d) : ℝ → ℂ) ((j:ℝ)/B) * w j)
    Integrable (fun v => ∑' j, F j v) ∧
      (∑' j, ∫ v, F j v) = ∫ v, ∑' j, F j v := by
  obtain ⟨C,hC,h⟩ := amp_decay 4
  obtain ⟨D,hD,g⟩ := Separate.test_decay
  have hl' : 0 < l := by linarith [hl.1]
  intro F
  refine weighted_tsum (D:=C*D*B^2) ?_ ?_
  · intro j
    by_cases hj : j = 0
    · simp [F,hj]
    simp only [F,ite_eq_right hj,← mul_assoc]
    exact (Separate.separate_integrable Move.G hl' τ d B j).mul_const (w j)
  · intro j v
    by_cases hj : j = 0
    · rw [show F j v = 0 from ite_eq_left hj,norm_zero]; positivity
    have hp : 0 < |(j:ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
    simp only [F,ite_eq_right hj]
    rw [norm_mul,norm_mul,hw,mul_one]
    refine (mul_le_mul (h l hl τ v) (g d hd.1 hd.2 v ((j:ℝ)/B))
      (norm_nonneg _) (by positivity)).trans ?_
    rw [abs_div,abs_of_pos hB]
    refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity)
        (by positivity : 0 < (|(j:ℝ)|/B)^2)
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 2))
      (by positivity : 0 ≤ C / (1+|v|)^4)).trans_eq ?_
    field_simp

theorem pulse_transform (hl : l ∈ Set.Icc (1/4:ℝ) 16)
    (hτ : τ ∈ Set.Icc (2002/1000:ℝ) (10^7))
    (hd : d ∈ Set.Icc (1:ℝ) 2) (hB : 0 < B)
    (w : ℤ → ℂ) (hw : ∀ j, ‖w j‖ = 1) :
    let F := fun v : ℝ => amp l τ v * (∑' j : ℤ, if j = 0 then 0 else
      𝓕 (Separate.test (v*d) : ℝ → ℂ) ((j:ℝ)/B) * w j)
    Integrable F ∧
      (∑' j : ℤ, if j = 0 then 0 else
        (((B*l*d : ℝ)⁻¹ : ℝ) : ℂ) * 𝓕 (Move.G : ℝ → ℂ) ((j:ℝ)/(B*l*d)) *
          (w j * crossCuspExp ((j:ℝ)*τ/(B*l*d)))) =
      ((B⁻¹ : ℝ) : ℂ) * ∫ v, F v := by
  intro F
  have h := pulse_integral (τ:=τ) hl hd hB w hw
  let A := fun j : ℤ => fun v : ℝ =>
    if j = 0 then (0:ℂ) else amp l τ v *
      (𝓕 (Separate.test (v*d) : ℝ → ℂ) ((j:ℝ)/B) * w j)
  have hf : F = fun v => ∑' j, A j v := by
    funext v
    unfold F
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    by_cases hj : j = 0 <;> simp [hj,A]
  rw [hf]
  refine ⟨h.1,?_⟩
  have he : (∑' j, ∫ v, A j v) = ∫ v, ∑' j, A j v := h.2
  rw [← he,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  by_cases hj : j = 0
  · simp [A,hj]
  simp only [A,ite_eq_right hj]
  rw [mul_comm (w j),← mul_assoc,
    Separate.separate Move.G Move.G_support hl.1 hl.2 hτ.1 hτ.2 hd.1 hd.2 hB j]
  simp only [← mul_assoc,amp,integral_mul_const]

end BB.SW613.Rates

end

end

/- MomentEntry -/
section

/-! The exact nonzero component of a pair of congruences. -/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset MeasureTheory
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.Rates

def entry (L M : ℕ) (p : R3Outer) (u d : ℕ) :=
  if (p.n*p.w).Coprime (u*d) then
    r5Sharp L 1 1 one_pos (r5MS M) Move.G M p (u*d,1) -
      r5Zero 1 Move.G M p (u*d,1)
  else 0

def dil (Q R K : ℕ) (p : R3Outer) (u : ℕ) :=
  (p.q:ℝ)*p.w*u*K / ((Q:ℝ)*R^2)

def center (L M : ℕ) (p : R3Outer) := (L:ℝ)/((M:ℝ)*p.n)

def width (M Q R : ℕ) := (Q:ℝ)*R^2/M

variable {t : ℤ} {p : R3Outer} {L M N Q R A K H u d : ℕ}

lemma width_pos (h : Fit H M N Q R A K) : 0 < width M Q R := by
  have := h.mp
  have := h.qp
  have := h.rp
  unfold width
  positivity

lemma dil_mem (h : Fit H M N Q R A K)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (r4Band Q) (Ioc N (2*N))
      (Icc R (2*R)) p)
    (hu : u ∈ Icc A (2*A)) : dil Q R K p u ∈ Set.Icc (1/4:ℝ) 16 := by
  have hq := h.qp
  have hr := h.rp
  obtain ⟨hq₁,hq₂⟩ := mem_Ico.mp (mem_filter.mp hp.hq).1
  obtain ⟨hw₁,hw₂⟩ := mem_Icc.mp hp.hw
  obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
  unfold dil
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hh : Q*R^2 ≤ p.q*p.w*u*K*4 := by
      calc
        _ = Q*R*R := by ring
        _ ≤ p.q*p.w*(4*A*K) := Nat.mul_le_mul (Nat.mul_le_mul hq₁ hw₁) h.ad.1
        _ ≤ p.q*p.w*(4*u*K) := by gcongr
        _ = _ := by ring
    exact_mod_cast hh
  · rw [div_le_iff₀ (by positivity)]
    have hh : p.q*p.w*u*K ≤ 16*(Q*R^2) := by
      calc
        _ ≤ (2*Q)*(2*R)*(2*A)*K := by gcongr
        _ = 8*Q*R*(A*K) := by ring
        _ ≤ 8*Q*R*(2*R) := Nat.mul_le_mul_left _ h.ad.2
        _ = _ := by ring
    exact_mod_cast hh

lemma center_mem (h : Fit H M N Q R A K) (hl : L ≤ H)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (r4Band Q) (Ioc N (2*N))
      (Icc R (2*R)) p)
    (ha : 2002*M*p.n ≤ 1000*L) :
    center L M p ∈ Set.Icc (2002/1000:ℝ) (10^7) := by
  have hm := h.mp
  have hn := hp.posn
  unfold center
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc,mul_comm (L:ℝ)]
    exact_mod_cast ha
  · rw [div_le_iff₀ (by positivity),← mul_assoc]
    have hN := (mem_Ioc.mp hp.hn).1
    exact_mod_cast hl.trans (h.ml.trans (Nat.mul_le_mul_left _ hN.le))

private theorem sharp_eq (h : Fit H M N Q R A K)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (r4Band Q) (Ioc N (2*N))
      (Icc R (2*R)) p)
    (hu : 0 < u) (hd : 0 < d) (hc : (p.n*p.w).Coprime (u*d)) :
    entry L M p u d =
      ∑' j : ℤ, if j = 0 then 0 else r5First L 1 1 t Move.G M p (u*d,1) j := by
  have hq : 0 < p.q := h.qp.trans_le (mem_Ico.mp (mem_filter.mp hp.hq).1).1
  have hpr := Nat.mul_pos hu hd
  have hm : 0 < (M:ℝ) := by exact_mod_cast h.mp
  have hx : 0 < r5Length 1 (M:ℝ) p (u*d, 1) := by
    have hw := hp.posw
    simp only [r5Length]
    positivity
  have hs : Summable (r5First L 1 1 t Move.G M p (u*d,1)) := by
    refine Summable.of_norm_bounded (summable_schwartz_fourier_scaled Move.G hx).norm ?_
    intro j
    simp only [r5First,norm_mul,r5_phase_norm,mul_one,le_refl]
  rw [entry,ite_eq_left hc,
    r5_sharp_joint hp one_pos one_pos hq L (u*d,1)
      ⟨hpr,one_pos,Nat.coprime_one_right _⟩ ⟨hc,Nat.coprime_one_right _⟩
      Move.G hm (r5MS M) (Move.sample_support h.mp),
    hs.tsum_eq_add_tsum_ite 0, r5_first_zero, add_sub_cancel_left]

theorem entry_integral (h : Fit H M N Q R A K) (hl : L ≤ H)
    (hp : R3Admissible 1 1 t (Icc 1 (N/Q)) (r4Band Q) (Ioc N (2*N))
      (Icc R (2*R)) p)
    (ha : 2002*M*p.n ≤ 1000*L) (hu : u ∈ Icc A (2*A)) (hd : K ≤ d ∧ d ≤ 2*K) :
    let W := fun v => amp (dil Q R K p u) (center L M p) v *
      pulse L K t v (width M Q R) p.f (p.b*u) (p.n*p.w) d
    Integrable W ∧ entry L M p u d = ((width M Q R)⁻¹:ℝ) * ∫ v, W v := by
  intro W
  have hc : (p.b*u*d).Coprime (p.n*p.w) ↔ (p.n*p.w).Coprime (u*d) := by
    rw [Nat.coprime_comm,mul_assoc,Nat.coprime_mul_iff_right]
    exact and_iff_right (r3_outer_coprime hp)
  by_cases hz : (p.n*p.w).Coprime (u*d)
  swap
  · have hn := mt hc.mp hz
    simp [W,pulse,hn,entry,hz]
  have hk : (0:ℝ) < K := by exact_mod_cast h.kp
  have hd' : (d:ℝ)/K ∈ Set.Icc (1:ℝ) 2 :=
    ⟨(one_le_div hk).2 (by exact_mod_cast hd.1),
      (div_le_iff₀ hk).2 (by exact_mod_cast hd.2)⟩
  let w : ℤ → ℂ := fun j => dispersionInversePhase (p.n*p.w) ((L:ℤ)*t*p.f*j) (p.b*u*d)
  have htv := pulse_transform (dil_mem h hp hu) (center_mem h hl hp ha) hd' (width_pos h)
    w (fun _ => r3_norm_phase _ _ _)
  have hu' := h.ap.trans_le (mem_Icc.mp hu).1
  have hd'' := h.kp.trans_le hd.1
  simp only [W,pulse,ite_eq_left (hc.mpr hz)]
  refine ⟨htv.1,?_⟩
  rw [sharp_eq h hp hu' hd'' hz]
  refine Eq.trans ?_ htv.2
  apply tsum_congr
  intro j
  have hq := h.qp
  have hr := h.rp
  have hm := h.mp
  have hx : r5Length 1 (M:ℝ) p (u*d,1) =
      width M Q R * dil Q R K p u * ((d:ℝ)/K) := by
    simp only [r5Length,width,dil,Nat.cast_mul,Nat.cast_one]
    field_simp
  have hn := hp.posn
  have hpq : 0 < p.q := h.qp.trans_le (mem_Ico.mp (mem_filter.mp hp.hq).1).1
  have hpw := hp.posw
  have hy : ((j:ℝ)*center L M p)/(width M Q R * dil Q R K p u * ((d:ℝ)/K)) =
      (L:ℝ)*j/((p.q:ℝ)*((u:ℝ)*d)*p.w*p.n) := by
    rw [← hx]
    simp only [r5Length,center,Nat.cast_mul,Nat.cast_one]
    field_simp
  rw [hy]
  simp only [r5First,r5Phase,R3Outer.v,hx,w,Nat.cast_one,mul_one,
    Nat.cast_mul,mul_assoc]

end BB.SW613.Rates

end

end

/- MomentEnergy -/
section

/-! Pass a common outer majorant across the integral of the full frequency sum. -/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset MeasureTheory Filter
noncomputable section
namespace BB.SW613.Rates

private lemma integrate_entries {ι κ : Type} (S : Finset ι) (P : Finset κ) (B : ℂ)
    (e : ι → κ → ℂ) (a : ι → ℂ) (b : κ → ℂ)
    (f : ι → ℝ → ℂ) (g : ι → κ → ℝ → ℂ)
    (h : ∀ z ∈ S, ∀ d ∈ P, Integrable (fun v => f z v * g z d v) ∧
      e z d = B * ∫ v, f z v * g z d v) :
    (∑ z ∈ S, a z * ∑ d ∈ P, b d * e z d) =
      B * ∫ v, ∑ z ∈ S, a z * f z v * ∑ d ∈ P, b d * g z d v := by
  let F := fun (z : ι) (d : κ) v => a z * b d * (f z v * g z d v)
  have hF (z) (hz : z ∈ S) (d) (hd : d ∈ P) : Integrable (F z d) :=
    (h z hz d hd).1.const_mul _
  have hh (z : ι) (v : ℝ) :
      a z * f z v * (∑ d ∈ P, b d * g z d v) = ∑ d ∈ P, F z d v := by
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    unfold F
    ring
  simp_rw [hh]
  rw [integral_finsetSum S (f := fun z v => ∑ d ∈ P, F z d v)
    (fun z hz => integrable_finsetSum P (hF z hz)), mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [integral_finsetSum P (hF z hz), mul_sum, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  unfold F
  rw [(h z hz d hd).2, integral_const_mul]
  ring

def EnergyAt (m : ℕ) (D : ℝ) : Prop :=
  ∀ {H M N Q R A K L : ℕ} {t : ℤ} {S : Finset R3Outer} {U P : Finset ℕ},
    Fit H M N Q R A K → H ≤ 2*L → L ≤ H → MomentAt H m → (t = 1 ∨ t = -1) →
    (∀ p ∈ S, R3Admissible 1 1 t (Icc 1 (N/Q)) (r4Band Q)
      (Ioc N (2*N)) (Icc R (2*R)) p) →
    (∀ p ∈ S, 2002*M*p.n ≤ 1000*L) → U ⊆ Icc A (2*A) →
    (∀ n ∈ Ioc (N*A) (4*(N*A)), 0 < n ∧ n ≤ 4*H^2) →
    (∀ c ∈ Icc (N*R) (4*(N*R)), 0 < c ∧ c ≤ 4*H^2) →
    (∀ p ∈ S, ∀ u ∈ U,
      p.b*u ∈ Ioc (N*A) (4*(N*A)) ∧ p.n*p.w ∈ Icc (N*R) (4*(N*R))) →
    (∀ d ∈ P, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
    ∀ {a : Outer → ℂ} {b : ℕ → ℂ} {α β : ℝ}, 0 ≤ α → 0 < β →
    (∀ z ∈ S ×ˢ U, ‖a z‖ ≤ α) → (∀ d ∈ P, ‖b d‖ ≤ β) →
    ‖∑ z ∈ S ×ˢ U, a z * ∑ d ∈ P, b d * entry L M z.1 z.2 d‖ ≤
      (width M Q R)⁻¹ * (α * β * budget H N Q R A K * D)

theorem energy_at (m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ EnergyAt m D := by
  obtain ⟨C,hC,hbnd⟩ := amp_decay (m+2)
  refine ⟨C * ∫ v : ℝ, ((1+|v|)^2)⁻¹,
    mul_nonneg hC.le (integral_nonneg fun _ => by positivity), ?_⟩
  intro H M N Q R A K L t S U P h hL hl hM ht hs hx hu hn hc hi hp a b α β hα hβ ha hb
  let f (z : Outer) := amp (dil Q R K z.1 z.2) (center L M z.1)
  let g (z : Outer) (d : ℕ) (v : ℝ) :=
    pulse L K t v (width M Q R) z.1.f (z.1.b*z.2) (z.1.n*z.1.w) d
  have he (z : Outer) (hz : z ∈ S ×ˢ U) (d : ℕ) (hd : d ∈ P) :=
    entry_integral h hl (hs _ (mem_product.mp hz).1) (hx _ (mem_product.mp hz).1)
      (hu (mem_product.mp hz).2) (d := d) ⟨(hp d hd).1,(hp d hd).2.1⟩
  rw [integrate_entries (S ×ˢ U) P ((width M Q R)⁻¹:ℝ)
    (fun z d => entry L M z.1 z.2 d) a b f g he, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (width_pos h))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (width_pos h).le)
  refine le_trans (norm_integral_le_of_norm_le
    (kernel_integrable.const_mul (α * β * budget H N Q R A K * C)) ?_) ?_
  swap
  · rw [integral_const_mul,mul_assoc]
  · apply Eventually.of_forall
    intro v
    let a' := fun z => a z * f z v
    have ha' : ∀ z ∈ S ×ˢ U, ‖a' z‖ ≤ α * (C / (1+|v|)^(m+2)) := by
      intro z hz
      rw [show a' z = a z * f z v from rfl, norm_mul]
      exact mul_le_mul (ha z hz) (hbnd _
        (dil_mem h (hs _ (mem_product.mp hz).1) (hu (mem_product.mp hz).2)) _ _)
        (norm_nonneg _) hα
    refine (outer_cs h hL hl hM ht hs hu hn hc hi hp v (by positivity) hβ ha' hb).trans ?_
    rw [pow_add]
    have hv : 0 < 1+|v| := by positivity
    apply le_of_eq
    field_simp

end BB.SW613.Rates

end

end

/- MomentCut -/
section

/-!
The product cutoff is retained when the coefficient is split, and then separated
by the modulus cutoff lemma. Adapted from RoughSemiprimeJointTenth.OuterAverages,
5612b251809fbc85ad69ce026046599dcc768c52, Apache-2.0.
-/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset WangS1 WangS1.Phase
open scoped Classical
noncomputable section
namespace BB.SW613.Rates

variable {x : Block} (y : Factor x) {A K J : ℕ} {t : ℤ}

def support (x : Block) (t : ℤ) := (x.branch t).filter (fun p => x.A p.n ≠ 0)

def sliceWeight (g b : ℕ → ℂ) (z : Outer × ℕ) : ℂ :=
  x.outer g z.1.1.original * y.a z.1.2 *
    (y.b z.2 * Factor.second x b 1) * entry x.L x.M z.1.1 z.1.2 z.2

private def delta (x : Block) (p : R3Outer) (r : ℕ × ℕ) :=
  r5Sharp x.L x.d x.e x.he (r5MS x.M) Move.G x.M p r - r5Zero x.d Move.G x.M p r

private lemma factor_delta (he : x.e = 1) (p : R3Outer) (u d : ℕ) (b : ℕ → ℂ) :
    (if Factor.allowed (x:=x) p (u*d) 1 then Factor.second x b 1 * delta x p (u*d,1)
      else 0) = Factor.second x b 1 * entry x.L x.M p u d := by
  by_cases h : (p.n*p.w).Coprime (u*d)
  · have ha : Factor.allowed (x:=x) p (u*d) 1 :=
      ⟨Nat.coprime_one_left _, h, Nat.coprime_one_right _, Nat.coprime_one_right _⟩
    rw [ite_eq_left ha,entry,ite_eq_left h]
    simp only [delta,x.hd,he]
  · have ha : ¬ Factor.allowed (x:=x) p (u*d) 1 := fun h' => h h'.2.1
    rw [ite_eq_right ha,entry,ite_eq_right h,mul_zero]

lemma residual_eq (he : x.e = 1) (hr : (r4Band x.R).Nonempty) (hts : x.ts = {1})
    (g b : ℕ → ℂ) :
    Move.residual x g b t =
      ∑ z ∈ (x.branch t ×ˢ y.U) ×ˢ y.V, sliceWeight y g b z *
        (if x.R ≤ z.1.2*z.2 ∧ z.1.2*z.2 < 2*x.R then 1 else 0) := by
  simp only [Move.residual, Move.jResidual, r5Paired, ← sum_sub_distrib, ← mul_sub]
  change (∑ p ∈ x.branch t, x.outer g p.original *
    ∑ r ∈ r5Mask p x.right, x.inner b r * delta x p r) = _
  rw [sum_product,sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [Factor.right_sum x p b (delta x p), y.factor_sum hr, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [hts,sum_singleton,factor_delta he]
  unfold Factor.cut sliceWeight
  dsimp only
  split_ifs <;> ring

lemma slice_sum (g b k l : ℕ → ℂ) :
    (∑ z ∈ (x.branch t ×ˢ y.U) ×ˢ y.V, sliceWeight y g b z * k z.1.2 * l z.2) =
      ∑ z ∈ support x t ×ˢ y.U, y.outCoef g k z *
        ∑ d ∈ y.V, y.inCoef b l (d,1) * entry x.L x.M z.1 z.2 d := by
  rw [sum_product]
  symm
  refine Eq.trans (sum_subset (s₂ := x.branch t ×ˢ y.U)
    (product_subset_product (filter_subset _ _) (Subset.refl _)) ?_) ?_
  · intro z hz hne
    obtain ⟨hp,hu⟩ := mem_product.mp hz
    have h₀ : x.A z.1.n = 0 := by
      by_contra hh
      exact hne (mem_product.mpr ⟨mem_filter.mpr ⟨hp,hh⟩,hu⟩)
    simp [Factor.outCoef,Block.outer,R3Outer.original,h₀]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold Factor.outCoef Factor.inCoef sliceWeight
  dsimp only
  ring

lemma residual_bound (w : y.Split A K J) (he : x.e = 1)
    (hr : (r4Band x.R).Nonempty) (hts : x.ts = {1})
    (hR : 1 ≤ x.R) (hle : 2*x.R ≤ x.H) (hlog : 1 ≤ Real.log x.H)
    (g b : ℕ → ℂ) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ k l : ℕ → ℂ, (∀ m, ‖k m‖ ≤ 1) → (∀ m, ‖l m‖ ≤ 1) →
      ‖∑ z ∈ support x t ×ˢ y.U, y.outCoef g k z *
        ∑ d ∈ y.V, y.inCoef b l (d,1) * entry x.L x.M z.1 z.2 d‖ ≤ D) :
    ‖Move.residual x g b t‖ ≤ 120 * Real.log x.H * D := by
  have hH : 1 < (x.H:ℝ) := by exact_mod_cast (show 1 < x.H by omega)
  rw [residual_eq y he hr hts]
  refine remove_band _ (fun z : Outer × ℕ => z.1.2) (fun z => z.2)
    (sliceWeight y g b) hR hle hH hlog le_rfl ?_ hD ?_
  · intro z hz
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    have ha := (mem_product.mp hp).2
    exact ⟨(y.tags _ ha).1.1,(w.tag _ ha).2.2,(y.cols _ hq).1.1,(w.col _ hq).2.2⟩
  · intro k l hk hl
    rw [slice_sum y g b k l]
    exact hb k l hk hl

end BB.SW613.Rates

end

end

/- MomentBranch -/
section

/-!
A compatible pair produces a nonzero signed frequency. We use the actual length
of its interval, not an upper endpoint, to bound that frequency. The coefficient
estimates use the coordinate inequalities of PortWangSieveS1BaseCountLowerPremise
and RoughSemiprimeJointTenth.OuterAverages (Apache-2.0).
-/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset WangS1 WangS1.Phase
open scoped Classical
noncomputable section
namespace BB.SW613.Rates

variable {x : Block} {y : Factor x} {A K J : ℕ} {t : ℤ} {g b k l : ℕ → ℂ}

lemma branch_admissible (hn : 0 < x.N) (hq : 0 < x.Q)
    (he : x.e = 1) (hw : x.W = x.R) (p : R3Outer) (hp : p ∈ x.branch t) :
    R3Admissible 1 1 t (Icc 1 (x.N / x.Q)) (r4Band x.Q)
      (Ioc x.N (2*x.N)) (Icc x.R (2*x.R)) p := by
  have ho : ∀ u ∈ x.left, R5Original x.d x.e (2*x.N) (r4Band x.Q)
      (Ioc x.N (2*x.N)) (Icc x.W (2*x.W)) u := by
    intro u hu
    obtain ⟨⟨h₁,h₂,h₃,h₄⟩,haux,_,_,_,_,_,hmod,hc,hcw⟩ := Block.left_iff.mp hu
    exact ⟨(mem_filter.mp h₁).1,h₂,(mem_filter.mp h₄).1,
      (mem_filter.mp (mem_filter.mp h₁).1).2.1.pos,Nat.lt_of_le_of_lt hn (mem_Ioc.mp h₂).1,
      (mem_filter.mp h₄).2.2.1.pos,(mem_Ioc.mp h₂).2,(mem_Ioc.mp h₃).2,hc,hcw.symm,haux,hmod⟩
  have h₀ : 0 < x.d := by rw [x.hd]; exact one_pos
  have hf (u) (hu : u ∈ x.left) : 2*x.N ≤ u.q*x.d*x.e*(2*x.N) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (ho u hu).posq h₀) x.he)
  have hr := r5_branch_admissible h₀ x.he ho hf t p hp
  rw [x.hd,he,hw] at hr
  refine ⟨mem_Icc.mpr ⟨hr.posf,?_⟩,hr.hq,hr.hn,hr.hw,hr.posf,hr.posn,hr.posw,hr.cop,
    hr.copw,hr.eq⟩
  have heq := congrArg Int.natAbs hr.eq
  have ht : t.natAbs = 1 := by
    obtain ⟨u,hu,_⟩ := mem_image.mp hp
    rw [← (mem_filter.mp hu).2]
    unfold R5Pair.sign
    split <;> simp
  simp only [Int.natAbs_mul,Int.natAbs_natCast,ht,one_mul] at heq
  have h₁ := mem_Ioc.mp hr.hn
  have h₂ := mem_Ioc.mp (Block.bounds hp).2.1
  rw [Nat.le_div_iff_mul_le hq,mul_comm]
  exact (Nat.mul_le_mul_right p.f (mem_Ico.mp (mem_filter.mp hr.hq).1).1).trans
    (by rw [← heq]; omega)

lemma branch_box (hw : x.W = x.R) (hA : 0 < A) (p : R3Outer) (hp : p ∈ x.branch t)
    {u : ℕ} (hu : u ∈ Icc A (2*A)) : p.b*u ∈ Ioc (x.N*A) (4*(x.N*A)) ∧
    p.n*p.w ∈ Icc (x.N*x.R) (4*(x.N*x.R)) := by
  obtain ⟨hc,hb,_⟩ := Block.bounds hp
  rw [hw] at hc
  have hb' := mem_Ioc.mp hb
  have hu' := mem_Icc.mp hu
  exact ⟨mem_Ioc.mpr ⟨(Nat.mul_lt_mul_of_pos_right hb'.1 hA).trans_le
    (Nat.mul_le_mul_left _ hu'.1),(Nat.mul_le_mul hb'.2 hu'.2).trans_eq (by ring)⟩,
    mem_Icc.mpr ⟨(mem_Ico.mp hc).1,Nat.le_of_lt_succ (mem_Ico.mp hc).2⟩⟩

lemma out_weight (s : y.Split A K J)
    (hc : ∀ n ∈ Ioc x.N (2*x.N), |x.A n| ≤ r5DispU x.H x.N)
    (hw : ∀ i ∈ x.ws, |x.a i| ≤ r5DispV J x.D x.R)
    (hg : ∀ m, ‖g m‖ ≤ 1) (hk : ∀ m, ‖k m‖ ≤ 1)
    (z : Outer) (hz : z ∈ support x t ×ˢ y.U) :
    ‖y.outCoef g k z‖ ≤ Factor.α x J := by
  obtain ⟨hp,hu⟩ := mem_product.mp hz
  obtain ⟨_,hn,hb,hv⟩ := (Block.left_iff.mp (Block.original (mem_filter.mp hp).1)).1
  have h₁ : 0 < r5DispU x.H x.N := by unfold r5DispU; positivity
  have h₂ : 0 < r5DispV J x.D x.R := by unfold r5DispV; positivity
  have h₀ : ‖x.outer g z.1.original‖ ≤ r5DispU x.H x.N ^ 2 * r5DispV J x.D x.R := by
    rw [Block.outer,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans ?_
    simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ((mul_le_mul (hc _ hn) (hc _ hb) (abs_nonneg _) h₁.le).trans_eq
      (sq _).symm) (hw _ hv) (abs_nonneg _) (sq_nonneg _)
  rw [Factor.outCoef,norm_mul,norm_mul]
  refine (mul_le_of_le_one_right (by positivity) (hk _)).trans ?_
  exact (mul_le_mul h₀ (s.a _ hu) (norm_nonneg _) (by positivity)).trans_eq
    (by unfold Factor.α; ring)

lemma in_weight (s : y.Split A K J)
    (ht : |x.b 1| ≤ r5DispV J x.D x.R)
    (hb : ∀ m, ‖b m‖ ≤ 1) (hl : ∀ m, ‖l m‖ ≤ 1)
    (d : ℕ) (hd : d ∈ y.V) :
    ‖y.inCoef b l (d,1)‖ ≤ Factor.β x J := by
  have hv : 0 ≤ r5DispV J x.D x.R := by unfold r5DispV; positivity
  rw [Factor.inCoef,norm_mul,norm_mul,Factor.second,norm_mul,norm_star,Complex.norm_real,
    Real.norm_eq_abs,Factor.β,sq]
  refine (mul_le_of_le_one_right (by positivity) (hl _)).trans ?_
  exact mul_le_mul (s.b _ hd) ((mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans ht)
    (by positivity) hv

end BB.SW613.Rates

end

end

/- MomentGood -/
section

/-!
Two applications of product cutoff separation enclose the estimate on the
whole frequency sum. The signed split follows the organization of
PortWangSieveS2SecondCutoffBaseLower.SpectralMoment, Apache-2.0.
-/

open Goldbach.Dyadic2k.HighModulus JointTenth.Exchange Finset WangS1 WangS1.Phase
open scoped Classical
noncomputable section
namespace BB.SW613.Rates

variable {x : Block} {y : Factor x} {A K J m : ℕ} {D : ℝ}

lemma price_nn (H M N Q R A K J : ℕ) (hD : 0 ≤ D) : 0 ≤ price H M N Q R A K J D := by
  unfold price
  positivity

lemma residual_live (h : Fit x.H x.M x.N x.Q x.R A K)
    (s : y.Split A K J) (hW : x.W = x.R) (hd : x.D = 1) (he : x.e = 1)
    (hR : 2*x.R ≤ x.H) (hL : x.H ≤ 2*x.L) (hl : x.L ≤ x.H)
    (hlog : 1 ≤ Real.log x.H) (hr : (r4Band x.R).Nonempty) (hts : x.ts = {1})
    (hc : ∀ n ∈ Ioc x.N (2*x.N), |x.A n| ≤ r5DispU x.H x.N)
    (hw : ∀ i ∈ x.ws, |x.a i| ≤ r5DispV J x.D x.R)
    (hv : ∀ i ∈ x.ts, |x.b i| ≤ r5DispV J x.D x.R)
    (hx : ∀ n, x.A n ≠ 0 → 2002*x.M*n ≤ 1000*x.L)
    (hsq : ∀ d ∈ y.V, Squarefree d)
    (hD : 0 ≤ D) (hE : EnergyAt m D) (hM : MomentAt x.H m)
    {t : ℤ} (ht : t = 1 ∨ t = -1) {g b : ℕ → ℂ}
    (hg : ∀ n, ‖g n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    ‖Move.residual x g b t‖ ≤ 120 * Real.log x.H * price x.H x.M x.N x.Q x.R A K J D := by
  refine residual_bound y s he hr hts h.rp hR hlog g b (price_nn _ _ _ _ _ _ _ _ hD) ?_
  intro k l hk hj
  have hN : x.N ≤ x.H := (Nat.le_mul_of_pos_left _ h.mp).trans h.mu
  have hA : A ≤ x.H := (Nat.le_mul_of_pos_right _ h.kp).trans (h.ad.2.trans hR)
  have hn (n) (hn : n ∈ Ioc (x.N*A) (4*(x.N*A))) : 0 < n ∧ n ≤ 4*x.H^2 := by
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    rw [sq]
    exact ⟨Nat.zero_lt_of_lt hn₁,hn₂.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN hA))⟩
  have hz (c) (hc : c ∈ Icc (x.N*x.R) (4*(x.N*x.R))) : 0 < c ∧ c ≤ 4*x.H^2 := by
    obtain ⟨hc₁,hc₂⟩ := mem_Icc.mp hc
    rw [sq]
    exact ⟨(Nat.mul_pos h.np h.rp).trans_le hc₁,
      hc₂.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN (by omega)))⟩
  have hu : y.U ⊆ Icc A (2*A) := fun _ ha => mem_Icc.mpr ⟨(s.tag _ ha).1,(s.tag _ ha).2.1⟩
  have hout := out_weight (t:=t) s hc hw hg hk
  have hin := in_weight s (hv 1 (by simp [hts])) hb hj
  refine (hE h hL hl hM ht
    (fun p hp => branch_admissible h.np h.qp he hW p (mem_filter.mp hp).1)
    (fun p hp => hx p.n (mem_filter.mp hp).2) hu hn hz
    (fun p hp _ ha => branch_box hW h.ap p (mem_filter.mp hp).1 (hu ha))
    (fun d h₁ => ⟨(s.col _ h₁).1,(s.col _ h₁).2.1,(y.cols _ h₁).2.1,
      (y.cols _ h₁).2.2.1,hsq d h₁⟩) (Factor.α_pos x J).le (Factor.β_pos x J)
    hout hin).trans_eq ?_
  unfold Factor.α Factor.β
  rw [hd]
  rfl

private lemma live_of_right (hT : x.T = 1) (h : x.right.Nonempty) :
    (r4Band x.R).Nonempty ∧ x.ts = {1} := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨hr₁,hr₂⟩ := (Block.right_iff.mp hr).1
  have hh (n) (hn : n ∈ x.ts) : n = 1 := by
    obtain ⟨hn,_,⟨m,hm⟩,_⟩ := mem_filter.mp hn
    rw [hT] at hn
    have := mem_Icc.mp hn
    omega
  refine ⟨⟨r.1,(mem_filter.mp hr₁).1⟩,?_⟩
  ext i
  rw [mem_singleton]
  exact ⟨hh i, fun h => by rw [h,← hh _ hr₂]; exact hr₂⟩

theorem block_bound (h : Fit x.H x.M x.N x.Q x.R A K)
    (s : y.Split A K J) (hW : x.W = x.R) (hT : x.T = 1) (hd : x.D = 1) (he : x.e = 1)
    (hR : 2*x.R ≤ x.H) (hL : x.H ≤ 2*x.L) (hl : x.L ≤ x.H) (hlog : 1 ≤ Real.log x.H)
    (hc : ∀ n ∈ Ioc x.N (2*x.N), |x.A n| ≤ r5DispU x.H x.N)
    (hw : ∀ i ∈ x.ws, |x.a i| ≤ r5DispV J x.D x.R)
    (hv : ∀ i ∈ x.ts, |x.b i| ≤ r5DispV J x.D x.R)
    (hx : ∀ n, x.A n ≠ 0 → 2002*x.M*n ≤ 1000*x.L)
    (hsq : ∀ d ∈ y.V, Squarefree d)
    (hD : 0 ≤ D) (hE : EnergyAt m D) (hM : MomentAt x.H m) :
    ‖∑ q ∈ x.js, r5Pairs x.H x.N x.R q x.d x.e x.A x.ell (Move.goodJJ x.L x.M (q*x.d))‖ ≤
      120 * Real.log x.H * (2 * (120 * Real.log x.H * price x.H x.M x.N x.Q x.R A K J D)) := by
  have hC := price_nn x.H x.M x.N x.Q x.R A K J hD
  have hlog' : 0 < Real.log x.H := zero_lt_one.trans_le hlog
  rw [Move.reindex]
  by_cases hr : x.right.Nonempty
  swap
  · have hd₀ : x.dom = ∅ := by simp [Block.dom,not_nonempty_iff_eq_empty.mp hr]
    rw [hd₀,sum_empty,norm_zero]
    positivity
  obtain ⟨hb,hts⟩ := live_of_right hT hr
  have hH : 1 < (x.H:ℝ) := by exact_mod_cast (show 1 < x.H by have := h.rp; omega)
  refine remove_band x.dom (fun z => z.1.w) (fun z => z.2.2) (Move.item x) h.rp hR
    hH hlog le_rfl ?_ (by positivity) ?_
  · intro z hz
    obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hz).1
    have hw := (mem_filter.mp (Block.left_iff.mp hl).1.2.2.2).2
    have ht := (mem_filter.mp (Block.right_iff.mp hr).1.2).2
    exact ⟨hw.2.1.pos,hw.1.le.trans hR,ht.2.1.pos,ht.1.le.trans hR⟩
  · intro g b hg hj
    rw [Move.signed,two_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (residual_live h s hW hd he hR hL hl hlog hb hts hc hw hv hx hsq hD hE hM
        (Or.inl rfl) hg hj)
      (residual_live h s hW hd he hR hL hl hlog hb hts hc hw hv hx hsq hD hE hM
        (Or.inr rfl) hg hj))

end BB.SW613.Rates

end

end
end

section
/- MomentSmall -/
section

/-!
Small-scale moment bound via Schwartz Fourier decay of the modulated test window.
Adapted from Goldbach-Proofs (Apache-2.0), source modules
Dyadic2kLitHighModulusGhClosure.Part014 (original dispersion estimates by logtrusoul)
and PortWangSieveSbbSameBandPairLowerPremise.Separate.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped FourierTransform SchwartzMap
noncomputable section
namespace BB.SW613.Rates

private theorem test_fourier_shift (w x : ℝ) :
    𝓕 (BB.Separate.test w : ℝ → ℂ) x = 𝓕 (BB.Separate.ψ : ℝ → ℂ) (x - w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, BB.Separate.test_apply, crossCuspExp]
  rw [mul_comm (BB.Separate.ψ t), ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem psi_rapid (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, (1 + |y|) ^ n * ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖ ≤ C := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, 0))
    (k := n) (n := 0) le_rfl le_rfl (𝓕 BB.Separate.ψ)
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, SchwartzMap.fourier_coe] at h
  exact ⟨_, lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
    fun y => (h y).trans (le_max_right 1 _)⟩

private theorem test_weighted_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ}, 0 ≤ w → w ≤ 2 → ∀ (v B : ℝ) (j : ℤ),
      0 < B → j ≠ 0 →
      ‖𝓕 (BB.Separate.test (v * w) : ℝ → ℂ) ((j : ℝ) / B)‖ ≤
        C * (1 + |v|) ^ (k + 2) * B ^ (k + 2) * (|(j : ℝ)| ^ (2 : ℕ))⁻¹ := by
  obtain ⟨c, hc, hψ⟩ := psi_rapid (k + 2)
  refine ⟨2 ^ (k + 2) * c, by positivity, ?_⟩
  intro w hw0 hw2 v B j hB hj
  let x : ℝ := (j : ℝ) / B
  let y : ℝ := x - v * w
  have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by
    have : (1 : ℤ) ≤ |j| := Int.one_le_abs hj
    exact_mod_cast this
  have hjpos : 0 < |(j : ℝ)| := zero_lt_one.trans_le hj1
  have htri : 1 + |x| ≤ 2 * (1 + |v|) * (1 + |y|) := by
    have ha := abs_add_le y (v * w)
    have hsub : y + v * w = x := sub_add_cancel x (v * w)
    rw [hsub, abs_mul, abs_of_nonneg hw0] at ha
    nlinarith [abs_nonneg v, abs_nonneg y]
  have hx_lower : |(j : ℝ)| ^ (2 : ℕ) / B ^ (k + 2) ≤ (1 + |x|) ^ (k + 2) := by
    have h1 : |(j : ℝ)| ^ (2 : ℕ) ≤ |(j : ℝ)| ^ (k + 2) := by
      calc
        |(j : ℝ)| ^ (2 : ℕ) = 1 * |(j : ℝ)| ^ (2 : ℕ) := (one_mul _).symm
        _ ≤ |(j : ℝ)| ^ k * |(j : ℝ)| ^ (2 : ℕ) := by
          gcongr
          exact one_le_pow₀ hj1
        _ = |(j : ℝ)| ^ (k + 2) := (pow_add _ k 2).symm
    have h2 : |(j : ℝ)| ^ (2 : ℕ) / B ^ (k + 2) ≤ |x| ^ (k + 2) := by
      dsimp only [x]
      rw [abs_div, abs_of_pos hB, div_pow]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    exact h2.trans (pow_le_pow_left₀ (abs_nonneg x) (by linarith) (k + 2))
  have hmain : (|(j : ℝ)| ^ (2 : ℕ) / B ^ (k + 2)) *
      ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖ ≤ 2 ^ (k + 2) * c * (1 + |v|) ^ (k + 2) := by
    calc
      (|(j : ℝ)| ^ (2 : ℕ) / B ^ (k + 2)) * ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖
          ≤ (1 + |x|) ^ (k + 2) * ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖ := by
            gcongr
      _ ≤ (2 * (1 + |v|) * (1 + |y|)) ^ (k + 2) * ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖ := by
            gcongr
      _ = 2 ^ (k + 2) * (1 + |v|) ^ (k + 2) *
            ((1 + |y|) ^ (k + 2) * ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖) := by
            rw [mul_pow, mul_pow]
            ring
      _ ≤ 2 ^ (k + 2) * (1 + |v|) ^ (k + 2) * c := by
            gcongr
            exact hψ y
      _ = 2 ^ (k + 2) * c * (1 + |v|) ^ (k + 2) := by ring
  rw [show ((j : ℝ) / B) = x from rfl, test_fourier_shift, show x - v * w = y from rfl]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hmain' := mul_le_mul_of_nonneg_right hmain (by positivity : 0 ≤ B ^ (k + 2))
  calc
    ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖ * |(j : ℝ)| ^ (2 : ℕ)
        = ((|(j : ℝ)| ^ (2 : ℕ) / B ^ (k + 2)) * ‖𝓕 (BB.Separate.ψ : ℝ → ℂ) y‖) *
            B ^ (k + 2) := by
          field_simp
    _ ≤ (2 ^ (k + 2) * c * (1 + |v|) ^ (k + 2)) * B ^ (k + 2) := hmain'

private theorem summable_inv_abs_sq :
    Summable (fun m : ℤ => (|(m : ℝ)| ^ (2 : ℕ))⁻¹) := by
  convert Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2) using 1
  ext m
  rw [show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg (abs_nonneg _)]
  norm_cast

private theorem pulse_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L K : ℕ) (t : ℤ) (v B : ℝ) (f x c d : ℕ),
      0 < K → K ≤ d → d ≤ 2 * K → 0 < B →
      ‖pulse L K t v B f x c d‖ ≤ C * (1 + |v|) ^ (k + 2) * B ^ (k + 2) := by
  obtain ⟨c₀, hc₀, htest⟩ := test_weighted_bound k
  let S₀ : ℝ := ∑' j : ℤ, (|(j : ℝ)| ^ (2 : ℕ))⁻¹
  have hS₀ : 0 ≤ S₀ := tsum_nonneg fun _ => by positivity
  refine ⟨1 + c₀ * S₀, by positivity, ?_⟩
  intro L K t v B f x c d hK _ hd2 hB
  unfold pulse
  split_ifs with hcop
  · let M : ℝ := c₀ * (1 + |v|) ^ (k + 2) * B ^ (k + 2)
    have hM : 0 ≤ M := by positivity
    let F (j : ℤ) : ℂ :=
      if j = 0 then 0 else
        𝓕 (BB.Separate.test (v * ((d : ℝ) / K)) : ℝ → ℂ) ((j : ℝ) / B) *
          dispersionInversePhase c ((L : ℤ) * t * f * j) (x * d)
    let G (j : ℤ) : ℝ := M * (|(j : ℝ)| ^ (2 : ℕ))⁻¹
    have hG : Summable G := summable_inv_abs_sq.mul_left M
    have hw0 : 0 ≤ (d : ℝ) / K := by positivity
    have hw2 : (d : ℝ) / K ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast hd2
    have hFG (j : ℤ) : ‖F j‖ ≤ G j := by
      dsimp only [F, G]
      by_cases hj : j = 0
      · rw [ite_eq_left hj, norm_zero]
        positivity
      · rw [ite_eq_right hj, norm_mul, r3_norm_phase, mul_one]
        exact htest hw0 hw2 v B j hB hj
    have hF : Summable (fun j : ℤ => ‖F j‖) :=
      hG.of_nonneg_of_le (fun _ => norm_nonneg _) hFG
    change ‖∑' j : ℤ, F j‖ ≤ _
    calc
      ‖∑' j : ℤ, F j‖ ≤ ∑' j : ℤ, ‖F j‖ := norm_tsum_le_tsum_norm hF
      _ ≤ ∑' j : ℤ, G j := hF.tsum_le_tsum hFG hG
      _ = M * S₀ := tsum_mul_left
      _ = (c₀ * S₀) * (1 + |v|) ^ (k + 2) * B ^ (k + 2) := by
        dsimp only [M]
        ring
      _ ≤ (1 + c₀ * S₀) * (1 + |v|) ^ (k + 2) * B ^ (k + 2) := by
        gcongr
        linarith
  · rw [norm_zero]
    positivity

private theorem sum_le_of_card_le {α : Type*} (T : Finset α) (g : α → ℝ) {U W : ℝ}
    (hU : 0 ≤ U) (hW : (T.card : ℝ) ≤ W) (hg : ∀ i ∈ T, g i ≤ U) :
    (∑ i ∈ T, g i) ≤ W * U :=
  (Finset.sum_le_sum hg).trans <| by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hW hU

private theorem moment_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H M N Q R A K : ℕ},
      Fit H M N Q R A K →
      ∀ (L : ℕ) (t : ℤ) (v : ℝ) (S : Finset ℕ) (b : ℕ → ℂ),
      (∀ d ∈ S, K ≤ d ∧ d ≤ 2 * K) →
      (∀ d ∈ S, ‖b d‖ ≤ 1) →
      moment L (N / Q) (N * A) (N * R) K t v ((Q : ℝ) * R ^ 2 / M) S b ≤
        C * (1 + |v|) ^ (2 * (k + 2)) * (H : ℝ) * (((Q : ℝ) * R ^ 2 / M) ^ (2 * (k + 2))) *
          (N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2 := by
  obtain ⟨c₀, hc₀, hpulse⟩ := pulse_bound k
  refine ⟨48 * c₀ ^ 2, by positivity, ?_⟩
  intro H M N Q R A K hFit L t v S b hS hb
  let B : ℝ := (Q : ℝ) * R ^ 2 / M
  have hMpos : 0 < M := hFit.mp
  have hNpos : 0 < N := hFit.np
  have hQpos : 0 < Q := hFit.qp
  have hRpos : 0 < R := hFit.rp
  have hKpos : 0 < K := hFit.kp
  have hBpos : 0 < B := by dsimp only [B]; positivity
  let P : ℝ := c₀ * (1 + |v|) ^ (k + 2) * B ^ (k + 2)
  have hP0 : 0 ≤ P := by positivity
  have hScard : (S.card : ℝ) ≤ 2 * (K : ℝ) := by
    have hsub : S ⊆ Icc K (2 * K) := fun d hd => mem_Icc.mpr (hS d hd)
    have hc : S.card ≤ 2 * K := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    exact (Nat.cast_le.mpr hc).trans_eq (by push_cast; ring)
  have hCcard : ((Icc (N * R) (4 * (N * R))).card : ℝ) ≤ 4 * (N * R : ℕ) := by
    have hNR : 0 < N * R := Nat.mul_pos hNpos hRpos
    have hc : (Icc (N * R) (4 * (N * R))).card ≤ 4 * (N * R) := by
      rw [Nat.card_Icc]
      omega
    exact (Nat.cast_le.mpr hc).trans_eq (by rw [Nat.cast_mul, Nat.cast_ofNat])
  have hVcard : ((Ioc (N * A) (4 * (N * A))).card : ℝ) ≤ 3 * (N * A : ℕ) := by
    have hc : (Ioc (N * A) (4 * (N * A))).card ≤ 3 * (N * A) := by
      rw [Nat.card_Ioc]
      omega
    exact (Nat.cast_le.mpr hc).trans_eq (by rw [Nat.cast_mul, Nat.cast_ofNat])
  have hFcard : ((Icc 1 (N / Q)).card : ℝ) ≤ (H : ℝ) := by
    have hNH : N ≤ H := (Nat.le_mul_of_pos_left N hMpos).trans hFit.mu
    have hc : (Icc 1 (N / Q)).card ≤ H := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact (Nat.div_le_self N Q).trans hNH
    exact Nat.cast_le.mpr hc
  let Z : ℝ := 4 * P ^ 2 * (K : ℝ) ^ 2
  have hZ0 : 0 ≤ Z := by positivity
  have hinner (f x c : ℕ) : ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2 ≤ Z := by
    have hsum : ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ≤ (2 * (K : ℝ)) * P := by
      refine (norm_sum_le _ _).trans ?_
      refine sum_le_of_card_le S _ hP0 hScard fun d hd => ?_
      rw [norm_mul]
      have hd' := hS d hd
      have hp := hpulse L K t v B f x c d hKpos hd'.1 hd'.2 hBpos
      calc
        ‖b d‖ * ‖pulse L K t v B f x c d‖ ≤ 1 * P :=
          mul_le_mul (hb d hd) hp (norm_nonneg _) zero_le_one
        _ = P := one_mul P
    calc
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2
          ≤ ((2 * (K : ℝ)) * P) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
      _ = Z := by dsimp only [Z]; ring
  unfold moment
  change (∑ f ∈ Icc 1 (N / Q), ∑ x ∈ Ioc (N * A) (4 * (N * A)),
    ∑ c ∈ Icc (N * R) (4 * (N * R)),
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2) ≤ _
  have h1 : ∀ f x, (∑ c ∈ Icc (N * R) (4 * (N * R)),
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2) ≤ (4 * (N * R : ℕ)) * Z :=
    fun f x => sum_le_of_card_le _ _ hZ0 hCcard fun c _ => hinner f x c
  have h2 : ∀ f, (∑ x ∈ Ioc (N * A) (4 * (N * A)), ∑ c ∈ Icc (N * R) (4 * (N * R)),
      ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2) ≤
        (3 * (N * A : ℕ)) * ((4 * (N * R : ℕ)) * Z) :=
    fun f => sum_le_of_card_le _ _ (by positivity) hVcard fun x _ => h1 f x
  have h3 : (∑ f ∈ Icc 1 (N / Q), ∑ x ∈ Ioc (N * A) (4 * (N * A)),
      ∑ c ∈ Icc (N * R) (4 * (N * R)),
        ‖∑ d ∈ S, b d * pulse L K t v B f x c d‖ ^ 2) ≤
          (H : ℝ) * ((3 * (N * A : ℕ)) * ((4 * (N * R : ℕ)) * Z)) :=
    sum_le_of_card_le _ _ (by positivity) hFcard fun f _ => h2 f
  refine h3.trans_eq ?_
  dsimp only [Z, P, B]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k + 2) 2]
  ring

def SmallAt (H m : ℕ) : Prop :=
  ∀ {M N Q R A K L : ℕ}, Fit H M N Q R A K → H ≤ 2*L → L ≤ H →
    (Q:ℝ)*R^2/M < (H:ℝ)^(-(1/10000000:ℝ)) →
    ∀ (t : ℤ), (t = 1 ∨ t = -1) → ∀ (v : ℝ) (S : Finset ℕ) (b : ℕ → ℂ),
    (∀ d ∈ S, K ≤ d ∧ d ≤ 2*K ∧ Odd d ∧ L.Coprime d ∧ Squarefree d) →
    (∀ d ∈ S, ‖b d‖ ≤ 1) →
    moment L (N/Q) (N*A) (N*R) K t v ((Q:ℝ)*R^2/M) S b ≤
      (1+|v|)^m * (H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2

theorem small_moment : ∃ m : ℕ, ∀ᶠ H : ℕ in atTop, SmallAt H m := by
  obtain ⟨k, hk⟩ := exists_nat_gt (30000000 : ℝ)
  let m : ℕ := 2 * (k + 2)
  obtain ⟨C, _, hmom⟩ := moment_bound k
  obtain ⟨H₀, hH₀⟩ := exists_nat_ge C
  refine ⟨m, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 H₀)] with H hH
  have hH2 : 2 ≤ H := le_trans (le_max_left 2 H₀) hH
  have hHH₀ : H₀ ≤ H := le_trans (le_max_right 2 H₀) hH
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
    have : 1 ≤ H := by omega
    exact_mod_cast this
  have hHpos : (0 : ℝ) < (H : ℝ) := zero_lt_one.trans_le hH1
  have hCH : C ≤ (H : ℝ) := hH₀.trans (Nat.cast_le.mpr hHH₀)
  intro M N Q R A K L hFit _ _ hB t _ v S b hS hb
  let B : ℝ := (Q : ℝ) * R ^ 2 / M
  have hQpos : 0 < Q := hFit.qp
  have hRpos : 0 < R := hFit.rp
  have hMpos : 0 < M := hFit.mp
  have hBpos : 0 < B := by dsimp only [B]; positivity
  have hS' : ∀ d ∈ S, K ≤ d ∧ d ≤ 2 * K := fun d hd => ⟨(hS d hd).1, (hS d hd).2.1⟩
  have hbase := hmom hFit L t v S b hS' hb
  have hexp : 2 + -(1 / 10000000 : ℝ) * (m : ℝ) ≤ -(1 / 100000 : ℝ) := by
    have hm_cast : (m : ℝ) = 2 * ((k : ℝ) + 2) := by
      dsimp only [m]
      push_cast
      ring
    rw [hm_cast]
    linarith
  have hHB : C * (H : ℝ) * B ^ m ≤ (H : ℝ) ^ (-(1 / 100000 : ℝ)) := by
    have hBm : B ^ m ≤ (H : ℝ) ^ (-(1 / 10000000 : ℝ) * (m : ℝ)) := by
      rw [Real.rpow_mul_natCast hHpos.le]
      exact pow_le_pow_left₀ hBpos.le hB.le m
    have hCH2 : C * (H : ℝ) ≤ (H : ℝ) ^ (2 : ℝ) := by
      calc
        C * (H : ℝ) ≤ (H : ℝ) * (H : ℝ) := mul_le_mul_of_nonneg_right hCH hHpos.le
        _ = (H : ℝ) ^ (2 : ℕ) := (sq (H : ℝ)).symm
        _ = (H : ℝ) ^ (2 : ℝ) := by norm_cast
    calc
      C * (H : ℝ) * B ^ m
          ≤ (H : ℝ) ^ (2 : ℝ) * (H : ℝ) ^ (-(1 / 10000000 : ℝ) * (m : ℝ)) :=
            mul_le_mul hCH2 hBm (by positivity) (by positivity)
      _ = (H : ℝ) ^ (2 + -(1 / 10000000 : ℝ) * (m : ℝ)) :=
            (Real.rpow_add hHpos _ _).symm
      _ ≤ (H : ℝ) ^ (-(1 / 100000 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hH1 hexp
  refine hbase.trans ?_
  change C * (1 + |v|) ^ m * (H : ℝ) * B ^ m * (N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2 ≤
    (1 + |v|) ^ m * (H : ℝ) ^ (-(1 / 100000 : ℝ)) * (N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2
  have hW : 0 ≤ (1 + |v|) ^ m * ((N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2) := by positivity
  calc
    C * (1 + |v|) ^ m * (H : ℝ) * B ^ m * (N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2
        = (C * (H : ℝ) * B ^ m) *
            ((1 + |v|) ^ m * ((N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2)) := by ring
    _ ≤ (H : ℝ) ^ (-(1 / 100000 : ℝ)) *
          ((1 + |v|) ^ m * ((N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hHB hW
    _ = (1 + |v|) ^ m * (H : ℝ) ^ (-(1 / 100000 : ℝ)) *
          (N * A : ℕ) * (N * R : ℕ) * (K : ℝ) ^ 2 := by ring

end BB.SW613.Rates
end

end

/- MomentPay -/
section

/-!
Scale and divisor-power comparison showing that `price` fits inside `r4V0`.
The `R6Slow`/`R6Up` exponent bounds for `r5DispU` and `r5DispV` are adapted from
`Conjectures.Goldbach.RoughSemiprimeJointTenth.SpectralMoment` (`Fit.uv`, `Fit.pay`, Apache-2.0).
-/

open Goldbach.Dyadic2k.HighModulus Filter Real Finset
noncomputable section
namespace BB.SW613.Rates

private lemma card_product_le {H M N Q R A K : ℕ} (h : Fit H M N Q R A K) :
    (Icc 1 (N/Q)).card * (r4Band Q).card * (Ioc N (2*N)).card *
      (Icc R (2*R)).card * (Icc A (2*A)).card ≤ N * N * (2*R) * (2*A) := by
  have h1 : (Icc 1 (N/Q)).card * (r4Band Q).card ≤ N := by
    have hq : (r4Band Q).card ≤ Q := by
      calc (r4Band Q).card ≤ (Ico Q (2*Q)).card := card_filter_le _ _
        _ = Q := by rw [Nat.card_Ico]; omega
    calc (Icc 1 (N/Q)).card * (r4Band Q).card
        = (N/Q) * (r4Band Q).card := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ (N/Q) * Q := Nat.mul_le_mul_left _ hq
      _ ≤ N := Nat.div_mul_le_self N Q
  have h2 : (Ioc N (2*N)).card ≤ N := by rw [Nat.card_Ioc]; omega
  have h3 : (Icc R (2*R)).card ≤ 2*R := by rw [Nat.card_Icc]; have := h.rp; omega
  have h4 : (Icc A (2*A)).card ≤ 2*A := by rw [Nat.card_Icc]; have := h.ap; omega
  gcongr

private lemma sqrt_mass_le {H M N Q R A K : ℕ} (h : Fit H M N Q R A K) :
    √(JointTenth.Exchange.mass (4*H^2) (Icc 1 (N/Q)) (r4Band Q) (Ioc N (2*N))
      (Icc R (2*R)) (Icc A (2*A)) (quota H N R A K)) ≤
      4 * (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) * (N:ℝ)^2 * (R:ℝ)^2 := by
  have hH : (0:ℝ) < H := by
    exact_mod_cast (Nat.mul_pos h.mp h.np).trans_le h.mu
  have hcard : ((Icc 1 (N/Q)).card : ℝ) * (r4Band Q).card * (Ioc N (2*N)).card *
      (Icc R (2*R)).card * (Icc A (2*A)).card ≤ (N:ℝ) * N * (2*R) * (2*A) := by
    exact_mod_cast card_product_le h
  have hak : (A:ℝ) * K ≤ 2 * R := by exact_mod_cast h.ad.2
  have hpow : ((H:ℝ)^(-(1/200000:ℝ)))^2 = (H:ℝ)^(-(1/100000:ℝ)) := by
    rw [sq, ← Real.rpow_add hH]
    norm_num
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  unfold JointTenth.Exchange.mass quota
  have hstep1 :
      ((Icc 1 (N/Q)).card : ℝ) * (r4Band Q).card * (Ioc N (2*N)).card *
        (Icc R (2*R)).card * (Icc A (2*A)).card *
        ((r3Tau (4*H^2) : ℝ)^2 *
          ((H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2)) ≤
      ((N:ℝ) * N * (2*R) * (2*A)) *
        ((r3Tau (4*H^2) : ℝ)^2 *
          ((H:ℝ)^(-(1/100000:ℝ)) * (N*A:ℕ) * (N*R:ℕ) * (K:ℝ)^2)) := by
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  refine hstep1.trans ?_
  push_cast
  have hstep2 :
      (N:ℝ) * N * (2*R) * (2*A) *
        ((r3Tau (4*H^2) : ℝ)^2 *
          ((H:ℝ)^(-(1/100000:ℝ)) * ((N:ℝ)*A) * ((N:ℝ)*R) * (K:ℝ)^2)) =
      4 * (r3Tau (4*H^2) : ℝ)^2 * (H:ℝ)^(-(1/100000:ℝ)) * (N:ℝ)^4 * (R:ℝ)^2 * ((A:ℝ)*K)^2 := by
    ring
  rw [hstep2]
  have hstep3 :
      4 * (r3Tau (4*H^2) : ℝ)^2 * (H:ℝ)^(-(1/100000:ℝ)) * (N:ℝ)^4 * (R:ℝ)^2 * ((A:ℝ)*K)^2 ≤
      4 * (r3Tau (4*H^2) : ℝ)^2 * (H:ℝ)^(-(1/100000:ℝ)) * (N:ℝ)^4 * (R:ℝ)^2 * (2*(R:ℝ))^2 := by
    gcongr
  refine hstep3.trans_eq ?_
  rw [← hpow]
  ring

private lemma disp_uv_up {H k J M N Q R A K : ℕ} [R6Large H]
    (h : Fit H M N Q R A K) (slow : R6Slow H k J) :
    R6Up H (r5DispU H N) (9*r6ι) ∧ R6Up H (r5DispV J 1 R) (3*r6ι) := by
  have hH : R6Up H H 1 := ⟨by positivity, by simp⟩
  have h₂ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hN : R6Up H N 1 :=
    hH.of_le (Nat.cast_nonneg N) (by exact_mod_cast (Nat.le_mul_of_pos_left N h.mp).trans h.mu)
  have hR : R6Up H R 1 := (r6_up h.rp).raise (by linarith [h.total, h.nlo])
  have hn := slow.tau (2*N) (by
    push_cast; exact (h₂.times hN).raise (by norm_num [r6ι]))
  have hd := slow.tauJ (2*1) (by
    push_cast; exact h₂.raise (by norm_num [r6ι]))
  have hr := slow.tauJ (2*R) (by
    push_cast; exact (h₂.times hR).raise (by norm_num [r6ι]))
  exact ⟨((r6_unit H).plus ((slow.log.times hn).power 4)
    (by norm_num; linarith only [r6_ιpos]) le_rfl).raise (by norm_num; linarith),
    ((r6_unit H).plus (hd.times hr) (by linarith only [r6_ιpos]) le_rfl).raise (by linarith)⟩

private lemma price_pay_at {H k J a M N Q R A K : ℕ} {D : ℝ} [hh : R6Large H]
    (hD : 0 ≤ D) (h : Fit H M N Q R A K) (slow : R6Slow H k J)
    (hD_up : 115200 * D ≤ (H:ℝ)^r6ι)
    (hlog_up : (Real.log H)^(a + 2) ≤ (H:ℝ)^r6ι) :
    120 * Real.log H * (2 * (120 * Real.log H * price H M N Q R A K J D)) ≤
      r4V0 H M N Q 1 a := by
  have hHpos : (0:ℝ) < H := r6_pos
  have hLpos : 0 < Real.log H := Real.log_pos hh.large
  have hMpos : (0:ℝ) < M := by exact_mod_cast h.mp
  have hQpos : (0:ℝ) < Q := by exact_mod_cast h.qp
  have hRpos : (0:ℝ) < R := by exact_mod_cast h.rp
  have hU_nn : 0 ≤ r5DispU H N := by unfold r5DispU; positivity
  have hV_nn : 0 ≤ r5DispV J 1 R := by unfold r5DispV; positivity
  have h1 :
      120 * Real.log H * (2 * (120 * Real.log H * price H M N Q R A K J D)) ≤
      120 * Real.log H * (2 * (120 * Real.log H *
        ((((Q:ℝ)*R^2/M)⁻¹) *
          ((r5DispU H N)^2 * (r5DispV J 1 R)^2 * (r5DispV J 1 R)^2 *
            (4 * (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) * (N:ℝ)^2 * (R:ℝ)^2) * D)))) := by
    unfold price
    have hsm := sqrt_mass_le h
    gcongr
  have h2 :
      120 * Real.log H * (2 * (120 * Real.log H *
        ((((Q:ℝ)*R^2/M)⁻¹) *
          ((r5DispU H N)^2 * (r5DispV J 1 R)^2 * (r5DispV J 1 R)^2 *
            (4 * (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) * (N:ℝ)^2 * (R:ℝ)^2) * D)))) =
      ((M:ℝ) * (N:ℝ)^2 / (Q:ℝ)) *
        ((115200 * D) * (Real.log H)^2 * (r5DispU H N)^2 * (r5DispV J 1 R)^4 *
          (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ))) := by
    field_simp [hMpos.ne', hQpos.ne', hRpos.ne']
    ring
  have hH : R6Up H H 1 := ⟨by positivity, by simp⟩
  have h₄ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hτH := slow.tau (4*H^2) (by
    push_cast; exact (h₄.times (hH.power 2)).raise (by norm_num [r6ι]))
  obtain ⟨hu, hv⟩ := disp_uv_up h slow
  have hDr : R6Up H (115200 * D) r6ι := ⟨by positivity, hD_up⟩
  have hLr : R6Up H ((Real.log H)^(a + 2)) r6ι := ⟨pow_nonneg hLpos.le _, hlog_up⟩
  have hbig :
      (115200 * D) * (Real.log H)^(a + 2) * (r5DispU H N)^2 * (r5DispV J 1 R)^4 *
        (r3Tau (4*H^2) : ℝ) ≤ (H:ℝ)^(1/200000:ℝ) := by
    have hp := ((((hDr.times hLr).times (hu.power 2)).times (hv.power 4)).times hτH).raise
      (b := 1/200000) (by unfold r6ι; norm_num)
    exact hp.le
  have hfac :
      (115200 * D) * (Real.log H)^2 * (r5DispU H N)^2 * (r5DispV J 1 R)^4 *
        (r3Tau (4*H^2) : ℝ) * (H:ℝ)^(-(1/200000:ℝ)) ≤ 1 / (Real.log H)^a := by
    rw [le_div_iff₀ (pow_pos hLpos a), Real.rpow_neg hHpos.le]
    have hmul :
        (115200 * D) * (Real.log H)^2 * (r5DispU H N)^2 * (r5DispV J 1 R)^4 *
          (r3Tau (4*H^2) : ℝ) * ((H:ℝ)^(1/200000:ℝ))⁻¹ * (Real.log H)^a =
        ((115200 * D) * (Real.log H)^(a + 2) * (r5DispU H N)^2 * (r5DispV J 1 R)^4 *
          (r3Tau (4*H^2) : ℝ)) / (H:ℝ)^(1/200000:ℝ) := by
      rw [pow_add, div_eq_mul_inv]
      ring
    rw [hmul, div_le_one (Real.rpow_pos_of_pos hHpos _)]
    exact hbig
  refine (h1.trans_eq h2).trans ?_
  have hrhs : r4V0 H M N Q 1 a = ((M:ℝ) * (N:ℝ)^2 / (Q:ℝ)) * (1 / (Real.log H)^a) := by
    unfold r4V0
    rw [Nat.cast_one, mul_one, mul_one_div, div_div]
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left hfac (by positivity)

theorem price_pay (J a : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ {M N Q R A K : ℕ}, Fit H M N Q R A K →
        120 * Real.log H * (2 * (120 * Real.log H * price H M N Q R A K J D)) ≤
          r4V0 H M N Q 1 a := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r6_large, r6_slow J,
    hu.eventually ((tendsto_rpow_atTop r6_ιpos).eventually_ge_atTop (115200 * D)),
    hu.eventually (abl_eventually_logPower_mul_le_rpow (a + 2) (C := 1) one_pos r6_ιpos)] with
    k h₀ h₁ h₂ h₃
  intro H M N Q R A K h
  have : R6Large H := h₀
  exact price_pay_at hD h h₁ h₂ (by simpa only [Function.comp_apply, one_mul] using h₃)

end BB.SW613.Rates

end

end

/- MomentFinal -/
section

/-!
Apply the two averaged bounds on complementary scales to a moving block.
Block constructors and divisor coefficient inequalities are adapted from
PortWangSieveS2SecondCutoffBaseLower.SpectralMoment and
RoughSemiprimeJointTenth.SpectralMoment (Apache-2.0).
-/

open Goldbach.Dyadic2k.HighModulus JointTenth Finset WangS1 WangS1.Phase FIGold Filter
open scoped Classical
noncomputable section
namespace BB.SW613.Rates

variable {H M N Q R W T A D L J : ℕ}
variable {ell : ℕ → ℕ → ℂ} {α : ℕ → ℝ}

def block (L M N Q : ℕ) (α : ℕ → ℝ) (u : RightUnits L ell) (s : Shape H J R W T ell) :
    Block :=
  ⟨H,L,M,N,Q,1,R,W,T,1,1,α,ell,s.a,s.b,one_pos,rfl,s.w,s.v,s.s,s.t,u,s.conv⟩

def first (M N Q : ℕ) (α : ℕ → ℝ) (u : RightUnits L ell) (s : Shape H J R W T ell)
    (y : Shape H J R A D ell) : Exchange.Factor (block L M N Q α u s) where
  U := slice L R A y.a
  V := slice L R D y.b
  a i := y.a i
  b i := y.b i
  tags i hi := by
    obtain ⟨_,_,ho,hc,hn⟩ := mem_filter.mp hi
    exact ⟨y.s i hn,ho,hc,Nat.coprime_one_right i⟩
  cols i hi := by
    obtain ⟨_,_,ho,hc,hn⟩ := mem_filter.mp hi
    exact ⟨y.t i hn,ho,hc,Nat.coprime_one_right i⟩
  law _ hr _ := Block.split (x:=block L M N Q α u y) hr

lemma first_split (u : RightUnits L ell) (s : Shape H J R W T ell)
    (y : Shape H J R A D ell) (hr : 2*R ≤ H) (ha : 0 < A) (hd : 0 < D) :
    (first M N Q α u s y).Split A D J := by
  refine ⟨ha,hd,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hm,hlt,_⟩ := mem_filter.mp hi
    exact ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2,hlt.le.trans hr⟩
  · intro i hi
    obtain ⟨hm,hlt,_⟩ := mem_filter.mp hi
    exact ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2,hlt.le.trans hr⟩
  · intro i hi
    change ‖(y.a i:ℂ)‖ ≤ r5DispV J 1 R
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact slice_bound one_pos y.c i hi
  · intro i hi
    change ‖(y.b i:ℂ)‖ ≤ r5DispV J 1 R
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact slice_bound one_pos y.d i hi

lemma short_bound (hw : ∀ n : ℕ, |α n| ≤ (Real.log H*(n.divisors.card:ℝ))^4)
    (n : ℕ) (hn : n ∈ Ioc N (2*N)) : |α n| ≤ r5DispU H N := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  have ht := r3Tau_bound (Nat.zero_lt_of_lt h₁) h₂
  unfold r5DispU
  have hl := Real.log_natCast_nonneg H
  refine (hw n).trans (le_add_of_nonneg_of_le zero_le_one ?_)
  gcongr

variable {K : ℕ}

lemma Fit.rmax [R6Large H] (h : Fit H M N Q R A K) : 2*R ≤ H := by
  have hc := (r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times (r6_up h.rp)
  have hu : r6ι + r6Log H R ≤ 1 := by
    unfold r6ι
    linarith only [h.nlo,h.total]
  exact_mod_cast (hc.raise hu).le.trans_eq (Real.rpow_one _)

private lemma collapse (h : Fit H M N Q R A K) {X : ℝ} (hx : 0 ≤ X)
    (h₀ : ‖∑ q ∈ qBand L Q, r5Pairs H N R q 1 1 α ell (Move.goodJJ L M (q*1))‖ ≤ X) :
    Move.goodCost H L M N Q 1 R α ell ≤ X := by
  have hu : Real.log N / Real.log H < 4399/10000 := by
    change r6Log H N < _
    linarith only [h.nhi]
  have haux : r4Aux H N = {1} := ite_eq_left hu
  have hd : dBand H L 1 ⊆ {1} := by
    intro d hd
    have hd' := mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    rw [mem_singleton]
    omega
  have hq (q : ℕ) : ({1} : Finset ℕ).filter (fun e => (q*1).Coprime e) = {1} :=
    filter_true_of_mem fun e he => by rw [mem_singleton.mp he]; exact Nat.coprime_one_right _
  rw [Move.goodCost,moveSum,haux,sum_comm]
  refine le_trans (b:=∑ _ ∈ dBand H L 1, X) ?_
    ((sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => hx)).trans_eq (by simp))
  apply sum_le_sum
  intro d hd'
  rw [mem_singleton.mp (hd hd')]
  simp_rw [hq,sum_singleton]
  rw [← Complex.re_sum]
  exact (Complex.re_le_norm _).trans h₀

theorem good_of_moment (hm : ∃ m : ℕ, ∀ᶠ H : ℕ in atTop, MomentAt H m) :
    Move.GoodPay Contract := by
  obtain ⟨m,hm⟩ := hm
  obtain ⟨D,hD,hE⟩ := energy_at m
  intro J a
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually hm, ht.eventually r6_large, price_pay J a hD,
    (Real.tendsto_log_atTop.comp hu).eventually_ge_atTop 1]
    with k hM h₀ hpay hlog H L M N Q R α ell hL hl u _ hc _ hx hct
  have : R6Large H := h₀
  obtain ⟨A,K,h,⟨s⟩,y,hsq⟩ := hct
  have hs := first_split (M:=M) (N:=N) (Q:=Q) (α:=α) u s y h.rmax h.ap h.kp
  have hh (d) (hd : d ∈ (first M N Q α u s y).V) : Squarefree d :=
    hsq d (mem_filter.mp hd).2.2.2.2
  have hnn : 0 ≤ r4V0 H M N Q 1 a := by
    have := Real.log_natCast_nonneg H
    unfold r4V0
    positivity
  exact collapse h hnn ((block_bound h hs rfl rfl rfl rfl h.rmax hL hl hlog
    (short_bound hc) (slice_bound one_pos s.c) (slice_bound one_pos s.d)
    hx hh hD hE hM).trans (hpay h))

lemma moment_union {i j : ℕ} (hs : SmallAt H i) (hl : LargeAt H j) :
    MomentAt H (max i j) := by
  intro M N Q R A K L h hL hu t ht v S b hp hb
  have h1 : 1 ≤ 1 + |v| := le_add_of_nonneg_right (abs_nonneg _)
  rcases lt_or_ge ((Q:ℝ)*R^2/M) ((H:ℝ)^(-(1/10000000:ℝ))) with hx | hx
  · refine (hs h hL hu hx t ht v S b hp hb).trans ?_
    gcongr
    exact le_max_left _ _
  · refine (hl h hL hu hx t ht v S b hp hb).trans ?_
    gcongr
    exact le_max_right _ _

theorem good_of_large (hlarge : ∃ m : ℕ, ∀ᶠ H : ℕ in atTop, LargeAt H m) :
    Move.GoodPay Contract := by
  obtain ⟨i,hs⟩ := small_moment
  obtain ⟨j,hl⟩ := hlarge
  refine good_of_moment ⟨max i j,?_⟩
  filter_upwards [hs,hl] with H h₁ h₂ using moment_union h₁ h₂

end BB.SW613.Rates

end

end
end
