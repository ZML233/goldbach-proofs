import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A071PrimeTwist
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A072PrimeTwist
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A075CentralLift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A076Lift

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Lift.Iterate
/-! # Iterating the scalar lift and descending to the prescribed frequencies -/

noncomputable section

namespace ArrayChowla.Lift

open Filter Finset ArrayChowla.Paths ArrayChowla.PrimeTwist.Spectrum
noncomputable section

universe u
variable {α : Type u} [Fintype α] [DecidableEq α] {E : Edges α} {U W : Finset α}
  {V : ℕ → Finset α} {X φ : α → ℝ} {P : Finset ℕ} {Y Q H δ : ℝ} {k : ℕ}

/-- All steps use the same side, degree, and path thresholds. -/
def LiftParams (N δ : ℝ) :=
  Round N (side arithmeticConst (δ/8) / 2) (floorDeg arithmeticConst (δ/8) (cutoff δ) / 2)
    (cutoff δ) (beta arithmeticConst (δ/8) (cutoff δ) / 2)

def strong (δ : ℝ) :=
  supply (side arithmeticConst (δ/8) / 2) (beta arithmeticConst (δ/8) (cutoff δ) / 2)

theorem eventually_params : ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    N ^ (-densityGap) ≤ δ → LiftParams N δ := by
  have hg : densityGap * 1557 < 1/20000 := by unfold densityGap; norm_num
  filter_upwards [eventually_stage arith_ge cut_pos cut_small.1 hg] with N hN
  intro δ hd hd' hl
  exact hN (δ/8) 0 (by positivity) (by linarith) le_rfl (by linarith) (by linarith)

theorem iterate (hk : 0 < k) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hp : Positions E X P Y Q) (hsym : Balanced E) (hH : 0 < H)
    (hφ : Phase E φ k (1/(10*H)))
    (hP : 0 < P.card) (hn : (rounds Y : ℝ)*stageLoss P.card ≤ totalLoss P.card)
    (hseed : Sized (frame hp k hH φ) (cutoff δ) (strong δ))
    (hparams : LiftParams P.card δ)
    (hprep : Prepared Y P E (δ/8) (cutoff δ) U W V) :
    ∃ G : Edges α, G ≤ E ∧ Progress (frame hp k hH φ) (cutoff δ) (strong δ) (rounds Y) G ∧
      ∃ U' W' V', Paths.Ready Y P G (δ/8) (cutoff δ) U' W' V' := by
  have hs := cutoff_bounds hd hd'
  have hb := beta_pos arithmeticConst_pos (by positivity : 0 < δ/8) hs.1
  let F := frame hp k hH φ
  let T := Progress F (cutoff δ) (strong δ)
  have hi : T 0 E := Progress.initial hseed (frame_respects hp hH hφ)
  have hsub : ∀ ⦃i G L⦄, T i G → L ≤ G → T i L :=
    fun _ _ _ ht he => Progress.sub ht he
  have hstep := hprep.iterate hp hsym hP T hi hsub (rounds Y) hn
  suffices h : ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ T (rounds Y) G ∧
      ∃ U' W' V', Paths.Ready Y P G (δ/8) (cutoff δ) U' W' V' by
    obtain ⟨G,hG,_,ht,hr⟩ := h
    exact ⟨G,hG,ht,hr⟩
  apply hstep
  intro j _ G hG hsym' ht U' W' V' hr
  have nextRound := Progress.advance (F := F) (n := j) (E := G)
    (t := side arithmeticConst (δ/8) / 2)
    (d := floorDeg arithmeticConst (δ/8) (cutoff δ) / 2)
    (σ := cutoff δ) (β := beta arithmeticConst (δ/8) (cutoff δ) / 2)
    (C := arithmeticConst) (Y := Y) (U := U') (W := W') (V := V')
    ht hk hsym' (hp.sub hG) hr.design (half_pos hb) hr.majorant hs.2 hparams
  exact nextRound

theorem descend (hd : 0 < δ) (hd' : δ ≤ 1)
    (hp : Positions E X P Y Q) (hH : 1 ≤ H)
    (hparams : LiftParams P.card δ) (hdeg : (P.card:ℝ)^(-(1:ℝ)/10) ≤ degree δ)
    (ht : Terminal.{u} Y Q P k) (G : Edges α) (hle : G ≤ E)
    (hpr : Progress (frame hp k (zero_lt_one.trans_le hH) φ) (cutoff δ) (strong δ) (rounds Y) G)
    (hr : Paths.Ready Y P G (δ/8) (cutoff δ) U W V) :
    Synchronized E univ X φ P k Y Q (1/(10*H)) (maxDen k (degree δ))
      (errorBound k (degree δ)) (retained k (degree δ)) := by
  have hs := (cutoff_bounds hd hd').1
  have hb := beta_pos arithmeticConst_pos (by positivity : 0 < δ/8) hs
  have hle' := side_le_one arith_ge (by positivity : 0 < δ/8) (by linarith)
  obtain ⟨m,ψ,hm,hψ,hphase⟩ := hpr.final
  apply Synchronized.larger (U := V 4) _ hle (subset_univ _)
  unfold LiftParams Round at hparams
  exact ht (hp.sub hle) hH hphase hm hψ hr.design (by linarith)
    hparams.small hs (half_pos hb) hdeg

end
end ArrayChowla.Lift
end

-- Chowla.Lift.Scalar
/-! # The scalar synchronization theorem for prescribed labelled edges -/

noncomputable section

namespace ArrayChowla.Lift

open Filter Finset ErdosGRH ArrayChowla.PrimeTwist ArrayChowla.PrimeTwist.Spectrum
noncomputable section

/-- A simultaneously synchronized subset with polynomial dependence on δ.
Each vertex has its own numerator. The denominator and the real coefficient
are common to the entire set, and the count is in the original graph. -/
def Scalar (Y Q H δ A : ℝ) (k : ℕ) {α : Type*} [Fintype α]
    (E : Edges α) (X φ : α → ℝ) : Prop :=
  Synchronized E univ X φ (dyadicPrimes Q) k Y Q (1/(10*H))
    (A/δ^1024) (A/δ^1024) (δ^1024/A)

universe u

/-- Quantitative scalar frequency synchronization. The dyadic label set consists
of all primes Q ≤ p < 2Q, and the edge set may use any subset of the labels.
The hypothesis on Dirichlet L-functions enters only through the estimates for
those prime labels. -/
theorem scalar (hGRH : DirichletLNonvanishingRightOfHalf) (k : ℕ) (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {X φ : α → ℝ} {H δ : ℝ},
        Positions E X P Y Q → Balanced E → Q^(3*k) ≤ H →
        (P.card : ℝ)^(-densityGap) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
        Phase E φ k (1/(10*H)) → Scalar Y Q H δ A k E X φ := by
  obtain ⟨A,hA,hpoly⟩ := polynomial.{u} hk
  refine ⟨A,hA,?_⟩
  have hg : densityGap * 512 < 1/40000 := by unfold densityGap; norm_num
  filter_upwards [eventually_scale hGRH,
    Paths.eventually_ready.{u} hGRH cut_pos hg,
    Real.tendsto_log_atTop.eventually (eventually_sized.{u} hk),
    eventually_counts hGRH eventually_params, eventually_counts hGRH eventually_degree,
    eventually_terminal.{u} hGRH hk] with Y hscale hprep hsized hparams hdeg ht
  intro Q hQ hu P α inst dec ne E X φ H δ hp hsym hH hd hd' he hφ
  have hs := hscale Q hQ hu
  have hδ := (Real.rpow_pos_of_pos hs.npos _).trans_le hd
  have hH' := (one_le_pow₀ hp.hQ).trans hH
  have hH0 := zero_lt_one.trans_le hH'
  have hδ8 : 0 < δ/8 := by positivity
  have hD : (P.card : ℝ)^(-densityGap) ≤ 8*(δ/8) := by linarith
  have hcount : 8 * (δ/8) * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ := by
    rw [show 8*(δ/8) = δ by ring]
    exact he
  obtain ⟨hP,hn,hprep'⟩ := hprep Q hQ hu
  obtain ⟨U,W,V,hinit⟩ := hprep' hp hsym hδ8 (by linarith) (J := 0) le_rfl
    (by linarith) hD hcount
  have hpar := hparams Q hQ hu δ hδ hd' hd
  have hseed : Sized (frame hp k hH0 φ) (cutoff δ) (strong δ) := by
    unfold LiftParams Round at hpar
    exact hsized (frame hp k hH0 φ) rfl hs.log_q hs.log_n hH (cutoff δ) (strong δ)
      hpar.start hpar.strong hpar.fraction
  obtain ⟨G,hle,hpr,U',W',V',hr⟩ := iterate hk hδ hd' hp hsym hH0 hφ hP hn hseed hpar hinit
  have hs' := descend hδ hd' hp hH' hpar (hdeg Q hQ hu δ hδ hd' hd) (ht Q hQ hu) G hle hpr hr
  exact hpoly hp.ypos hp.qpos (by positivity) hδ hd' hs'

end
end ArrayChowla.Lift
end

-- Chowla.Lift.Precision
/-! # Rescaling the top comparison to the scalar theorem -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open ArrayChowla.PrimeTwist

def height (k : ℕ) (h Q L : ℝ) := (h/Q)^k / (10*L)

variable {Y Q h L M δ : ℝ} {k : ℕ}

theorem height_ge (hk : 0 < k) (hQ : 0 < Q) (hL : 1 ≤ L) (hh : Q^4 * (10*L) ≤ h) :
    Q^(3*k) ≤ height k h Q L := by
  have hL0 := zero_lt_one.trans_le hL
  have h1 : 10*L ≤ (10*L)^k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 10*L) (show 1 ≤ k from hk)
  have h2 : Q^3 * (10*L) ≤ h / Q := (le_div_iff₀ hQ).mpr
    ((le_of_eq (by ring : Q^3 * (10*L) * Q = Q^4 * (10*L))).trans hh)
  rw [height,le_div_iff₀ (by positivity),pow_mul]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (Q^3)^k)).trans
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 _)

theorem precision_eq (k : ℕ) (hQ : 0 < Q) (hh : 0 < h) (hL : 0 < L) :
    1 / (10 * height k h Q L) = L * (Q/h)^k := by
  rw [height, div_pow,div_pow]
  field_simp

theorem precision_top (k : ℕ) (hQ : 0 < Q) (hh : 0 < h) (hL : 0 < L) :
    1 / (10 * height k h Q L) / Q^k = L / h^k := by
  rw [precision_eq _ hQ hh hL,div_pow]
  field_simp

/-- A single application of scalar synchronization with all losses denoted by M. -/
def Top (Y Q δ M : ℝ) (k : ℕ) : Prop :=
  let P := dyadicPrimes Q
  ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {E : Edges α} {x φ : α → ℝ}
    {H : ℝ}, Positions E x P Y Q → Balanced E → Q^(3*k) ≤ H →
    δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
    Phase E φ k (1 / (10*H)) →
    Synchronized E univ x φ P k Y Q (1 / (10*H)) M M (1/M)

universe u

variable {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
  {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {P : Finset ℕ}

theorem Top.step (hs : Top.{u} Y Q δ M (k+1))
    (hp : Positions E x (dyadicPrimes Q) Y Q) (hsym : Balanced E)
    (hy : 12 ≤ Y) (hL : 1 ≤ L) (hh : Q^4 * (10*L) ≤ h) (hm : 1 ≤ M)
    (he : δ * (Fintype.card α:ℝ) * ((dyadicPrimes Q).card:ℝ)^2 ≤ countEdges E univ univ)
    (hf : ∀ r, (f r).natDegree ≤ k+1) (hc : Compatible E x f (k+1) 1 Q h L) :
    ∃ S b g a T, Y * ((dyadicPrimes Q).card:ℝ)^2 / M ≤ countEdges E S S ∧
      Descends S E x f g a k b Y Q h L M T := by
  have hq := hp.qpos
  have hl := zero_lt_one.trans_le hL
  have hh' := (by positivity : 0 < Q^4 * (10*L)).trans_le hh
  have ht := top_phase (Nat.succ_pos k) hf hc
  rw [← precision_eq _ hq hh' hl] at ht
  obtain ⟨S,b,τ,hb,hb',_,hc',hτ,hS⟩ := hs hp hsym
    (height_ge (Nat.succ_pos k) hq hL hh) he ht
  rw [precision_top _ hq hh' hl] at hτ
  have hS' : ∀ r ∈ S, ∃ a : ℤ,
      |(f r).coeff (k+1) - ((a:ℝ)/b + τ/(x r)^(k+1))| ≤ M * (L/h^(k+1)) := by
    intro r hr
    rw [← precision_top _ hq hh' hl]
    exact hS r hr
  obtain ⟨g,a,T,hdesc⟩ := descend_of_scalar hp hy hh' hl hm hf hc hb hb' hτ hS'
  refine ⟨S,b,g,a,T,?_,hdesc⟩
  exact le_trans (le_of_eq (by ring)) hc'

end Poly
end
end ArrayChowla.Lift
end

-- Chowla.Lift.Induction
/-! # Fixed-parameter induction from scalar comparisons to polynomial comparisons -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

variable {α : Type*} [DecidableEq α] {S : Finset α} {E : Edges α}
  {f g : α → ℝ[X]} {x : α → ℝ} {a : α → ℤ} {k b b' : ℕ}
  {Y Q h L T M T' M' : ℝ}

def join (k b' : ℕ) (a : ℤ) (R : ℤ[X]) := R + C (b':ℤ) * mono (k+1) a

theorem join_degree {R : ℤ[X]} (hR : R.natDegree ≤ k) (b' : ℕ) (z : ℤ) :
    (join k b' z R).natDegree ≤ k+1 :=
  (natDegree_add_le _ _).trans (max_le (hR.trans (Nat.le_succ k))
    ((natDegree_C_mul_le _ _).trans (mono_degree _ _)))

theorem join_eval (k b' : ℕ) (z : ℤ) (R : ℤ[X]) (t : ℝ) :
    (integerPart (join k b' z R)).eval t = (integerPart R).eval t + b' * (z * t^(k+1)) := by
  simp [integerPart,join,mono]

def accumulated (k : ℕ) (M M' : ℝ) := 2 * price (k+1) M * M'

theorem pair_bound {v w B : ℝ} (hb : 0 < b) (hm : 1 ≤ M') (hB : 0 ≤ B)
    (hv : |v| ≤ M' * B) (hw : |w| ≤ B) :
    |v / b + w| ≤ 2 * B * M' := by
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h1 : |v / b| ≤ |v| := by
    have hnn : |(b:ℝ)| = (b:ℝ) := abs_of_nonneg (Nat.cast_nonneg b)
    rw [abs_div,hnn]
    exact div_le_self (abs_nonneg _) hb1
  exact (abs_add_le _ _).trans ((add_le_add (h1.trans hv)
    (hw.trans (le_mul_of_one_le_left hB hm))).trans (le_of_eq (by ring)))

theorem Descends.reconstruct (hs : Descends S E x f g a k b Y Q h L M T)
    (hh : 0 < h) (hl : 0 < L) (hm : 1 ≤ M) (hm' : 1 ≤ M') (hb' : 0 < b')
    {u : α} (hu : u ∈ S)
    (hr : Approx (reduced S (k+1) b f g a u) k b' (h*x u) h T' (M' * (price (k+1) M * L))) :
    Approx (f u) (k+1) (b*b') (h*x u) h (T'/b + T) (accumulated k M M' * L) := by
  obtain ⟨c,R,hdeg,herr⟩ := hr
  have hb := hs.bpos
  have hcost := zero_lt_one.trans_le (hm.trans (price_le (k+1) hm))
  refine ⟨c/b,join k b' (a u) R,join_degree hdeg _ _,?_⟩
  intro t ht
  have h1 := herr t ht
  rw [reduced_eval hu] at h1
  have h2 := hs.correction u hu t (by linarith)
  have h3 := pair_bound hb hm' (mul_pos hcost hl).le h1 h2
  rw [join_eval,Nat.cast_mul]
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq (by unfold accumulated; ring)))
  congr 1
  field_simp
  ring

theorem accumulated_ge (k : ℕ) (hm : 1 ≤ M) (hm' : 1 ≤ M') :
    M' ≤ accumulated k M M' := by
  have h := hm.trans (price_le (k+1) hm)
  exact le_mul_of_one_le_left (zero_le_one.trans hm') (by linarith)

theorem Descends.combine (hs : Descends S E x f g a k b Y Q h L M T)
    (hy : 1 ≤ Y) (hh : 0 < h) (hl : 0 < L) (hm : 1 ≤ M) (hm' : 1 ≤ M')
    (P : Finset ℕ) (hr : Result (induced E S) x (reduced S (k+1) b f g a) P
      k Y h (price (k+1) M * L) M') :
    Result E x f P (k+1) Y h L (accumulated k M M') := by
  obtain ⟨V,b',T',hv,hb',hb'',ht',hf⟩ := hr
  rw [count_induced] at hv
  have hp := zero_lt_one.trans_le (hm.trans (price_le (k+1) hm))
  have hY := zero_lt_one.trans_le hy
  have hM := zero_lt_one.trans_le hm'
  refine ⟨V ∩ S,b*b',T'/b+T,?_,Nat.mul_pos hs.bpos hb',?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_left (by positivity) hM (accumulated_ge k hm hm')).trans hv
  · rw [Nat.cast_mul]
    apply mul_le_mul _ hb'' (Nat.cast_nonneg _) (by positivity)
    linarith [hs.ble,price_le (k+1) hm]
  · have h1 : |T'| ≤ M' * (price (k+1) M * L * Y^((k+1)+1)) := by
      rw [← mul_assoc M']
      exact ht'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (Nat.le_succ _))
        (by positivity))
    exact (pair_bound hs.bpos hm' (by positivity) h1 hs.size).trans
      (le_of_eq (by unfold accumulated; ring))
  intro u hu
  obtain ⟨hu',hu⟩ := mem_inter.mp hu
  exact hs.reconstruct hh hl hm hm' hb' hu (hf u hu')

end

open ArrayChowla.PrimeTwist
universe u

variable {Y Q δ M M' : ℝ} {k : ℕ}

/-- The extra factor M in the lower bound on h pays for all future scale changes.
A single spare power of Q will absorb it uniformly. -/
def Works (k : ℕ) (Y Q δ M : ℝ) : Prop :=
  let P := dyadicPrimes Q
  ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {E : Edges α}
    {x : α → ℝ} {f : α → ℝ[X]} {h L : ℝ}, Positions E x P Y Q → Balanced E →
    δ * (Fintype.card α:ℝ) * (P.card:ℝ)^2 ≤ countEdges E univ univ →
    1 ≤ L → Q^4 * (M * L) ≤ h → (∀ r, (f r).natDegree ≤ k) → Compatible E x f k 1 Q h L →
    Result E x f P k Y h L M

theorem work_zero (ht : Top.{u} Y Q δ M 1) (hm : 1 ≤ M) : Works.{u} 0 Y Q δ M := by
  intro α inst dec ne E x f h L hp hsym hc hL _ hf _
  have hq := hp.qpos
  have hphi : Phase E (fun _ => 0) 1 (1/(10*Q^(3*1))) := by
    intro a l p q _
    apply Near.of_abs
    simp only [mul_zero,sub_zero,abs_zero]
    positivity
  obtain ⟨S,_,_,_,_,_,hedge,_,_⟩ := ht hp hsym le_rfl hc hphi
  have hY := hp.ypos
  have hM := zero_lt_one.trans_le hm
  have hl := zero_lt_one.trans_le hL
  refine ⟨S,1,0,le_trans (le_of_eq (by ring)) hedge,by decide,by simpa using hm,?_,?_⟩
  · rw [abs_zero]; positivity
  intro r _
  refine ⟨(f r).coeff 0,0,by simp,?_⟩
  intro t _
  have he : (f r).eval t = (f r).coeff 0 := by
    conv_lhs => rw [eq_C_of_natDegree_le_zero (hf r),eval_C]
  simp [integerPart,he,mul_nonneg hM.le hl.le]

theorem work_step (hy : 12 ≤ Y) (ht : Top.{u} Y Q δ M (k+1))
    (hm : 1 ≤ M) (hm' : 1 ≤ M')
    (ih : Works.{u} k Y Q (1/(2*M)) M') :
    Works.{u} (k+1) Y Q δ (accumulated k M M') := by
  intro α inst dec ne E x f h L hp hsym he hL hh hf hc
  have hY := hp.ypos
  have hQ := hp.qpos
  have hl := zero_lt_one.trans_le hL
  have hM := zero_lt_one.trans_le hm
  have hprice := hm.trans (price_le (k+1) hm)
  have hprice0 := zero_lt_one.trans_le hprice
  have hp' : price (k+1) M * M' ≤ accumulated k M M' := by
    unfold accumulated
    exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hm')
  have hn : 10 ≤ accumulated k M M' := by
    have hn' := (le_mul_of_one_le_right hprice0.le hm').trans hp'
    linarith [price_ge (k+1) hm]
  have hh' : Q^4 * (10*L) ≤ h := by
    apply le_trans _ hh
    gcongr
  obtain ⟨S,b,g,a,T,hs,hd⟩ := ht.step hp hsym hy hL hh' hm he hf hc
  have hsize : (Fintype.card α:ℝ) ≤ 2*Y := by simpa using hp.card_bound univ
  have hnext := next_density hsize hM hs
  have hscale : Q^4 * (M' * (price (k+1) M * L)) ≤ h := by
    apply le_trans _ hh
    rw [← mul_assoc M',mul_comm M']
    gcongr
  have hout := ih (hp.sub (induced_le E S)) (hsym.induced S) hnext
    (one_le_mul_of_one_le_of_one_le hprice hL) hscale hd.degree hd.comparison
  exact hd.combine hp.hY (lt_of_lt_of_le (by positivity) hh') hl hm hm' (dyadicPrimes Q) hout

end Poly
end
end ArrayChowla.Lift
end

-- Chowla.Lift.Margin
/-! # Power margins for a bounded number of density losses -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter

variable {a b N δ A Q : ℝ} {n : ℕ}

/-- A finite loss A/δ^n still leaves an inverse power of the number of primes.
The threshold depends only on the fixed parameters A, a, b, n. -/
theorem eventually_shrink (ha : a*(n:ℝ) < b) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, 0 < δ → N^(-a) ≤ δ →
      N^(-b) ≤ δ^n/A := by
  filter_upwards [eventually_gt_atTop 0,Paths.absorb
    (by linarith : -b < -a*(n:ℝ)) A] with N hN h
  intro δ _ hd
  rw [le_div_iff₀ hA,mul_comm]
  rw [Real.rpow_mul_natCast hN.le] at h
  exact h.trans (pow_le_pow_left₀ (by positivity) hd n)

theorem eventually_afford (ha : a*(n:ℝ) < 1) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ δ Q : ℝ, 0 < δ → 0 < Q → N ≤ 3*Q →
      N^(-a) ≤ δ → A/δ^n ≤ Q := by
  filter_upwards [eventually_gt_atTop 0, eventually_shrink ha
    (by positivity : 0 < 3*A)] with N hN h
  intro δ Q hd _ hle hlo
  have h1 := h δ hd hlo
  rw [Real.rpow_neg_one, ← one_div,div_le_div_iff₀ hN (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith only [h1,mul_le_mul_of_nonneg_left hle (pow_nonneg hd.le n)]

theorem next_margin (ha : 0 < a) (n : ℕ) :
    0 < min densityGap (a/(n+1)) ∧ min densityGap (a/(n+1)) * n < a := by
  have hg : 0 < densityGap := by unfold densityGap; positivity
  have hp : 0 < a/(n+1) := by positivity
  refine ⟨lt_min hg hp,?_⟩
  have h := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp
    (min_le_right densityGap (a/(n+1)))
  linarith [lt_min hg hp]

theorem one_le_loss (hA : 1 ≤ A) (hd : 0 < δ) (hd' : δ ≤ 1) (n : ℕ) :
    1 ≤ A/δ^n := (one_le_div (by positivity)).mpr ((pow_le_one₀ hd.le hd').trans hA)

theorem density_pos (hN : 0 < N) (hd : N^(-a) ≤ δ) : 0 < δ :=
  (Real.rpow_pos_of_pos hN _).trans_le hd

theorem gap_mono (hN : 1 ≤ N) (ha : a ≤ b) (hd : N^(-a) ≤ δ) : N^(-b) ≤ δ :=
  (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg ha)).trans hd

end Poly
end
end ArrayChowla.Lift
end

-- Chowla.Lift.UniformPoly
/-! # Polynomial logarithmic lifting with uniformity over all changing data -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

open Filter ArrayChowla.PrimeTwist ErdosGRH
universe u

/-- One application in terms of the cost bound M. -/
theorem eventually_top (hGRH : DirichletLNonvanishingRightOfHalf)
    (k : ℕ) (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ,
      Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y → ∀ δ : ℝ,
      ((dyadicPrimes Q).card:ℝ)^(-densityGap) ≤ δ → δ ≤ 1 →
      Top.{u} Y Q δ (A/δ^1024) k := by
  obtain ⟨A,hA,hs⟩ := scalar.{u} hGRH k hk
  refine ⟨A,hA,?_⟩
  filter_upwards [hs] with Y hy
  intro Q hq hu δ hd hd' α inst dec ne E x φ H hp he hH hc hφ
  have hh := hy Q hq hu hp he hH hd hd' hc hφ
  unfold Scalar at hh
  rwa [one_div (A/δ^1024),inv_div]

/-- A uniform induction result, including a polynomial allowance on the
input height. -/
def Uniform (k : ℕ) : Prop :=
  ∃ (A : ℝ) (n : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      ∀ δ : ℝ, ((dyadicPrimes Q).card:ℝ)^(-a) ≤ δ → δ ≤ 1 →
      Works.{u} k Y Q δ (A/δ^n)

theorem uniform_zero (hGRH : DirichletLNonvanishingRightOfHalf) : Uniform.{u} 0 := by
  obtain ⟨A,hA,hs⟩ := eventually_top.{u} hGRH 1 (by decide)
  refine ⟨A,1024,densityGap,hA,by unfold densityGap; positivity,?_⟩
  filter_upwards [hs,eventually_scale hGRH] with Y hy hc
  intro Q hq hu δ hd hd'
  have hδ := density_pos (hc _ hq hu).npos hd
  exact @work_zero.{u} Y Q δ (A/δ^1024) (@hy Q hq hu δ hd hd')
    (one_le_loss hA hδ hd' 1024)

def totalCost (k : ℕ) (A B : ℝ) (n : ℕ) :=
  2 * expense (k+1) * A^2 * (B * (2*A)^n)

def totalPower (n : ℕ) := 1024 * (2+n)

theorem total_cost_eq {A B δ : ℝ} (k n : ℕ) :
    accumulated k (A/δ^1024) (B / (1/(2*(A/δ^1024)))^n) =
      totalCost k A B n / δ^(totalPower n) := by
  unfold accumulated price totalCost totalPower
  rw [one_div, inv_pow, div_inv_eq_mul,← mul_div_assoc, div_pow, div_pow,
    pow_mul, pow_add, div_mul_eq_div_div]
  ring

theorem total_cost_ge {A B : ℝ} (k n : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    1 ≤ totalCost k A B n := by
  have he := (by norm_num : (1:ℝ) ≤ 10).trans (expense_lb (k+1)).1
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) he) (one_le_pow₀ hA))
    (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by linarith)))

theorem uniform_step (hGRH : DirichletLNonvanishingRightOfHalf)
    {k : ℕ} (ih : Uniform.{u} k) : Uniform.{u} (k+1) := by
  obtain ⟨B,n,a,hB,ha,hrec⟩ := ih
  obtain ⟨A,hA,hnext⟩ := eventually_top.{u} hGRH (k+1) (Nat.succ_pos _)
  let b := min densityGap (a/((1024:ℕ)+1:ℝ))
  have hgap := next_margin ha 1024
  refine ⟨totalCost k A B n,totalPower n,b,total_cost_ge k n hA hB,hgap.1,?_⟩
  have hA' := zero_lt_one.trans_le hA
  have hshrink := eventually_shrink hgap.2 (by positivity : (0:ℝ) < 2*A)
  filter_upwards [hrec,hnext,eventually_scale hGRH,eventually_counts hGRH hshrink]
    with Y hr ht hs hl
  intro Q hq hu δ hd hd'
  have hy := hs _ hq hu
  have hδ := density_pos hy.npos hd
  have h1 := gap_mono (by linarith [hy.n16]) (show b ≤ densityGap from min_le_left _ _) hd
  let M := A/δ^1024
  have hM : 1 ≤ M := one_le_loss hA hδ hd' _
  have hbnd (r : ℝ) (hr : 1 ≤ r) : 0 < 1/(2*r) ∧ 1/(2*r) ≤ 1 := by
    have htwo : 1 ≤ 2*r := by linarith only [hr]
    have hpos := zero_lt_one.trans_le htwo
    exact ⟨one_div_pos.mpr hpos, (div_le_iff₀ hpos).mpr (by simpa only [one_mul] using htwo)⟩
  have h2 : ((dyadicPrimes Q).card:ℝ)^(-a) ≤ 1/(2*M) := by
    apply (hl Q hq hu δ hδ hd).trans
    unfold M
    exact le_of_eq (by field_simp)
  have finish (r : ℝ) (hr₁ : 1 ≤ r) (htop : Top.{u} Y Q δ r (k+1))
      (hr₂ : ((dyadicPrimes Q).card:ℝ)^(-a) ≤ 1/(2*r)) :
      Works.{u} (k+1) Y Q δ (accumulated k r (B / (1/(2*r))^n)) := by
    obtain ⟨hrp,hrle⟩ := hbnd r hr₁
    exact @work_step.{u} Y Q δ r (B / (1/(2*r))^n) k (by linarith only [hy.y16])
      htop hr₁ (one_le_loss hB hrp hrle n) (@hr Q hq hu _ hr₂ hrle)
  rw [← total_cost_eq]
  exact @finish M hM (@ht Q hq hu δ h1 hd') h2

theorem uniform (hGRH : DirichletLNonvanishingRightOfHalf) (k : ℕ) : Uniform.{u} k := by
  induction k with
  | zero => exact uniform_zero hGRH
  | succ k ih => exact uniform_step hGRH ih

end

section

open Filter ArrayChowla.PrimeTwist ErdosGRH
universe u

def UniformResult (k D : ℕ) : Prop :=
  ∃ (A : ℝ) (n : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {h δ E₀ : ℝ} {b₀ : ℕ},
        Positions E x P Y Q → Balanced E → 1 ≤ E₀ → Q^5 * E₀ ≤ h →
        (P.card : ℝ)^(-a) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ 1/δ^D → (∀ i, (f i).natDegree ≤ k) →
        Compatible E x f k b₀ Q h E₀ →
        Result E x f P k Y h E₀ (A/δ^n)

theorem uniform_result (hGRH : DirichletLNonvanishingRightOfHalf) (k D : ℕ) :
    UniformResult.{u} k D := by
  obtain ⟨A,n,a,hA,ha,h⟩ := uniform.{u} hGRH k
  let b := min a (1/((n:ℝ)+1))
  have hA0 := zero_lt_one.trans_le hA
  have hb : 0 < b := lt_min ha (by positivity)
  have hb' : b*(n:ℝ) < 1 := by
    have h1 : b ≤ 1/((n:ℝ)+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hcost := eventually_afford hb' hA0
  refine ⟨A,n+D,b,hA,hb,?_⟩
  filter_upwards [h,eventually_scale hGRH,eventually_counts hGRH hcost]
    with Y hY hs hQ
  intro Q hlo hup P α inst dec ne E x f h δ E₀ b₀ hp hsym hE hh hd hd' he hb₀ hb' hf hc
  have hsc := hs Q hlo hup
  have hq := hp.qpos
  have hδ := density_pos hsc.npos hd
  have hl := zero_lt_one.trans_le hE
  have hd1 := gap_mono (by linarith [hsc.n16]) (show b ≤ a from min_le_left _ _) hd
  have hm : A/δ^n ≤ Q := hQ Q hlo hup δ Q hδ hq hsc.count hd
  have ht : Q^4 * (A/δ^n * E₀) ≤ h := by
    calc
      _ ≤ Q^4 * (Q*E₀) := by gcongr
      _ = Q^5 * E₀ := by ring
      _ ≤ h := hh
  have hr := hY Q hlo hup δ hd1 hd' hp hsym he hE ht
    (clear_degree hf b₀) (clear_input hc)
  have hM := zero_lt_one.trans_le (one_le_loss hA hδ hd' n)
  apply (clear_output hb₀ hp.ypos hl hM hr).mono hp.ypos hl (by positivity)
  exact (mul_le_mul_of_nonneg_left hb' hM.le).trans (le_of_eq (by
    rw [div_mul_div_comm,mul_one,pow_add]))

end

end Poly
end
end ArrayChowla.Lift
end

-- Chowla.Lift.Lipschitz
/-! # Polynomial logarithmic lifting on the prescribed graph -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter ArrayChowla.PrimeTwist ErdosGRH
universe u

def SmoothConclusion {α : Type*} (E : Edges α) (x : α → ℝ) (f : α → ℝ[X])
    (P : Finset ℕ) (k : ℕ) (Y h L M : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (T : ℝ), Y * (P.card:ℝ)^2 / M ≤ countEdges E S S ∧
    0 < b ∧ (b:ℝ) ≤ M ∧ |T| ≤ M * L * Y^(k+1) ∧
    ∀ a ∈ S, Smooth (f a) k b (h*x a) h Y T (M*L)

/-- The polynomial lifting theorem. All choices, including the common
denominator and the surviving vertices, are independent of the enlargement
and derivative order. -/
theorem polynomial (hGRH : DirichletLNonvanishingRightOfHalf) (k D : ℕ) :
    ∃ (A : ℝ) (n : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {h δ E₀ : ℝ} {b₀ : ℕ},
        Positions E x P Y Q → Balanced E → 1 ≤ E₀ → Q^5 * E₀ ≤ h →
        (P.card : ℝ)^(-a) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ 1/δ^D → (∀ i, (f i).natDegree ≤ k) →
        Compatible E x f k b₀ Q h E₀ →
        SmoothConclusion E x f P k Y h E₀ (A/δ^n) := by
  obtain ⟨A,n,a,hA,ha,ht⟩ := uniform_result.{u} hGRH k D
  refine ⟨A,n,a,hA,ha,?_⟩
  filter_upwards [ht,eventually_scale hGRH] with Y hY hs
  intro Q hq hu P α inst dec ne E x f h δ E₀ b₀ hp hsym hE hh hd hd' he hb hb' hf hc
  have hQ := hp.qpos
  have hδ := density_pos (hs Q hq hu).npos hd
  have h0 := zero_lt_one.trans_le hA
  have h1 := zero_lt_one.trans_le hE
  have h2 : 0 < h := lt_of_lt_of_le (by positivity) hh
  obtain ⟨S,b,T,hc',hpos,hle,hT,hg⟩ := hY Q hq hu hp hsym hE hh hd hd' he hb hb' hf hc
  exact ⟨S,b,T,hc',hpos,hle,hT,fun i hi => (hg i hi).toSmooth (hf i) h2 hp.ypos
    (hp.scale i).1 (by positivity) hT⟩

/-- Lipschitz form used for passage to an abelian phase on integer rows. -/
theorem lipschitz (hGRH : DirichletLNonvanishingRightOfHalf) (k D : ℕ) :
    LipschitzTheorem.{u} k D := by
  obtain ⟨A,n,a,hA,ha,ht⟩ := polynomial.{u} hGRH k D
  have hF : 1 ≤ lipFactor k := le_max_left _ _
  refine ⟨lipFactor k * A,n,a,one_le_mul_of_one_le_of_one_le hF hA,ha,?_⟩
  filter_upwards [ht,eventually_scale hGRH] with Y hY hs
  intro Q hq hu P α inst dec ne E x f h δ E₀ b₀ hp hsym hE hh hd hd' he hb hb' hf hc
  have hQ := hp.qpos
  have hδ := density_pos (hs Q hq hu).npos hd
  have h0 := zero_lt_one.trans_le hA
  have h1 := zero_lt_one.trans_le hE
  have h2 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hy := hp.ypos
  obtain ⟨S,b,T,hc',hpos,hle,hT,hg⟩ := hY Q hq hu hp hsym hE hh hd hd' he hb hb' hf hc
  have hle' : A/δ^n ≤ lipFactor k * A/δ^n :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left h0.le hF) (by positivity)
  refine ⟨S,b,T,(div_le_div_of_nonneg_left (by positivity) (by positivity) hle').trans hc',
    hpos,hle.trans hle',hT.trans ?_,?_⟩
  · gcongr
  intro i hi
  rw [mul_div_assoc,mul_assoc]
  exact (hg i hi).toLocal h2 (by linarith [(hs Q hq hu).y16]) (hp.scale i).1 (by positivity)

end Poly
end
end ArrayChowla.Lift
end

-- Chowla.PrimeTwist.GeometryBudget
/-!
# Fitting the strip estimates to the density left by the lifts

The surviving density beats a fixed negative power of the prime
count. The height needed for the strip tests is bounded by a fixed
constant times the square root of the ambient scale.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift ArrayChowla.Paths ArrayChowla

variable {r N A : ℕ} {d K Y ρ : ℝ}

/-- Maximal small-loss exponent used for the chart error. -/
def smallLoss (r : ℕ) : ℝ := 1 / (4 * ((r : ℝ) + 1))

theorem smallLoss_pos (r : ℕ) : 0 < smallLoss r := by unfold smallLoss; positivity

theorem smallLoss_le (r : ℕ) : smallLoss r ≤ 1 := by
  rw [smallLoss, div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) r]

theorem smallLoss_mul (r : ℕ) : smallLoss r * (r : ℝ) ≤ 1/4 := by
  rw [smallLoss, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

def sampleLoss (N A : ℕ) := enlargedError N A 1

theorem sampleLoss_one (N A : ℕ) : 1 ≤ sampleLoss N A := enlargedError_ge _ _ zero_le_one

theorem enlargedError_eq (N A : ℕ) (hK : 0 ≤ K) :
    enlargedError N A K = sampleLoss N A * K := by
  rw [sampleLoss, enlargedError, enlargedError, max_mul_of_nonneg _ _ hK]
  congr 1 <;> ring

def testConst (r N A : ℕ) :=
  (32 * ((r : ℝ) + 1) * sampleLoss N A + 1) ^ r *
    (48 * ((A : ℝ) + 1) * detectionMain + 2)

theorem testHeight_power (hY : 1 ≤ Y) (hK : 1 ≤ K) (hk : K ≤ Y ^ smallLoss r)
    (hρ : Y ^ (-(1 : ℝ)/4) ≤ ρ) (N A : ℕ) :
    testHeight r A (enlargedError N A K) ρ ≤ testConst r N A * Y ^ ((1 : ℝ)/2) := by
  have hy := zero_lt_one.trans_le hY
  have hρ' : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hs := sampleLoss_one N A
  have hs₀ := zero_lt_one.trans_le hs
  have hk₀ := zero_le_one.trans hK
  have hh := detectionMain_pos
  let M := 32 * ((r : ℝ) + 1) * sampleLoss N A + 1
  let L := 48 * ((A : ℝ) + 1) * detectionMain + 2
  have hm : 32 * ((r : ℝ) + 1) * enlargedError N A K + 1 ≤ M * Y ^ smallLoss r := by
    rw [enlargedError_eq _ _ hk₀]
    unfold M
    rw [add_mul, one_mul, mul_assoc (32 * _)]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hk hs₀.le) (by positivity)) (hK.trans hk)
  have hl : 48 * ((A : ℝ) + 1) * detectionMain / ρ + 2 ≤ L * Y ^ ((1 : ℝ)/4) := by
    have hρ₁ : 1 / ρ ≤ Y ^ ((1 : ℝ) / 4) := by
      have h := one_div_le_one_div_of_le (by positivity) hρ
      rw [neg_div, Real.rpow_neg hy.le, one_div (Y ^ ((1 : ℝ)/4))⁻¹, inv_inv] at h
      exact h
    unfold L
    rw [add_mul, div_eq_mul_one_div]
    exact add_le_add (mul_le_mul_of_nonneg_left hρ₁ (by positivity))
      (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hY (by norm_num)))

  have he := hK.trans (enlargedError_ge N A hk₀)
  have hm₀ : 0 ≤ M := by unfold M; positivity
  have hl₀ : 0 ≤ L := by unfold L; positivity
  have he₀ := zero_le_one.trans he
  refine (testHeight_le r A hρ' he).trans ?_
  calc
    _ ≤ (M * Y ^ smallLoss r) ^ r * (L * Y ^ ((1 : ℝ)/4)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hm _) hl (by positivity) (by positivity)
    _ = testConst r N A * Y ^ (smallLoss r * r + (1 : ℝ)/4) := by
      rw [mul_pow, Real.rpow_add hy, Real.rpow_mul_natCast hy.le]
      change _ = M^r * L * _
      ring
    _ ≤ _ := by
      have hc : 0 ≤ testConst r N A := mul_nonneg (pow_nonneg hm₀ _) hl₀
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hY (by linarith [smallLoss_mul r])) hc

theorem eventually_geometry_budget (r N A : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ K ρ : ℝ, 1 ≤ K → K ≤ Y ^ smallLoss r → Y ^ (-(1 : ℝ)/4) ≤ ρ →
      testHeight r A (enlargedError N A K) ρ ≤ Y := by
  have he := Paths.absorb (show (1 : ℝ)/2 < 1 by norm_num) (testConst r N A)
  filter_upwards [eventually_ge_atTop 1, he] with Y hY he
  intro K ρ hK hk hρ
  exact (testHeight_power hY hK hk hρ N A).trans (by simpa using he)

theorem eventually_side_budget (A : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ d : ℝ, 0 < d → d ≤ 1 → N ^ (-densityGap) ≤ 8*d →
      48 * ((A : ℝ) + 1) * detectionError * N ^ (-(2 : ℝ)/3) ≤ CentralLift.sideSize d ^ 2 ∧
      N ^ (-(1 : ℝ)/4) ≤ CentralLift.sideSize d ^ 2 := by
  have h := ((bound_side 1 1 arithmeticConst_pos).div (by norm_num : (0:ℝ) < 2)).pow 2
  have he := h.absorb (show densityGap * ((7 * 2 : ℕ) : ℝ) < 1/4 by unfold densityGap; norm_num)
  have hg := Paths.absorb (show -(2:ℝ)/3 < -(1:ℝ)/4 by norm_num)
    (48 * ((A : ℝ) + 1) * detectionError)
  filter_upwards [he, hg] with N he hg
  intro d hd hd' hN
  have hh : N ^ (-(1 : ℝ)/4) ≤ CentralLift.sideSize d ^ 2 := by
    simpa only [neg_div, CentralLift.sideSize] using he d d ⟨hd, hd', by simp⟩ hN
  exact ⟨hg.trans hh, hh⟩

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.GraphTransfer
/-!
# Transferring the actual iterated lift

The support condition keeps the mass unchanged upon restriction to
the retained vertices. The comparison correction supplies exactly
the coefficient divisibility consumed by rational clearance.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift ArrayChowla

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
  {F : CentralLift.Geometry ι α} {V : Finset ι} {E G : Edges ι}
  {τ : ι → CentralLift.Coeff} {d Y : ℝ} {M : ℕ}

omit [Fintype α] [DecidableEq ι] in
theorem support_count {E : Edges ι} {V : Finset ι}
    (h : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → x ∈ V ∧ y ∈ V) :
    countEdges E univ univ = countEdges E V V := by
  have he : ∀ x y, x ∉ V ∨ y ∉ V → (E x y).card = 0 := by
    intro x y hx
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨⟨p,q⟩, hpq⟩
    exact hx.elim (fun h' => h' (h hpq).1) (fun h' => h' (h hpq).2)
  unfold countEdges
  congr 1
  symm
  calc
    _ = ∑ x ∈ V, ∑ y : ι, (E x y).card :=
      sum_congr rfl fun x _ => sum_subset (subset_univ _) fun y _ hy => he x y (.inr hy)
    _ = _ := sum_subset (subset_univ _) fun x _ hx => sum_eq_zero fun y _ => he x y (.inl hx)

omit [Fintype α] in
theorem terminal_mass (g : CentralLift.Terminal F Y d E G V M τ)
    (hP : F.pos.P = dyadicPrimes F.pos.Q) (hp : 0 < ((dyadicPrimes F.pos.Q).card : ℝ)) :
    CentralLift.sideSize d ^ 2 * Y ≤ edgeMass F.pos.Q G V := by
  have h := g.mass
  rw [support_count g.support] at h
  change CentralLift.sideSize d ^ 2 * (Y * (F.pos.P.card : ℝ)^2) ≤ countEdges G V V at h
  rw [hP] at h
  rw [edgeMass, le_div_iff₀ (by positivity), mul_assoc]
  exact h

def OriginalEdges (F : CentralLift.Geometry ι α) (B : Bracket α)
    (K h : ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (E : Edges ι) : Prop :=
  ∀ ⦃i j p q⦄, (p,q) ∈ E i j →
    ∃ (c : α → ℤ) (D : ℕ → ℤ),
      Nonempty (PolynomialEdge B F.pos.d (v i) (v j) (z i) (z j) p q c D K
        (h * F.pos.X i / q) (h / F.pos.Q)) ∧ F.Comp F.base (i,p) (j,q) c D

theorem terminal_raw (g : CentralLift.Terminal F Y d E G V M τ)
    {B : Bracket α} {W : α → ℝ} {A : ℕ} {K h : ℝ}
    {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
    (he : OriginalEdges F B K h v z E)
    (hv : ∀ i ∈ V, HorizontalControl W F.pos.d A K h Y (F.pos.X i) (v i)) :
    RawGraph B W F.pos.d A M K h Y F.pos.Q F.pos.X v z τ G V := by
  refine ⟨g.support, hv, ?_⟩
  intro i j p q hpq
  obtain ⟨c, D, hh, hc⟩ := he (g.sub i j hpq)
  have hl := g.correction.2 hpq hc
  exact ⟨c, D, hh, fun s hs hs' => hl s hs hs'⟩

end ArrayChowla.PrimeTwist.Spectrum
end
