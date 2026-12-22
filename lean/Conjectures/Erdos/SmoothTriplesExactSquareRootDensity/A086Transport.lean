import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A062Direct
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A064Transport

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Transport.Costs
/-! # Quantitative admissibility of the full factorization list -/

noncomputable section
noncomputable section
open OAI.Erdos3

namespace ArrayChowla.Transport

namespace Cost

variable {f g : Data → ℕ}

lemma coord (hg : Cost g) (hf : Cost f) :
    Cost (fun u => coordCap u.d (g u) (f u)) := by
  unfold coordCap coordGrid
  simp only [pow_mul]
  exact ((dim.mul hg).mul hf).sup (hg.dim_pow.dim_pow.mul hf)

lemma chart : Cost (fun u => chartHeight u.d u.H) := by
  unfold chartHeight rationalSolveHeight
  simp only [pow_add, pow_mul]
  exact height.sup ((dim.dim_pow.down (fun u => Nat.factorial_le_pow u.d)).mul
    ((height.dim_pow.dim_pow.mul height.dim_pow).dim_pow))

lemma project (hf : Cost f) :
    Cost (fun u => projectionCap u.d u.H (f u)) := chart.coord hf

lemma piece (hf : Cost f) : Cost (fun u => pieceCap u.d u.H (f u)) :=
  height.coord hf.project

lemma step (hf : Cost f) : Cost (fun u => stepCost u.d (f u)) := by
  have h : Cost (fun u => width (f u) (f u)) := by
    apply ((hf.mul hf).add (const 1)).down
    intro u
    apply Nat.ceil_le.mpr
    simp
  exact hf.mul (((const 2).mul h).add (const 1)).dim_pow

lemma affine (hf : Cost f) (s : ℕ) : Cost (fun u => affineCost s (f u)) :=
  ((const ((s+1)*2^s)).mul hf).mul (const (4^s))

lemma iterate (T : Data → ℕ → ℕ)
    (ht : ∀ {f : Data → ℕ}, Cost f → Cost (fun u => T u (f u)))
    (hf : Cost f) (n : ℕ) : Cost (fun u => (T u)^[n] (f u)) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ht ih

variable (s C K : ℕ)

lemma common : Cost (fun u => commonCost s u.d u.H (productCap C K u.d u.H) u.D) := by
  apply Cost.project
  exact iterate (fun u => advance s u.d u.H (productCap C K u.d u.H))
    (fun hf => (hf.sup (hf.piece.affine s)).product C K) input _

lemma output : Cost (fun u => globalCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  iterate (fun u => combine u.d u.H (commonCost s u.d u.H (productCap C K u.d u.H) u.D)
    (productCap C K u.d u.H))
    (fun hf => ((height.coord (common s C K)).sup hf).product C K) (const 1) _

lemma residual : Cost (fun u => residualCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  (input.sup ((output s C K).affine s)).product C K

lemma tests : Cost (fun u => testCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  (dim.mul (common s C K)).mul ((((common s C K).step.add (const 1)).pow (length s)).down
    (fun _ => nodes_le _ _))

lemma list : Cost (fun u => listCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  (common s C K).step.pow (length s)

end Cost

def envelope (s C K d H D : ℕ) :=
  let m := productCap C K d H
  max (max (commonCost s d H m D) (globalCost s d H m D))
    (max (residualCost s d H m D) (max (testCost s d H m D) (listCost s d H m D)))

theorem envelope_bound (s C K : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ p : ℝ, 0 ≤ p → ∀ d H D : ℕ, (d:ℝ) ≤ p →
      (H:ℝ) ≤ Real.exp p → (D:ℝ) ≤ Real.exp p →
      (envelope s C K d H D : ℝ) ≤ Real.exp ((p+B)^B) := by
  have h : Cost (fun u => envelope s C K u.d u.H u.D) :=
    ((Cost.common s C K).sup (Cost.output s C K)).sup ((Cost.residual s C K).sup
      ((Cost.tests s C K).sup (Cost.list s C K)))
  obtain ⟨B,hB,h⟩ := h.bound
  exact ⟨B,hB,fun p hp d H D hd hh hb => h ⟨d,H,D,p,hp,hd,hh,hb⟩⟩

end ArrayChowla.Transport
end
end

-- Chowla.Transport.Envelope
/-! # A single cap and an arbitrary accuracy for all trajectories -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 Filter
open scoped BigOperators

namespace ArrayChowla.Transport
open ArrayChowla.Law ArrayChowla.Sieve

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {H D P T W X c m A R : ℕ} {N : ℝ}

lemma Controlled.enlarge {G : Subgroup (Orbit F.realification)}
    (h : Controlled (progression F.realification) G (Quality F e N D)
      (Quality F e (P*N) A) (Quality F e N R) P (T*X) c m)
    (hx : 0 < X) (ha : A ≤ X) (hr : R ≤ X) (hc : c ≤ X) (hm : m ≤ X) :
    Controlled (progression F.realification) G (Quality F e N D)
      (Quality F e (P*N) X) (Quality F e N X) P T 1 X := by
  intro g
  obtain ⟨E,hE,he,S,hS,hs,hrow⟩ := h g
  refine ⟨E,hE,?_,S,hS.trans hm,?_,?_⟩
  · rw [one_mul]
    apply Nat.le_of_mul_le_mul_left _ hx
    rw [← mul_assoc, mul_comm X T]
    exact he.trans (Nat.mul_le_mul_right _ hc)
  · intro z hz
    exact ⟨(hs z hz).1.mono ha, (hs z hz).2⟩
  · intro p hp he b a r har hg
    obtain ⟨z,hz,hl,hr',ht⟩ := hrow p hp he b a r har hg
    exact ⟨z,hz,hl,hr',ht.mono hr⟩

variable [Fintype ι] {C K : ℕ}

theorem Target.factor_of_operations (A : Target F) (hs : 1 ≤ s) (hH : 1 ≤ H)
    (hF : ∀ j, Spanned e H (F.layer j)) (hA : ∀ j, Spanned e H (A.space j))
    (h : Operations F e (productCap C K (Fintype.card ι) H))
    (hr : ∀ j : ℕ, 0 < j → j ≤ s → Recurs j P (T*X) W)
    (hx : 0 < X) (he : envelope s C K (Fintype.card ι) H D ≤ X)
    (hN : 1 ≤ N) (hw : W < P) (hsmall : ((2:ℝ)^s + 1)*W*(X:ℝ)^2 < N) :
    Controlled (progression F.realification) A.real.group
      (Quality F e N D) (Quality F e (P*N) X) (Quality F e N X) P T 1 X := by
  simp only [envelope, max_le_iff] at he
  refine (A.descent hs hH hF hA h hr hN hw ?_).enlarge hx he.1.2 he.2.1
    he.2.2.1 he.2.2.2
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr he.1.1) _) (by positivity)) hsmall

def cap (B : ℕ) (p : ℝ) := ⌈Real.exp ((p+B)^B)⌉₊

lemma cap_pos (B : ℕ) (p : ℝ) : 0 < cap B p := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem uniform_room (s C K : ℕ) :
    ∃ B w : ℕ, 2 ≤ B ∧ 0 < w ∧ ∀ᶠ T : ℕ in atTop,
      ∀ u : ℝ, 0 ≤ u → ∀ d H D : ℕ, (d:ℝ) ≤ u →
      (H:ℝ) ≤ Real.exp u → (D:ℝ) ≤ Real.exp u →
      ∀ P : ℕ, 2^((T*cap B u)^w) ≤ P →
        envelope s C K d H D ≤ cap B u ∧ (T*cap B u)^w < P ∧
        ∀ j, 0 < j → j ≤ s → Recurs j P (T*cap B u) ((T*cap B u)^w) := by
  obtain ⟨w,hw,hrec⟩ := prime_recurrence_uniform s
  obtain ⟨B,hB,hcost⟩ := envelope_bound s C K
  obtain ⟨T₀,h₀⟩ := eventually_atTop.mp hrec
  refine ⟨B,w,hB,hw,?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  intro u hu d H D hd hh hb P hp
  have hcap : envelope s C K d H D ≤ cap B u :=
    Nat.cast_le.mp ((hcost u hu d H D hd hh hb).trans (Nat.le_ceil _))
  exact ⟨hcap, Nat.lt_two_pow_self.trans_le hp,
    h₀ _ (hT.trans (Nat.le_mul_of_pos_right _ (cap_pos B u))) P hp⟩

end ArrayChowla.Transport
end
end

-- Chowla.Transport.Room
/-! # Converting the transport scales to the lower log-P condition -/

noncomputable section
noncomputable section
open OAI.Erdos3

namespace ArrayChowla.Transport

lemma Cost.cap (B : ℕ) : Cost (fun u => Transport.cap B u.p) := by
  refine ⟨(Polynomial.X + Polynomial.C B)^B + 1, fun u => ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom]
  exact ceil_exp_le_exp_add_one (pow_nonneg (add_nonneg u.hp (Nat.cast_nonneg _)) _)

lemma Cost.exp : Cost (fun u => ⌈Real.exp u.p⌉₊) := by
  refine ⟨Polynomial.X + 1, fun u => ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
  exact ceil_exp_le_exp_add_one u.hp

def repeatCount (R : ℕ) (u : ℝ) := R + ⌈Real.exp u⌉₊

def roomSize (s w R B : ℕ) (u : ℝ) :=
  let X := cap B u
  let W := (repeatCount R u * X)^w
  X + W + ((2^s+1)*W*X^2) + 1

lemma room_cost (s w R B : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      ((roomSize s w R B u : ℕ):ℝ)^20 ≤ Real.exp ((u+C)^C) := by
  have hX := Cost.cap B
  have hW := (((Cost.const R).add Cost.exp).mul hX).pow w
  have hr : Cost (fun v => roomSize s w R B v.p) :=
    ((hX.add hW).add (((Cost.const (2^s+1)).mul hW).mul (hX.pow 2))).add (Cost.const 1)
  obtain ⟨C,hC,h⟩ := (hr.pow 20).bound
  refine ⟨C,hC,?_⟩
  intro u hu
  let v : Data := ⟨0,0,0,u,hu,by simpa using hu,by simp [Real.exp_nonneg],by simp [Real.exp_nonneg]⟩
  rw [← Nat.cast_pow]
  exact h v

lemma two_pow_of_le_log {P W : ℕ} (hw : 0 < W) (hl : (W:ℝ) ≤ Real.log P) :
    2^W ≤ P := by
  have hp : 0 < (P:ℝ) := by
    by_contra! hn
    have hp := le_antisymm hn (Nat.cast_nonneg _)
    rw [hp,Real.log_zero] at hl
    exact (Nat.cast_pos.mpr hw).not_ge hl
  have h : (2:ℝ)^W ≤ P := by
    calc
      _ ≤ Real.exp 1 ^ W :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
      _ = Real.exp W := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hp)
  exact_mod_cast h

lemma finite_room (s w R B : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ P H₀ H : ℕ, H₀ ≤ H →
      (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P → Real.exp ((u+C)^C) ≤ H₀ →
      cap B u ≤ cap C u ∧ 2^((repeatCount R u*cap B u)^w) ≤ P ∧ 1 ≤ (H:ℝ) ∧
      ((2:ℝ)^s+1)*((repeatCount R u*cap B u : ℕ):ℝ)^w*(cap B u:ℝ)^2 < H := by
  obtain ⟨C,hC,h⟩ := room_cost s w R B
  refine ⟨C,hC,?_⟩
  intro u hu P H₀ H hH hl he
  let X := cap B u
  let W := (repeatCount R u*X)^w
  let Y := roomSize s w R B u
  have hX : 0 < X := cap_pos _ _
  have hT : 0 < repeatCount R u := (show 0 < ⌈Real.exp u⌉₊ from one_le_ceil_exp u).trans_le (Nat.le_add_left _ _)
  have hW : 0 < W := pow_pos (Nat.mul_pos hT hX) w
  have hY : Y = X + W + (2^s+1)*W*X^2 + 1 := rfl
  have hy : Y ≤ Y^20 := le_self_pow₀ (by omega) (by decide)
  have hb : Y^20 ≤ cap C u :=
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow]; exact (h u hu).trans (Nat.le_ceil _))
  have h₀ : (Y:ℝ)^20 ≤ H₀ := (h u hu).trans he
  have h₁ : Y^20 ≤ H₀ := by exact_mod_cast h₀
  have h₂ : (Y:ℝ) ≤ Real.log P := by
    have h' := Real.rpow_le_rpow (by positivity) h₀ (show 0 ≤ (1/20:ℝ) by norm_num)
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), show ((20:ℕ):ℝ)*(1/20) = 1 by
      norm_num, Real.rpow_one] at h'
    exact h'.trans hl
  refine ⟨(show X ≤ Y by omega).trans (hy.trans hb),
    two_pow_of_le_log hW ((Nat.cast_le.mpr (show W ≤ Y by omega)).trans h₂), ?_, ?_⟩
  · exact_mod_cast (show 1 ≤ H by omega)
  · have : (2^s+1)*W*X^2 < H := by omega
    unfold W X at this
    exact_mod_cast this

end ArrayChowla.Transport
end
end

-- Chowla.Transport.Products
/-! # Effective BCH bounds for the two kinds of factors -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace ArrayChowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s D q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {a r : Orbit F.realification} {N : ℝ}

abbrev wrap (F : NilpotentLieFiltration L s) :=
  F.realification.polynomialOrbitCoordinates (fun _ : Unit => 1)

lemma wrapped_slow (hN : 0 < N) :
    Slow F e N D a ↔
      F.PolynomialSlowBound e (fun _ : Unit => 1) (fun _ => N) D (wrap F a) :=
  slow_iff hN

lemma wrapped_grid :
    Gridded F e q r ↔
      F.PolynomialRationalGrid e (fun _ : Unit => 1) q (wrap F r) := by
  rw [NilpotentLieFiltration.PolynomialRationalGrid, grid_iff]
  exact ⟨fun h z => h z.1 z.2, fun h α i => h (α,i)⟩

lemma Gridded.multiple {m : ℕ} (h : Gridded F e q r) (hq : 0 < q) (hm : q ∣ m) :
    Gridded F e m r :=
  wrapped_grid.mpr (F.polynomialRationalGrid_of_dvd e _ hq hm _ (wrapped_grid.mp h))

theorem operations_exist (s : ℕ) :
    ∃ C K : ℕ, ∀ {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ),
      (∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) →
      ∀ H : ℕ, 1 ≤ H → (∀ i j k, RationalHeightLE (e.repr ⁅e i,e j⁆ k) H) →
        Operations F e (productCap C K (Fintype.card ι) H) := by
  obtain ⟨C,_,hC⟩ := NilpotentLieFiltration.exists_polynomial_slow_product_bound s 1 2
  obtain ⟨K,_,hK⟩ := NilpotentLieFiltration.exists_polynomial_rational_product_bound s 2
  refine ⟨C,K,?_⟩
  intro L ι _ _ _ F e ω he H hH hb
  refine ⟨fun X => le_max_left _ _, ?_, ?_⟩
  swap
  · intro N D P p x y hN hP hp b h
    exact h.progression hN hP hp b
  intro N D a r x y hN h₁ h₂
  let w := fun _ : Unit => (1:ℕ)
  let p := parameter (Fintype.card ι) H D
  obtain ⟨hp, hd, hh, hd₂, hd₁⟩ := parameter_bounds (Fintype.card ι) H D
  have hp' : 0 ≤ p := zero_le_one.trans hp
  have hu : (Fintype.card Unit:ℝ) ≤ p := by simpa using hp
  have hw : ∀ i, 0 < w i := fun _ => Nat.zero_lt_one
  obtain ⟨ha,q,hq,hqd,hr⟩ := h₁
  obtain ⟨hx,l,hl,hld,hy⟩ := h₂
  constructor
  · have hbound {g : Orbit F.realification} (hs : Slow F e N D g) :
        F.PolynomialSlowBound e w (fun _ => N) (Real.exp ((p+2)^1)) (wrap F g) :=
      F.polynomialSlowBound_mono e w (fun _ => N) (fun _ => hN)
        (hd₁.trans (Real.exp_le_exp.mpr (show p ≤ (p+2)^1 by rw [pow_one]; linarith)))
        _ ((wrapped_slow hN).mp hs)
    have h := hC F e ω he w hw H p hH hp' hd hu hh hb (fun _ => N) (fun _ => hN)
      [wrap F a, wrap F x] le_rfl (by
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact hbound ha
        · exact hbound hx)
    simp only [List.prod_cons, List.prod_nil, mul_one, ← map_mul] at h
    apply (wrapped_slow hN).mpr
    apply F.polynomialSlowBound_mono e w (fun _ => N) (fun _ => hN) _ _ h
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_left _ _).trans (le_max_right _ _)))
  · have hql : ((q*l:ℕ):ℝ) ≤ Real.exp p := by
      apply le_trans _ hd₂
      exact_mod_cast (show q*l ≤ D^2 by rw [sq]; exact Nat.mul_le_mul hqd hld)
    obtain ⟨m,hm,hmp,_,hmul⟩ := hK F e ω he w hw H p hH hp' hd hu hh hb (q*l)
      (Nat.mul_pos hq hl) hql
    have h := hmul [wrap F y, wrap F r] le_rfl (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact wrapped_grid.mp (hy.multiple hl (dvd_mul_left _ _))
      · exact wrapped_grid.mp (hr.multiple hq (dvd_mul_right _ _)))
    simp only [List.prod_cons, List.prod_nil, mul_one, ← map_mul] at h
    refine ⟨m,hm,?_,wrapped_grid.mpr h⟩
    exact (Nat.cast_le.mp (hmp.trans (Nat.le_ceil _))).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end ArrayChowla.Transport
end
end

-- Chowla.Transport.NativeOperations
/-! # Multiplication in a rational basis not adapted to the layers -/

noncomputable section
noncomputable section
open Module OAI.Erdos3

namespace ArrayChowla.Transport

lemma Cost.mapCap {f : Data → ℕ} (h : Cost f) (s : ℕ) :
    Cost (fun u => Transport.mapCap s u.d u.d u.H (f u)) := by
  unfold Transport.mapCap
  simp only [pow_mul]
  exact ((dim.mul height).mul h).sup (((height.pow (s+1)).dim_pow.dim_pow).mul h)

lemma product_rebased (s C K : ℕ) :
    ∃ B, ∀ d H D, mapCap s d d H (productCap C K d H (mapCap s d d H D)) ≤
      productCap B B d H D := by
  obtain ⟨B,_,h⟩ := (((Cost.input.mapCap s).product C K).mapCap s).bound
  refine ⟨B,?_⟩
  intro d H D
  obtain ⟨hp,hd,hh,_,hb⟩ := parameter_bounds d H D
  have he := h ⟨d,H,D,parameter d H D,zero_le_one.trans hp,hd,hh,hb⟩
  exact (Nat.cast_le.mp (he.trans (Nat.le_ceil _))).trans
    ((le_max_left _ _).trans (le_max_right _ _))

def intrinsicHeight (p : ℝ) := ⌈Real.exp ((p+3)^11)⌉₊

lemma intrinsicHeight_le {p : ℝ} (hp : 0 ≤ p) :
    (intrinsicHeight p : ℝ) ≤ Real.exp ((p+3)^11 + 1) :=
  ceil_exp_le_exp_add_one (pow_nonneg (by linarith) _)

lemma intrinsicHeight_ge {p : ℝ} (hp : 0 ≤ p) :
    ⌈Real.exp p⌉₊ ≤ intrinsicHeight p ∧ ⌈Real.exp ((p+2)^4)⌉₊ ≤ intrinsicHeight p := by
  have hq : 1 ≤ p+3 := by linarith
  refine ⟨Nat.ceil_mono (Real.exp_le_exp.mpr ?_),Nat.ceil_mono (Real.exp_le_exp.mpr ?_)⟩
  · exact (show p ≤ p+3 by linarith).trans (le_self_pow₀ hq (by decide))
  · exact (pow_le_pow_left₀ (by linarith : 0 ≤ p+2) (by linarith : p+2 ≤ p+3) 4).trans
      (pow_le_pow_right₀ hq (by decide))

theorem intrinsic_operations_exist (s : ℕ) :
    ∃ B : ℕ, ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      D.GeometryComplexityLE p →
      Operations D.filtration D.basis (productCap B B d (intrinsicHeight p)) := by
  obtain ⟨C,K,ho⟩ := operations_exist s
  obtain ⟨B,hB⟩ := product_rebased s C K
  refine ⟨B,?_⟩
  intro L _ _ d D p hD
  have hp := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have hq : 1 ≤ p+3 := by linarith
  have hd : (Fintype.card (Fin d):ℝ) ≤ p := by simpa using hD.1
  obtain ⟨b,w,_,_,_,hf,hb,hi,hbr⟩ :=
    D.filtration.exists_bounded_sorted_adapted_basis_logHeight D.basis
      (fun i => D.layerBasis i) (fun i => (D.layerBasis i).span_eq)
      hp hd hD.2.2.2 hD.2.2.1
  have hH : 1 ≤ intrinsicHeight p := one_le_ceil_exp _
  have hbe (i j) : RationalHeightLE (D.basis.repr (b i) j) (intrinsicHeight p) :=
    rationalHeightLE_ceil_exp ((hb i j).trans ((show p+1 ≤ p+3 by linarith).trans
      (le_self_pow₀ hq (by decide))))
  have hei (i j) : RationalHeightLE (b.repr (D.basis i) j) (intrinsicHeight p) :=
    rationalHeightLE_ceil_exp ((hi i j).trans (pow_le_pow_right₀ hq (by decide)))
  have hcard : Fintype.card (Fin (finrank ℚ L)) = d := by
    simp only [Fintype.card_fin, finrank_eq_card_basis D.basis]
  have h' := ho D.filtration b w hf _ hH
    (fun i j k => rationalHeightLE_ceil_exp (hbr i j k))
  rw [hcard] at h'
  refine ⟨fun X => le_max_left _ _, ?_, ?_⟩
  · intro N X a r x y hN ha hx
    have ha' := ha.rebase hN.le b hei
    have hx' := hx.rebase hN.le b hei
    rw [hcard, Fintype.card_fin] at ha' hx'
    have hxy := (h'.prod hN ha' hx').rebase hN.le D.basis hbe
    rw [hcard, Fintype.card_fin] at hxy
    exact hxy.mono (hB d _ X)
  · intro N X P p x y hN hP hp b h
    exact h.progression hN hP hp b

end ArrayChowla.Transport
end
end

-- Chowla.Transport.Native
/-! # Uniform progression transport in the original nilmanifold basis -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 Filter

namespace ArrayChowla.Transport
open ArrayChowla.Sieve

lemma intrinsic_envelope_bound (s C : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ p : ℝ, 0 ≤ p → ∀ d D : ℕ, (d:ℝ) ≤ p → (D:ℝ) ≤ Real.exp p →
      envelope s C C d (intrinsicHeight p) D ≤ cap B p := by
  obtain ⟨K,_,h⟩ := envelope_bound s C C
  let R : Polynomial ℕ :=
    ((Polynomial.X + Polynomial.C 3)^11 + 1 + Polynomial.C K)^K
  obtain ⟨B,hB,hR⟩ := exists_natPolynomial_eval_budget R
  refine ⟨B,hB,?_⟩
  intro p hp d D hd hb
  have hq : 1 ≤ p+3 := by linarith
  have hl : p ≤ (p+3)^11+1 :=
    (show p ≤ p+3 by linarith).trans ((le_self_pow₀ hq (by decide)).trans
      (le_add_of_nonneg_right zero_le_one))
  have he := h _ (hp.trans hl) d _ D (hd.trans hl) (intrinsicHeight_le hp)
    (hb.trans (Real.exp_le_exp.mpr hl))
  have hR' := hR p hp
  simp only [R, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom, Nat.cast_ofNat] at hR'
  exact Nat.cast_le.mp (he.trans ((Real.exp_le_exp.mpr hR').trans (Nat.le_ceil _)))

/-- The input has no requirement that its rational basis be adapted.
The target subspaces may be images of filtration layers in another
nilmanifold of the same complexity, via intrinsic_image_spanned. -/
theorem intrinsic_factor_uniform {s : ℕ} (hs : 1 ≤ s) :
    ∃ B w : ℕ, 2 ≤ B ∧ 0 < w ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (u : ℝ), 0 ≤ u → ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (A : Target D.filtration),
      D.GeometryComplexityLE u →
      ∀ X : ℕ, (X:ℝ) ≤ Real.exp u →
      (∀ j, Spanned D.basis ⌈Real.exp ((u+2)^4)⌉₊ (A.space j)) →
      ∀ (P : ℕ) (N : ℝ), 2^((T*cap B u)^w) ≤ P → 1 ≤ N →
        ((2:ℝ)^s+1)*((T*cap B u : ℕ):ℝ)^w*(cap B u:ℝ)^2 < N →
        Controlled (progression D.filtration.realification) A.real.group
          (Quality D.filtration D.basis N X)
          (Quality D.filtration D.basis (P*N) (cap B u))
          (Quality D.filtration D.basis N (cap B u)) P T 1 (cap B u) := by
  obtain ⟨C,hC⟩ := intrinsic_operations_exist s
  obtain ⟨B,hB,he⟩ := intrinsic_envelope_bound s C
  obtain ⟨w,hw,hrec⟩ := prime_recurrence_uniform s
  obtain ⟨T₀,h₀⟩ := eventually_atTop.mp hrec
  refine ⟨B,w,hB,hw,?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  intro u hu L _ _ d D A hD X hX hA P N hp hN hsml
  have hH : 1 ≤ intrinsicHeight u := one_le_ceil_exp _
  have hF (j : ℕ) := (intrinsic_spanned D hD j).mono (intrinsicHeight_ge hu).1
  have hA' (j : ℕ) := (hA j).mono (intrinsicHeight_ge hu).2
  have h : Operations D.filtration D.basis (productCap C C (Fintype.card (Fin d)) (intrinsicHeight u)) := by
    simpa only [Fintype.card_fin] using hC D u hD
  have hen : envelope s C C (Fintype.card (Fin d)) (intrinsicHeight u) X ≤ cap B u := by
    simpa only [Fintype.card_fin] using he u hu d X hD.1 hX
  have hr := h₀ _ (hT.trans (Nat.le_mul_of_pos_right _ (cap_pos B u))) P hp
  exact A.factor_of_operations hs hH hF hA' h hr (cap_pos B u) hen hN
    (Nat.lt_two_pow_self.trans_le hp) (by rwa [Nat.cast_pow])

end ArrayChowla.Transport
end
end

-- Chowla.Transport.UniformMaps
/-! # Uniform height costs for coefficientwise maps and product pairs -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.Transport

theorem cap_upper (B : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (cap B u : ℝ) ≤ Real.exp ((u+B)^B + 1) :=
  ceil_exp_le_exp_add_one (by positivity)

lemma mapCap_dim_le (s d m H D : ℕ) (hh : 1 ≤ H) :
    mapCap s d m H D ≤ mapCap s (max d m) (max d m) H D := by
  apply max_le_max
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
  · apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_right hh (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)))

lemma mapCap_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ d m D : ℕ, (d:ℝ) ≤ u →
      (m:ℝ) ≤ u → (D:ℝ) ≤ Real.exp u →
      mapCap s d m ⌈Real.exp u⌉₊ D ≤ cap C u := by
  obtain ⟨B,_,h⟩ := (Cost.input.mapCap s).bound
  let Q : Polynomial ℕ := (Polynomial.X + 1 + Polynomial.C B)^B
  obtain ⟨C,hC,hQ⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C,hC,?_⟩
  intro u hu d m D hd hm hb
  have hu' : u ≤ u+1 := le_add_of_nonneg_right zero_le_one
  have hdm : (↑(max d m):ℝ) ≤ u+1 := by
    rw [Nat.cast_max]
    exact (max_le hd hm).trans hu'
  have hv := h ⟨max d m,⌈Real.exp u⌉₊,D,u+1,hu.trans hu',hdm,
    ceil_exp_le_exp_add_one hu,hb.trans (Real.exp_le_exp.mpr hu')⟩
  have hq := hQ u hu
  simp only [Q, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom] at hq
  apply (mapCap_dim_le _ _ _ _ _ (one_le_ceil_exp u)).trans
  exact Nat.cast_le.mp (hv.trans ((Real.exp_le_exp.mpr hq).trans (Nat.le_ceil _)))

theorem Quality.by_degree_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] [Fintype ι] [Fintype κ]
      {t D : ℕ} {F : NilpotentLieFiltration L s} {B : NilpotentLieFiltration M t}
      {e : Basis ι ℚ L} {f : Basis κ ℚ M} {N u : ℝ}
      {a r : Orbit F.realification} {x y : Orbit B.realification},
      0 ≤ N → 0 ≤ u → (Fintype.card ι:ℝ) ≤ u → (Fintype.card κ:ℝ) ≤ u →
      (D:ℝ) ≤ Real.exp u → Quality F e N D a r →
      ∀ S : ℕ → L →ₗ[ℚ] M,
      (∀ j, j ≤ s → ∀ i k, rationalLogHeight (f.repr (S j (e i)) k) ≤ u) →
      ByDegree S a x → ByDegree S r y → Quality B f N (cap C u) x y := by
  obtain ⟨C,hC,h⟩ := mapCap_uniform s
  refine ⟨C,hC,?_⟩
  intro L M ι κ _ _ _ _ _ _ t D F B e f N u a r x y hN hu hd hm hb ha S hs hx hy
  exact (ha.by_degree hN S (fun j hj i k => rationalHeightLE_ceil_exp (hs j hj i k))
    hx hy).mono (h u hu _ _ _ hd hm hb)

lemma productCap_uniform (C K : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ u : ℝ, 0 ≤ u → ∀ d D : ℕ, (d:ℝ) ≤ u → (D:ℝ) ≤ Real.exp u →
      productCap C K d (intrinsicHeight u) D ≤ cap B u := by
  obtain ⟨J,_,h⟩ := (Cost.input.product C K).bound
  let Q : Polynomial ℕ := ((Polynomial.X + Polynomial.C 3)^11 + 1 + Polynomial.C J)^J
  obtain ⟨B,hB,hQ⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨B,hB,?_⟩
  intro u hu d D hd hb
  have hq : 1 ≤ u+3 := by linarith
  have hl : u ≤ (u+3)^11+1 :=
    (show u ≤ u+3 by linarith).trans ((le_self_pow₀ hq (by decide)).trans
      (le_add_of_nonneg_right zero_le_one))
  have hv := h ⟨d,intrinsicHeight u,D,(u+3)^11+1,hu.trans hl,hd.trans hl,intrinsicHeight_le hu,
    hb.trans (Real.exp_le_exp.mpr hl)⟩
  have hq' := hQ u hu
  simp only [Q, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom, Nat.cast_ofNat] at hq'
  exact Nat.cast_le.mp (hv.trans ((Real.exp_le_exp.mpr hq').trans (Nat.le_ceil _)))

theorem Quality.product_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {N u : ℝ} {X : ℕ}
      {a r x y : Orbit D.filtration.realification},
      0 < N → D.GeometryComplexityLE u → (X:ℝ) ≤ Real.exp u →
      Quality D.filtration D.basis N X a r → Quality D.filtration D.basis N X x y →
      Quality D.filtration D.basis N (cap C u) (a*x) (r*y) := by
  obtain ⟨K,hK⟩ := intrinsic_operations_exist s
  obtain ⟨C,hC,h⟩ := productCap_uniform K K
  refine ⟨C,hC,?_⟩
  intro L _ _ d D N u X a r x y hN hD hx h₁ h₂
  have h₁' : Quality D.filtration D.basis N X a y := ⟨h₁.1,h₂.2⟩
  have h₂' : Quality D.filtration D.basis N X x r := ⟨h₂.1,h₁.2⟩
  exact ((hK D u hD).prod hN h₁' h₂').mono
    (h u ((Nat.cast_nonneg d).trans hD.1) d X hD.1 hx)

end ArrayChowla.Transport
end
end

-- Chowla.Transport.Finite
/-! # Finite transport at the scales of the lift comparison -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 Filter

namespace ArrayChowla.Transport

lemma controlled_weaken {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s P T T' X Y Z : ℕ} {N : ℝ} {F : NilpotentLieFiltration L s}
    {G : Subgroup (Orbit F.realification)} {e : Basis ι ℚ L}
    (h : Controlled (progression F.realification) G (Quality F e N X)
      (Quality F e (P*N) Y) (Quality F e N Y) P T 1 Y)
    (ht : T' ≤ T) (hy : Y ≤ Z) :
    Controlled (progression F.realification) G (Quality F e N X)
      (Quality F e (P*N) Z) (Quality F e N Z) P T' 1 Z := by
  intro g
  obtain ⟨E,hE,he,S,hS,hs,hrow⟩ := h g
  refine ⟨E,hE,(Nat.mul_le_mul_right _ ht).trans he,S,hS.trans hy,?_,?_⟩
  · intro z hz
    exact ⟨(hs z hz).1.mono hy, (hs z hz).2⟩
  · intro p hp he b a r har hg
    obtain ⟨z,hz,hl,hr,hres⟩ := hrow p hp he b a r har hg
    exact ⟨z,hz,hl,hr,hres.mono hy⟩

theorem intrinsic_factor_finite {s : ℕ} (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ P H₀ H : ℕ, H₀ ≤ H →
      (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P → Real.exp ((u+C)^C) ≤ H₀ →
      ∀ T : ℕ, (T:ℝ) ≤ Real.exp u →
      ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (A : Target D.filtration),
      D.GeometryComplexityLE u →
      ∀ X : ℕ, (X:ℝ) ≤ Real.exp u →
      (∀ j, Spanned D.basis ⌈Real.exp ((u+2)^4)⌉₊ (A.space j)) →
      Controlled (progression D.filtration.realification) A.real.group
        (Quality D.filtration D.basis H X)
        (Quality D.filtration D.basis ((P:ℝ)*H) (cap C u))
        (Quality D.filtration D.basis H (cap C u)) P T 1 (cap C u) := by
  obtain ⟨B,w,_,_,h⟩ := intrinsic_factor_uniform hs
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  obtain ⟨C,hC,hroom⟩ := finite_room s w R B
  refine ⟨C,hC,?_⟩
  intro u hu P H₀ H hH hl he T hT L _ _ d D A hD X hX hA
  obtain ⟨hy,hp,hn,hsmall⟩ := hroom u hu P H₀ H hH hl he
  have ht : T ≤ repeatCount R u :=
    (Nat.cast_le.mp (hT.trans (Nat.le_ceil _))).trans (Nat.le_add_left _ _)
  exact controlled_weaken (hR (repeatCount R u) (Nat.le_add_right _ _) u hu D A hD X hX hA
    P H hp hn hsmall) ht hy

end ArrayChowla.Transport
end
end

-- Chowla.Transport.IntegerAffine
/-! # Rational grids under arbitrary integral affine changes -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace ArrayChowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r : Orbit F.realification}

def intSub (a c : ℤ) (i : Unit) : MvPolynomial Unit ℚ :=
  MvPolynomial.C (c:ℚ) + MvPolynomial.C (a:ℚ) * MvPolynomial.X i

lemma int_degree (a c : ℤ) (i : Unit) :
    intSub a c i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
  apply Submodule.add_mem
  · exact weightedSupportLE_C _ _ _
  · simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (fun _ : Unit => 1) 0 (a:ℚ)) (weightedSupportLE_X _ i)

def intAffine (F : NilpotentLieFiltration L s) (a c : ℤ) : Orbit F →* Orbit F :=
  F.polynomialOrbitSubstitute (intSub a c) (int_degree a c)

lemma intAffine_eval (a c : ℤ) (g : Orbit F) (n : ℤ) :
    F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => n) (intAffine F a c g) =
      F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => c+a*n) g := by
  apply F.polynomialOrbitSubstitute_eval
  intro i
  simp [intSub]

lemma intAffine_log (a c : ℤ) (g : Orbit F) :
    (intAffine F a c g).log = substitute (intSub a c) g.log :=
  F.polynomialOrbitSubstitute_log _ _ _

lemma intSub_whole (a c : ℤ) (α β : Unit →₀ ℕ) :
    Whole (((MvPolynomial.aeval (R := ℚ) (intSub a c)
      (MvPolynomial.monomial β 1)).coeff α : ℚ) : ℝ) := by
  have hm : MvPolynomial.monomial β (1:ℚ) = MvPolynomial.X () ^ deg β := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact congrArg (fun a => MvPolynomial.monomial a (1:ℚ)) (monoIndex_deg β).symm
  let f : MvPolynomial Unit ℤ := MvPolynomial.C c + MvPolynomial.C a * MvPolynomial.X ()
  have hf : MvPolynomial.map (Int.castRingHom ℚ) f = intSub a c () := by
    simp [f, intSub]
  rw [hm, map_pow, MvPolynomial.aeval_X, ← hf, ← map_pow, MvPolynomial.coeff_map]
  exact ⟨(f ^ deg β).coeff α, by simp⟩

lemma Gridded.intAffine (h : Gridded F e q r) (a c : ℤ) :
    Gridded F e q (Transport.intAffine F.realification a c r) := by
  intro α i
  rw [intAffine_log, coefficients_substitute]
  simp only [realCoords, map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  apply Whole.sum
  intro β _
  rw [map_rat_smul, Finsupp.smul_apply, Rat.smul_def, mul_left_comm]
  exact (intSub_whole a c α β).mul (h β i)

end ArrayChowla.Transport
end
end

-- Chowla.Transport.ReverseAffine
/-! # Reversing a progression in the smooth factor -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace ArrayChowla.Transport
open ArrayChowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s p P D : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {a : Orbit F.realification} {N M : ℝ}

def ratSub (r c : ℚ) (i : Unit) : MvPolynomial Unit ℚ :=
  MvPolynomial.C c + MvPolynomial.C r * MvPolynomial.X i

lemma rat_degree (r c : ℚ) (i : Unit) :
    ratSub r c i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
  apply Submodule.add_mem
  · exact weightedSupportLE_C _ _ _
  · simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (fun _ : Unit => 1) 0 r) (weightedSupportLE_X _ i)

def ratAffine (F : NilpotentLieFiltration L s) (r c : ℚ) : Orbit F →* Orbit F :=
  F.polynomialOrbitSubstitute (ratSub r c) (rat_degree r c)

lemma ratAffine_log (r c : ℚ) (g : Orbit F) :
    (ratAffine F r c g).log = substitute (ratSub r c) g.log := rfl

lemma ratAffine_comp (r c t z : ℚ) (g : Orbit F) :
    ratAffine F r c (ratAffine F t z g) = ratAffine F (t*r) (z+t*c) g := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero
  intro x
  change eval x ((ratAffine F r c (ratAffine F t z g)).log -
    (ratAffine F (t*r) (z+t*c) g).log) = 0
  rw [map_sub, ratAffine_log, ratAffine_log, ratAffine_log, eval_substitute,
    eval_substitute, eval_substitute, sub_eq_zero]
  apply congrArg (fun y => eval y g.log)
  funext i
  simp [ratSub]
  ring

@[simp] lemma ratAffine_id (g : Orbit F) : ratAffine F 1 0 g = g := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero
  intro x
  change eval x ((ratAffine F 1 0 g).log - g.log) = 0
  rw [map_sub, ratAffine_log, eval_substitute]
  simp [ratSub]

def reverse (F : NilpotentLieFiltration L s) (p : ℕ) (b : Fin p) : Orbit F →* Orbit F :=
  ratAffine F (1/(p:ℚ)) (-(b.val:ℚ)/p)

@[simp] lemma progression_reverse (b : Fin p) (g : Orbit F) :
    progression F p b (reverse F p b g) = g := by
  have hp : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt b.isLt))
  change ratAffine F (p:ℚ) (b.val:ℚ) (ratAffine F _ _ g) = g
  rw [ratAffine_comp, show 1/(p:ℚ)*p = 1 by field_simp, show -(b.val:ℚ)/p + 1/p*b.val = 0 by ring,
    ratAffine_id]

@[simp] lemma reverse_progression (b : Fin p) (g : Orbit F) :
    reverse F p b (progression F p b g) = g := by
  have hp : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt b.isLt))
  change ratAffine F (1/(p:ℚ)) (-(b.val:ℚ)/p) (ratAffine F (p:ℚ) (b.val:ℚ) g) = g
  rw [ratAffine_comp, show (p:ℚ)*(1/p) = 1 by field_simp, show (b.val:ℚ) + p*(-(b.val:ℚ)/p) = 0 by
    field_simp; ring, ratAffine_id]

lemma progression_injective (F : NilpotentLieFiltration L s) (p : ℕ) (b : Fin p) :
    Function.Injective (progression F p b) :=
  Function.LeftInverse.injective (reverse_progression b)

private lemma eval_rat (r c : ℚ) (z : Unit → ℝ) (f : Poly (ℝ ⊗[ℚ] L)) :
    eval₂ z (substitute (ratSub r c) f) =
      eval₂ (fun i => (c:ℝ) + (r:ℝ) * z i) f := by
  induction f using TensorProduct.inductionOn with
  | tmul q v =>
      simp only [substitute_tmul, eval₂_tmul]
      rw [MvPolynomial.comp_aeval_apply]
      simp [ratSub]
  | add f g hf hg => simp only [map_add, hf, hg]

lemma coordinate_ratAffine (r c : ℚ) (a : Orbit F.realification) (j : ι) :
    coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom
      (ratAffine F.realification r c a).log =
      realAxisAffinePullback (fun _ => (c:ℝ)) (fun _ => (r:ℝ))
        (coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom a.log) := by
  apply MvPolynomial.funext
  intro x
  rw [ratAffine_log, ← coordinate_eval₂, eval_rat, coordinate_eval₂, realAxisAffinePullback_eval]

lemma Slow.ratAffine (h : Slow F e N D a) (hN : 0 < N) (hM : 0 < M) (r c : ℚ)
    (hphys : |(c:ℝ)| + |(r:ℝ)| * M ≤ 4*N) :
    Slow F e M (affineCost s D) (Transport.ratAffine F.realification r c a) := by
  have hs := (slow_iff hN).mp h
  apply (slow_iff hM).mpr
  intro α j
  let Q := coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom a.log
  have hdeg : Q.totalDegree ≤ s :=
    (degreeLE_one_iff_basis_totalDegree (e.baseChange ℝ) s a.log).mp a.degreeLE j
  have hcoeff (β) : |Q.coeff β| ≤ D / monomialScale (fun _ : Unit => N) β := by
    unfold Q
    rw [coeff_coordinate]
    exact hs β j
  have hcard : (Q.support.card:ℝ) ≤ ((s:ℝ)+1)*2^s := by
    have hx := polynomial_support_card_le Q hdeg
    rw [Fintype.card_unit] at hx
    exact_mod_cast hx
  have hl := realAxisAffinePullback_coeff_bound (fun _ => N) (fun _ => M)
    (fun _ => (c:ℝ)) (fun _ => (r:ℝ)) (fun _ => hN) (fun _ => hM) Q
    (by norm_num : (1:ℝ) ≤ 4) hcoeff (fun _ => hphys) hdeg α
  have he := congrArg (fun v : MvPolynomial Unit ℝ => v.coeff α)
    (coordinate_ratAffine (e := e) r c a j)
  rw [coeff_coordinate] at he
  change |((e.baseChange ℝ).coord j).toAddMonoidHom (coefficients _ α)| ≤ _
  rw [he]
  apply hl.trans
  apply div_le_div_of_nonneg_right _ (monomialScale_pos _ (fun _ => hM) α).le
  unfold affineCost
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
    (Nat.cast_nonneg _)) (by positivity)

lemma Slow.inverse_progression (h : Slow F e N D a) (hN : 1 ≤ N)
    (hP : 0 < P) (hp : p ∈ primes P) (b : Fin p) :
    Slow F e (P*N) (affineCost s D) (reverse F.realification p b a) := by
  have hN' := zero_lt_one.trans_le hN
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_primes.mp hp).2.pos
  have hl : (P:ℝ) ≤ p := Nat.cast_le.mpr (mem_primes.mp hp).1.1
  have hb : (b.val:ℝ) ≤ p := Nat.cast_le.mpr b.isLt.le
  unfold reverse
  apply h.ratAffine hN' (mul_pos (Nat.cast_pos.mpr hP) hN')
  push_cast
  rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hp',
    abs_of_pos (by positivity : 0 < 1/(p:ℝ))]
  field_simp
  nlinarith only [hb, mul_le_mul_of_nonneg_right hl hN'.le,
    mul_le_mul_of_nonneg_right hN hp'.le,hp']

end ArrayChowla.Transport
end
end

-- Chowla.Transport.Reindex
/-! # Independent affine changes of the two factors -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace ArrayChowla.Transport
open ArrayChowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s p P D q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r a : Orbit F.realification} {N : ℝ}

lemma Gridded.reindex (h : Gridded F e q r) (u v : ℕ) :
    Gridded F e q (F.realification.polynomialOrbitSubstitute
      (affineSub u v) (affine_degree u v) r) := by
  intro α i
  rw [F.realification.polynomialOrbitSubstitute_log, coefficients_substitute]
  simp only [realCoords, map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  apply Whole.sum
  intro β _
  rw [map_rat_smul, Finsupp.smul_apply, Rat.smul_def, mul_left_comm]
  exact (affine_integral u v α β).mul (h β i)

theorem Quality.extend (h : Quality F e N D a r) (hN : 1 ≤ N)
    (hP : 0 < P) (hp : p ∈ primes P) (b : Fin p) (u v : ℕ) :
    Quality F e (P*N) (affineCost s D)
      (reverse F.realification p b a)
      (F.realification.polynomialOrbitSubstitute (affineSub u v) (affine_degree u v) r) := by
  obtain ⟨ha,q,hq,hd,hr⟩ := h
  exact ⟨ha.inverse_progression hN hP hp b,q,hq,hd.trans (affineCost_ge s D),hr.reindex u v⟩

end ArrayChowla.Transport
end
end

-- Chowla.Transport.Period
/-! # Quantitative rational extension of a residual coset -/

noncomputable section
noncomputable section
open Module OAI.Erdos3

namespace ArrayChowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s d p q : ℕ}
    {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r : Orbit F.realification} {u v : ℝ}

def SmallGrid (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (u : ℝ)
    (r : Orbit F.realification) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ Real.exp u ∧ Gridded F e q r

lemma SmallGrid.mono (h : SmallGrid F e u r) (h' : u ≤ v) : SmallGrid F e v r := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨q,hq,hb.trans (Real.exp_le_exp.mpr h'),hr⟩

lemma SmallGrid.reindex (h : SmallGrid F e u r) (a c : ℕ) :
    SmallGrid F e u (F.realification.polynomialOrbitSubstitute
      (affineSub a c) (affine_degree a c) r) := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨q,hq,hb,hr.reindex a c⟩

lemma SmallGrid.progression_inv (h : SmallGrid F e u r) (b : Fin p) :
    SmallGrid F e u (progression F.realification p b r)⁻¹ := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨q,hq,hb,(hr.progression b).inv⟩

lemma SmallGrid.quality (h : SmallGrid F e u r) :
    Quality F e 1 ⌈Real.exp u⌉₊ 1 r := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨(quality_one F e 1 (one_le_ceil_exp _)).1,q,hq,
    Nat.cast_le.mp (hb.trans (Nat.le_ceil _)),hr⟩

def gridLoss (C : ℕ) (u : ℝ) := (u+1+C)^C + 1

lemma gridLoss_ge {C : ℕ} (hC : 2 ≤ C) (hu : 0 ≤ u) : u ≤ gridLoss C u := by
  have h₁ : u ≤ u+1+C := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have h₂ : 1 ≤ u+1+C := by linarith [Nat.cast_nonneg (α := ℝ) C]
  exact h₁.trans ((le_self_pow₀ h₂ (by omega)).trans (le_add_of_nonneg_right zero_le_one))

theorem grid_product_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    (D : RationalFilteredNilmanifold L s d) {u : ℝ}
    {r y : Orbit D.filtration.realification},
    D.GeometryComplexityLE u →
    SmallGrid D.filtration D.basis u r → SmallGrid D.filtration D.basis u y →
    SmallGrid D.filtration D.basis (gridLoss C u) (r*y) := by
  obtain ⟨C,hC,h⟩ := Quality.product_uniform s
  refine ⟨C,hC,?_⟩
  intro L _ _ d D u r y hD hr hy
  have hu := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have hu' : u ≤ u+1 := le_add_of_nonneg_right zero_le_one
  have hx := h D zero_lt_one (hD.mono _ hu') (ceil_exp_le_exp_add_one hu)
    hr.quality hy.quality
  obtain ⟨q,hq,hb,ht⟩ := hx.2
  exact ⟨q,hq,(Nat.cast_le.mpr hb).trans (cap_upper C (hu.trans hu')),ht⟩

theorem period_extension (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    (D : RationalFilteredNilmanifold L s d) {u : ℝ}
    {R₀ r : Orbit D.filtration.realification},
    D.GeometryComplexityLE u →
    SmallGrid D.filtration D.basis u R₀ → SmallGrid D.filtration D.basis u r →
    ∀ {p : ℕ} (b : Fin p),
      let z := (progression D.filtration.realification p b R₀)⁻¹ * r
      SmallGrid D.filtration D.basis ((u+C)^C) z ∧
        ∀ a c : ℕ, SmallGrid D.filtration D.basis ((u+C)^C)
          (R₀ * D.filtration.realification.polynomialOrbitSubstitute
            (affineSub a c) (affine_degree a c) z) := by
  obtain ⟨K,hK,h⟩ := grid_product_uniform s
  let R : Polynomial ℕ := ((Polynomial.X + 1 + Polynomial.C K)^K + 1 + 1 + Polynomial.C K)^K + 1
  obtain ⟨C,hC,hR⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C,hC,?_⟩
  intro L _ _ d D u R₀ r hD h₀ hr p b
  have hu := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have h₁ := gridLoss_ge hK hu
  have h₂ : gridLoss K (gridLoss K u) ≤ (u+C)^C := by
    simpa only [R, gridLoss, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom] using hR u hu
  have hz := h D hD (h₀.progression_inv b) hr
  refine ⟨hz.mono ((gridLoss_ge hK (hu.trans h₁)).trans h₂),?_⟩
  intro a c
  exact (h D (hD.mono _ h₁) (h₀.mono h₁) (hz.reindex a c)).mono h₂

end ArrayChowla.Transport
end
end

-- Chowla.Charges.Charging
/-! # Counting subgroups and charging the individual bad-prime lists -/

noncomputable section

open OAI.Erdos3 Real

namespace ArrayChowla.LocalLift

theorem charging {u w T j x : ℝ} {c : ℕ} (hu : 0 ≤ u) (hj : 0 ≤ j)
    (hx : 0 ≤ x) (ht : 1 ≤ T) (hT : T ≤ Real.exp u) :
    ∃ t : ℕ, 0 < t ∧
      2 * T * ((Minimax.subgroupBudget w : ℝ) * (1 : ℕ)) ≤ t ∧
      (t : ℝ) ≤ Real.exp (u + 2 + (w+4)^4) ∧
      2 * T * (((1 + Minimax.subgroupBudget w *
        (Transport.cap c j * ⌈Real.exp x⌉₊) : ℕ) : ℝ) + 1) ≤
        Real.exp (u + 3 + (w+4)^4 + ((j+c)^c+1) + (x+1)) := by
  have h₂ : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h₆ : 6 ≤ exp 3 := by
    rw [show (3:ℝ) = 1+1+1 by norm_num, exp_add, exp_add]
    exact (by norm_num : (6:ℝ) ≤ 2*2*2).trans
      (mul_le_mul (mul_le_mul h₂ h₂ (by norm_num) (exp_pos _).le) h₂
        (by norm_num) (by positivity))
  have hT₀ : 0 ≤ T := zero_le_one.trans ht
  have hw : 0 ≤ (w+4)^4 := by positivity
  let y := u + 1 + (w+4)^4
  let t := ⌈exp y⌉₊
  refine ⟨t, Nat.ceil_pos.mpr (exp_pos _), ?_, ?_, ?_⟩
  · rw [Nat.cast_one, mul_one]
    calc
      _ ≤ exp 1 * exp u * exp ((w+4)^4) :=
        mul_le_mul (mul_le_mul h₂ hT hT₀ (exp_pos _).le) (Minimax.subgroupBudget_le w)
          (Nat.cast_nonneg _) (by positivity)
      _ = exp y := by rw [← exp_add, ← exp_add, add_comm 1 u]
      _ ≤ (t:ℝ) := Nat.le_ceil _
  · have hy : 0 ≤ y := add_nonneg (add_nonneg hu zero_le_one) hw
    exact (ceil_exp_le_exp_add_one hy).trans (exp_le_exp.mpr (by unfold y; linarith))
  · let z := (w+4)^4 + ((j+c)^c+1) + (x+1)
    have hz : 0 ≤ z := by unfold z; positivity
    have hL : (Minimax.subgroupBudget w : ℝ) *
        ((Transport.cap c j : ℝ) * (⌈exp x⌉₊ : ℝ)) ≤ exp z := by
      unfold z
      rw [exp_add, exp_add, mul_assoc (exp _)]
      exact mul_le_mul (Minimax.subgroupBudget_le w)
        (mul_le_mul (Transport.cap_upper c hj) (ceil_exp_le_exp_add_one hx)
          (Nat.cast_nonneg _) (exp_pos _).le) (by positivity) (exp_pos _).le
    push_cast
    calc
      _ ≤ 2 * exp u * (3 * exp z) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num))
          (by linarith [one_le_exp hz]) (by positivity) (by positivity)
      _ = 6 * exp u * exp z := by ring
      _ ≤ exp 3 * exp u * exp z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₆ (exp_pos _).le)
          (exp_pos _).le
      _ = _ := by rw [← exp_add, ← exp_add]; congr 1; unfold z; ring

end ArrayChowla.LocalLift
end
