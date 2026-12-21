import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.CyclesPartOne

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/Cycles.lean.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
Apache License 2.0, distributed in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
Mathematics by Matija Bucić, Fankang He and Filip Kučerák,
https://hexagonmath.org/2612.04299v2 (CC BY 4.0).

Modified for this contribution. Ported to Mathlib 4.36, with reorganized
modules, revised declarations and proofs, and condensed documentation.
-/
namespace BabaiDiameter

section

namespace Hexagon.Observe
open Finset Equiv Five Law
noncomputable section

set_option maxRecDepth 8192 in
theorem combined_choice {J : Type} [Fintype J] (w T E : J → ℝ) (H : Finset J)
    {n Z : ℝ} (hn : 0 < n) (hz : 0 < Z) (hw : ∀ j, 0 ≤ w j)
    (ht : ∀ j, 0 ≤ T j) (he : ∀ j, 0 ≤ E j)
    (hh : 1/2 ≤ ∑ j ∈ H, w j)
    (ht' : ∑ j, w j * T j ≤ 10^36*n*Z^2)
    (he' : ∑ j, w j * E j ≤ n*Z/10^20) :
    ∃ j ∈ H, T j ≤ 10^39*n*Z^2 ∧ E j ≤ n*Z/10^9 := by
  let a := 10^48*Z
  have ha : 0 < a := by unfold a; positivity
  have hbound : (∑ j, w j * (T j + a*E j)) ≤ 10^39*n*Z^2/3 := by
    simp_rw [mul_add,mul_left_comm _ a (E _)]
    rw [sum_add_distrib,← mul_sum]
    have h := mul_le_mul_of_nonneg_left he' ha.le
    unfold a at h
    linarith only [ht',h,mul_pos hn (sq_pos_of_pos hz)]
  obtain ⟨j,hj,h⟩ := Four.choose_trial w (fun j => T j + a*E j) H
    (by positivity : 0 < 10^39*n*Z^2) hw
    (fun j => add_nonneg (ht _) (mul_nonneg ha.le (he _))) hh hbound
  refine ⟨j,hj,(le_add_of_nonneg_right (mul_nonneg ha.le (he j))).trans h,?_⟩
  apply le_of_mul_le_mul_left _ ha
  unfold a at h ⊢
  linarith only [ht j,h]

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {ξ ν : Prob V} {t θ : ℝ} {m : ℕ} {w : I → ℝ}
    {U : I → Finset V} {c : I → V → Test V → V → ℝ}
    {P : I → Perm V → Fin m → V} {A : Predictor V m}

structure Input (ξ ν : Prob V) (t θ : ℝ) (w : I → ℝ)
    (U : I → Finset V) (c : I → V → Test V → V → ℝ)
    (P : I → Perm V → Fin m → V) (A : Predictor V m) : Prop where
  degree : 4 ≤ Fintype.card V
  large : 1 ≤ Real.log (Fintype.card V)
  strong : Strong ξ 6
  separated : Separated ν
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  scale : 1 ≤ t
  lower : 1/10^12 ≤ t*θ
  length : (m:ℝ) ≤ 10^30*Real.log (Fintype.card V)
  zero : ∀ i x b, ∑ z, c i x b z = 0
  bound : ∀ i x b z, |c i x b z| ≤ 2
  squares : ∀ i x b, ∑ z, c i x b z ^ 2 ≤ 10*(Fintype.card V:ℝ)*θ
  spread : ∃ H : Finset (I × Perm V),
    9/10 ≤ ∑ p ∈ H, w p.1 * ξ.w p.2 ∧
    ∀ p ∈ H, ((U p.1).card:ℝ) ≤ 2*t ∧ Spread (t*θ) (signal (U p.1) (c p.1) p.2)
  prediction : (∑ i, w i * ξ.E (fun h => price ν (P i h) A (signal (U i) (c i) h))) ≤
    Fintype.card V*(t*θ)/10^20

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma total_moment_nn (F : Profile V) : 0 ≤ ∑ x, moment F x :=
  sum_nonneg fun x _ => moment_nn F x

set_option maxRecDepth 8192 in
theorem Input.choose (D : Input ξ ν t θ w U c P A)
    (hfour : ∀ i, ((U i).card:ℝ) ≤ 2*t →
      ξ.E (fun h => ∑ x, moment (signal (U i) (c i) h) x) ≤ 10^36*Fintype.card V*(t*θ)^2) :
    ∃ i h, let F := signal (U i) (c i) h
      Spread (t*θ) F ∧ (∑ x, moment F x) ≤ 10^39*Fintype.card V*(t*θ)^2 ∧
        price ν (P i h) A F ≤ Fintype.card V*(t*θ)/10^9 := by
  let Z := t*θ
  let n := Fintype.card V
  let μ (p : I × Perm V) := w p.1 * ξ.w p.2
  let T (p : I × Perm V) := if ((U p.1).card:ℝ) ≤ 2*t then
      ∑ x, moment (signal (U p.1) (c p.1) p.2) x else 0
  let E (p : I × Perm V) := price ν (P p.1 p.2) A (signal (U p.1) (c p.1) p.2)
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) D.degree)
  have hz : 0 < Z := lt_of_lt_of_le (by norm_num) D.lower
  have hμ (p) : 0 ≤ μ p := mul_nonneg (D.nn _) (ξ.nonneg _)
  have ht (p) : 0 ≤ T p := by
    unfold T
    split
    · exact total_moment_nn _
    exact le_rfl
  have he (p) : 0 ≤ E p := price_nn _ _ _ _
  have hh : ∑ p, μ p * T p ≤ 10^36*n*Z^2 := by
    rw [Fintype.sum_prod_type]
    have heq : 10^36*n*Z^2 = ∑ i, w i * (10^36*n*Z^2) := by rw [← sum_mul,D.total,one_mul]
    rw [heq]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : ((U i).card:ℝ) ≤ 2*t
    · simp only [μ,T,ite_eq_left hi,mul_assoc (w i) (ξ.w _),← mul_sum]
      exact mul_le_mul_of_nonneg_left (hfour i hi) (D.nn i)
    simp only [μ,T,hi,↓reduceIte,mul_zero,sum_const_zero]
    exact mul_nonneg (D.nn _) (by positivity)
  have hp : ∑ p, μ p * E p ≤ n*Z/10^20 := by
    rw [Fintype.sum_prod_type]
    simp only [μ,E,mul_assoc,← mul_sum]
    exact D.prediction
  obtain ⟨H,hH,hgood⟩ := D.spread
  obtain ⟨⟨i,h⟩,hmem,h₁,h₂⟩ := combined_choice μ T E H hn hz hμ ht he
    ((by norm_num : (1:ℝ)/2 ≤ 9/10).trans hH) hh hp
  obtain ⟨hi,hs⟩ := hgood (i,h) hmem
  simp only [T,ite_eq_left hi] at h₁
  exact ⟨i,h,hs,h₁,h₂⟩

end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv Law Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {Z : ℝ}

set_option maxRecDepth 8192 in
def value (U : Finset V) (f : V → ℝ) :=
  potential (∑ i ∈ U, f i) (∑ i ∈ U, f i ^ 2)

set_option maxRecDepth 8192 in
theorem drift (U : Finset V) (f : V → ℝ)
    (hz : 1/10^12 ≤ Z) (hf : ∑ i, f i = 0) (hb : ∀ i, |f i| ≤ 2)
    (hs : U.card * (∑ i, f i ^ 2) ≤ 20*(Fintype.card V:ℝ)*Z) :
    ∑ i ∈ U, ∑ j ∈ Uᶜ, (value U (f ∘ swap i j) - value U f) ≤
      (Fintype.card V:ℝ)*(10^35*Z^2 - (∑ i ∈ U, f i)^4) := by
  let F := ∑ i ∈ U, f i
  let D := ∑ i ∈ U, f i ^ 2
  let n := (Fintype.card V:ℝ)
  have hd : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have h (i j : V) (hi : i ∈ U) (hj : j ∈ Uᶜ) :
      value U (f ∘ swap i j) - value U f ≤
        4*F^3*(f j - f i) + 200*D*(f j^2 - f i^2) +
          (16*F^2+896)*(f i^2 + f j^2) := by
    unfold value
    simp only [Function.comp_apply]
    rw [swap_sum U f hi hj,swap_sum U (fun z => f z ^ 2) hi hj]
    exact exchange_step F D _ _ (hb i) (hb j)
  have hall := sum_le_sum (s := U) fun i hi =>
    sum_le_sum (s := Uᶜ) fun j hj => h i j hi hj
  refine hall.trans ?_
  simp only [sum_add_distrib,← mul_sum]
  have h₁ : (∑ i ∈ U, ∑ j ∈ Uᶜ, (f j - f i)) = -n*F := by
    rw [across_diff,hf,mul_zero,zero_sub,neg_mul]
  have h₂ : (∑ i ∈ U, ∑ j ∈ Uᶜ, (f j^2 - f i^2)) ≤ n*(20*Z-D) := by
    rw [across_diff U (fun i => f i ^ 2)]
    unfold n D
    linarith only [hs]
  have h₃ : (∑ i ∈ U, ∑ j ∈ Uᶜ, (f i^2 + f j^2)) ≤ n*(D+20*Z) := by
    apply (across_add U (fun i => f i ^ 2) (fun _ => sq_nonneg _)).trans
    unfold n D
    linarith only [hs]
  simp only [sum_add_distrib] at h₃
  rw [h₁]
  change _ ≤ n * (10^35*Z^2-F^4)
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 200*D by positivity),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 16*F^2+896 by positivity),
    mul_le_mul_of_nonneg_left (absorb_drift F D Z hz) (show 0 ≤ n by unfold n; positivity)]

set_option maxRecDepth 8192 in
lemma stationarity (U : Finset V) (c : V → ℝ) :
    (Prob.unif V).E (fun h =>
      ∑ i ∈ U, ∑ j ∈ Uᶜ, (value U ((c ∘ h) ∘ swap i j) - value U (c ∘ h))) = 0 := by
  rw [e_sum _ U (fun i h => ∑ j ∈ Uᶜ,
    (value U ((c ∘ h) ∘ swap i j) - value U (c ∘ h)))]
  refine sum_eq_zero fun i _ => ?_
  rw [e_sum _ Uᶜ (fun j h => value U ((c ∘ h) ∘ swap i j) - value U (c ∘ h))]
  refine sum_eq_zero fun j _ => ?_
  rw [Prob.E_sub,sub_eq_zero]
  exact e_right (swap i j) (fun h => value U (c ∘ h))

set_option maxRecDepth 8192 in
theorem fourth_uniform (hn : 0 < Fintype.card V)
    (U : Finset V) (c : V → ℝ)
    (hz : 1/10^12 ≤ Z) (hf : ∑ i, c i = 0) (hb : ∀ i, |c i| ≤ 2)
    (hs : U.card * (∑ i, c i ^ 2) ≤ 20*(Fintype.card V:ℝ)*Z) :
    (Prob.unif V).E (fun h => (∑ i ∈ U, c (h i))^4) ≤ 10^35*Z^2 := by
  have h (g : Perm V) := drift U (c ∘ g) hz ((Equiv.sum_comp g c).trans hf) (fun i => hb (g i))
    (by simp only [Function.comp_apply]; rw [Equiv.sum_comp g (fun i => c i ^ 2)]; exact hs)
  have h' := e_mono (Prob.unif V) h
  rw [stationarity,Prob.E_mul,Prob.E_sub,Prob.E_const] at h'
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h' (Nat.cast_pos.mpr hn))

end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv Law Four.Dist Five Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {ξ : Prob V} {t θ : ℝ}

set_option maxRecDepth 8192 in
lemma small_error {s n : ℕ} (hn : 1 ≤ n) (hs : s ≤ n) :
    (s:ℝ)^4 * (n:ℝ)^(-100:ℝ) ≤ 1 := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hp.le,show (100:ℝ) = ((100:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hs) 4).trans
    (pow_le_pow_right₀ (by exact_mod_cast hn) (by decide))

set_option maxRecDepth 8192 in
theorem fourth (hn : 4 ≤ Fintype.card V) (hξ : Strong ξ 6)
    (ht : 1 ≤ t) (hz : 1/10^12 ≤ t*θ)
    (U : Finset V) (hu : (U.card:ℝ) ≤ 2*t) (c : V → ℝ)
    (hf : ∑ i, c i = 0) (hb : ∀ i, |c i| ≤ 2)
    (hc : ∑ i, c i ^ 2 ≤ 10*(Fintype.card V:ℝ)*θ) :
    ξ.E (fun h => (∑ i ∈ U, c (h i))^4) ≤ 10^36*(t*θ)^2 := by
  have hn' : 1 ≤ Fintype.card V := by omega
  have hs : U.card * (∑ i, c i ^ 2) ≤ 20*(Fintype.card V:ℝ)*(t*θ) := by
    linarith only [mul_le_mul hu hc (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)]
  have h₀ := fourth_uniform hn' U c hz hf hb hs
  let f (i : V) (g : Perm V) := c (g i)/2
  have h₁ (i : V) (g : Perm V) : |f i g| ≤ 1 := by
    unfold f
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hb (g i)]
  have h₂ (i : V) : LocalOn (insert i ∅) (f i) := by
    intro g h he
    unfold f
    rw [he i (mem_insert_self _ _)]
  have h := transfer_power (err_of_close (hξ 4 (by decide))) hn U f h₁ 4
    (S := ∅) (by simp) h₂
  have hh := (le_abs_self _).trans (h.trans (small_error hn' (card_le_univ _)))
  have he (p : Prob V) :
      p.E (fun g => (∑ i ∈ U, c (g i))^4) =
        16 * p.E (fun g => (∑ i ∈ U, f i g)^4) := by
    rw [← p.E_mul]
    refine congrArg p.E (funext fun g => ?_)
    unfold f
    rw [← sum_div]
    ring
  rw [he] at h₀ ⊢
  linarith only [h₀,hh,pow_le_pow_left₀ (by norm_num) hz 2]

end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv Five Four
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {θ : ℝ}

abbrev Kernel (V : Type) := V → Test V → V → ℝ

set_option maxRecDepth 8192 in
def Control (K : Kernel V) (θ : ℝ) : Prop :=
  ∀ d : V → ℝ,
    (∑ b, uniform V b * ∑ x, (∑ z, d z * K x b z)^2) ≤
      16*Fintype.card V*θ*(∑ z, d z ^ 2)

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
theorem Control.permute {K : Kernel V} (hk : Control K θ) (g e : Perm V) (d : V → ℝ) :
    (∑ b, uniform V b * ∑ x, (∑ z, d z * K (g x) (g ∘ b) (e z))^2) ≤
      16*Fintype.card V*θ*(∑ z, d z ^ 2) := by
  let L (b : Test V) (x : V) := (∑ z, d (e.symm z) * K x b z)^2
  let G : Test V ≃ Test V := Equiv.arrowCongr (Equiv.refl (Fin 3)) g
  have hl (b : Test V) (x : V) :
      L (G b) (g x) = (∑ z, d z * K (g x) (g ∘ b) (e z))^2 := by
    unfold L
    rw [← Equiv.sum_comp e (fun z => d (e.symm z) * K (g x) (G b) z)]
    simp only [e.symm_apply_apply]
    rfl
  have hs (b : Test V) : (∑ x, L (G b) (g x)) = ∑ x, L (G b) x := Equiv.sum_comp g _
  have he : (∑ z, d (e.symm z)^2) = ∑ z, d z ^ 2 := Equiv.sum_comp e.symm (fun z => d z^2)
  calc
    _ = ∑ b, uniform V (G b) * ∑ x, L (G b) (g x) := by simp_rw [hl]; rfl
    _ = ∑ b, uniform V b * ∑ x, L b x := by
      simp_rw [hs]
      exact Equiv.sum_comp G (fun b => uniform V b * ∑ x, L b x)
    _ ≤ _ := by rw [← he]; exact hk (fun z => d (e.symm z))

set_option maxRecDepth 8192 in
lemma sum_indicator (U : Finset V) (f : V → ℝ) :
    (∑ z ∈ U, f z) = ∑ z, bit U z * f z := by
  simp only [bit,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

set_option maxRecDepth 8192 in
lemma indicator_change (U W : Finset V) (g : Perm V) :
    (∑ z, (bit U z - bit W (g z))^2) = setChange U W g := by
  refine sum_congr rfl fun z _ => ?_
  unfold bit
  split_ifs <;> norm_num

set_option maxRecDepth 8192 in
theorem Control.change {K : Kernel V} (hk : Control K θ) (g e : Perm V) (U W : Finset V) :
    (∑ b, uniform V b * ∑ x,
      ((∑ z ∈ U, K (g x) (g ∘ b) (e z)) - (∑ z ∈ W, K (g x) (g ∘ b) z))^2) ≤
      16*Fintype.card V*θ*setChange U W e := by
  have h (f : V → ℝ) :
      ((∑ z ∈ U, f (e z)) - (∑ z ∈ W, f z)) =
        ∑ z, (bit U z - bit W (e z)) * f (e z) := by
    rw [sum_indicator U,sum_indicator W,← Equiv.sum_comp e (fun z => bit W z * f z),
      ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
  have he (b : Test V) (x : V) := h (K (g x) (g ∘ b))
  simp_rw [he]
  rw [← indicator_change]
  exact hk.permute g e _

set_option maxRecDepth 8192 in
theorem change_triangle (U T W : Finset V) (h g : Perm V) :
    setChange U W (g*h) ≤ setChange U T h + setChange T W g := by
  unfold setChange
  rw [← Equiv.sum_comp h (fun z => |bit T z - bit W (g z)|),← sum_add_distrib]
  exact sum_le_sum fun z _ => abs_sub_le _ (bit T (h z)) _

end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Law Five Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {ν : Prob V} {Z : ℝ}

set_option maxRecDepth 8192 in
lemma trim (F : Profile V) (D : Finset V)
    (hz : 0 < Z) (hd : 95*Fintype.card V ≤ 100*D.card)
    (hfour : ∑ x, moment F x ≤ 10^39*Fintype.card V*Z^2) :
    ∃ U ⊆ D, 100*(Uᶜ.card:ℝ) ≤ 8*Fintype.card V ∧
      ∀ x ∈ U, moment F x ≤ 10^50*Z^2 := by
  let U := D.filter fun x => moment F x ≤ 10^50*Z^2
  let B := D.filter fun x => ¬ moment F x ≤ 10^50*Z^2
  have hb : B.card*(10^50*Z^2) ≤ 10^39*Fintype.card V*Z^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ hfour
    exact (sum_le_sum fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => moment_nn F x)
  have hsmall : 100*B.card ≤ Fintype.card V := by
    have h : 100*(B.card:ℝ) ≤ Fintype.card V := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hz)
      linarith only [hb,mul_nonneg (Nat.cast_nonneg B.card) (sq_nonneg Z)]
    exact_mod_cast h
  have he : U.card+B.card = D.card := card_filter_add_card_filter_not (s := D) (fun x => moment F x ≤ 10^50*Z^2)
  refine ⟨U,filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2⟩
  exact_mod_cast (show 100*Uᶜ.card ≤ 8*Fintype.card V by rw [card_compl]; omega)

set_option maxRecDepth 8192 in
theorem recover_atom (hn : 2 ≤ Fintype.card V) (hl : 1 ≤ log (Fintype.card V))
    (hν : Separated ν) (hz : 0 < Z) (P : Fin m → V) (A : Predictor V m) (F : Profile V)
    (hm : (m:ℝ) ≤ 10^30*log (Fintype.card V)) (hs : Spread Z F)
    (hfour : ∑ x, moment F x ≤ 10^39*Fintype.card V*Z^2)
    (hprice : price ν P A F ≤ Fintype.card V*Z/10^9) :
    ∃ g, exp (-(10:ℝ)^66*(log (Fintype.card V))^2) ≤ ν.w g := by
  let n := Fintype.card V
  let s := ⌈4*10^64*log n⌉₊
  let r := (s:ℝ)*Z/40000
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl' : 0 < log n := zero_lt_one.trans_le hl
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have hr : 0 < r := by unfold r; positivity
  have hlower : 4*log n ≤ gap*(s:ℝ) := by
    have hs₀ : 4*10^64*log n ≤ (s:ℝ) := Nat.le_ceil _
    unfold gap
    linarith only [hs₀]
  have hupper : (Fintype.card (Label m s):ℝ)+1 ≤ ((10^66:ℕ):ℝ)*log n := by
    simp only [Label,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have h : (s:ℝ) < 4*10^64*log n + 1 := Nat.ceil_lt_add_one (by positivity)
    change (m:ℝ) ≤ 10^30*log n at hm
    change 1 ≤ log n at hl
    linarith only [h,hm,hl]
  obtain ⟨D,hd,hsep⟩ := hs
  obtain ⟨U,hu,hsize,hf⟩ := trim F D hz hd hfour
  have he : (s:ℝ) * ∑ b, uniform V b * error ν P A F b ≤ r*n/100/3 := by
    change (s:ℝ) * price ν P A F ≤ _
    unfold r
    change _ ≤ n*Z/10^9 at hprice
    linarith only [mul_le_mul_of_nonneg_left hprice hs'.le,
      mul_pos hs' (mul_pos hn' hz)]
  obtain ⟨q,hq,hc⟩ := select_tests U (uniform V) F (error ν P A F)
    (show 0 < r*n/100 by positivity) (error_nn _ _ _ _) hn uniform_nn
    (uniform_total (by omega)) hz hlower hf
    (fun x hx y hy => hsep x (hu hx) y (hu hy)) he
  have hsep' (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ U) (hxy : x ≠ y) :
      4*r ≤ loss (F x ∘ q) (F y ∘ q) := by
    unfold r
    linarith only [hq x hx y hy hxy]
  have h := atom hn hν hr (list P q) (fun x => F x ∘ q) (recover (s := s) A) U
    hupper hsize hsep' ((joint_error ν P A F q).trans_le hc)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv Four Law Four.Dist
noncomputable section

variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R]

set_option maxRecDepth 8192 in
lemma avg_add (p : Prob V) (f h : Perm V → ℝ) :
    p.E (fun g => f g + h g) = p.E f + p.E h := by
  simp only [Prob.E,mul_add,sum_add_distrib]

set_option maxRecDepth 8192 in
lemma avg_weights (p : Prob V) (w : J → ℝ) (f : J → Perm V → ℝ) :
    p.E (fun g => ∑ j, w j * f j g) = ∑ j, w j * p.E (f j) := by
  rw [e_sum _ univ (fun j g => w j * f j g)]
  exact sum_congr rfl fun j _ => p.E_mul (w j) (f j)

set_option maxRecDepth 8192 in
lemma avg_swap (p q : Prob V) (f : Perm V → Perm V → ℝ) :
    p.E (fun g => q.E (fun h => f g h)) = q.E (fun h => p.E (fun g => f g h)) :=
  avg_weights p q.w (fun h g => f g h)

set_option maxRecDepth 8192 in
def move (S : Scheme V) (h : Perm V) := (S.action h).choose

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma move_spec (S : Scheme V) (h : Perm V) (i : S.I) :
    S.w (move S h i) = S.w i ∧ S.W i h = S.U (move S h i) :=
  (S.action h).choose_spec i

set_option maxRecDepth 8192 in
def combined (S : Scheme V) (ξ ν : Prob V) (i : S.I) :=
  ξ.E fun h => ν.E fun g => setChange (S.U i) (S.W (move S h i) g) (g*h)

set_option maxRecDepth 8192 in
theorem combined_bound (S : Scheme V) (ξ ν : Prob V) :
    ∑ i, S.w i * combined S ξ ν i ≤ S.transport ξ + S.transport ν := by
  let d (i : S.I) := ν.E fun g => setChange (S.U i) (S.W i g) g
  have h (i : S.I) : combined S ξ ν i ≤
      ξ.E (fun h => setChange (S.U i) (S.W i h) h) + ξ.E (fun h => d (move S h i)) := by
    rw [← avg_add]
    refine e_mono ξ fun h => ?_
    have he := e_mono ν fun g =>
      change_triangle (S.U i) (S.W i h) (S.W (move S h i) g) h g
    rw [avg_add,Prob.E_const] at he
    refine he.trans_eq ?_
    exact congrArg (fun T => setChange (S.U i) (S.W i h) h +
      ν.E (fun g => setChange T (S.W (move S h i) g) g)) (move_spec S h i).2
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (S.nn i)).trans_eq ?_
  simp_rw [mul_add]
  rw [sum_add_distrib,← avg_weights ξ S.w (fun i h => d (move S h i))]
  have hm (h : Perm V) : (∑ i, S.w i * d (move S h i)) = S.transport ν := by
    refine Fintype.sum_equiv (move S h) _ _ fun i => ?_
    rw [(move_spec S h i).1]
  simp_rw [hm,Prob.E_const]
  rfl

abbrev Slots (S : Scheme V) (R : Type) := S.K ⊕ R

set_option maxRecDepth 8192 in
def pack (S : Scheme V) (X : R → V) (i : S.I) (h : Perm V) :
    Fin (Fintype.card (Slots S R)) → V :=
  Sum.elim (S.P (move S h i)) X ∘ (Fintype.equivFin (Slots S R)).symm

set_option maxRecDepth 8192 in
def predict (S : Scheme V) (K : (R → V) → Kernel V) :
    Predictor V (Fintype.card (Slots S R)) :=
  fun Q x b =>
    let L := Q ∘ Fintype.equivFin (Slots S R)
    ∑ z ∈ S.R (fun j => L (.inl j)), K (fun j => L (.inr j)) x b z

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma predict_image (S : Scheme V) (K : (R → V) → Kernel V) (X : R → V)
    (i : S.I) (h g : Perm V) (x : V) (b : Test V) :
    predict S K (g ∘ pack S X i h) x b =
      ∑ z ∈ S.W (move S h i) g, K (g ∘ X) x b z := by
  simp [predict,pack,S.decode,Function.comp_def]

end
end Hexagon.Observe

end

section

namespace HexOrder
open Finset Equiv
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {U Y : Finset X}
  {ε : ℝ} {w : Perm X → ℝ} {i j : X} {f : X → ℝ}

set_option maxRecDepth 8192 in
def energy (Y : Finset X) (f : X → ℝ) := ∑ z ∈ Y, (f z)^2

omit [Fintype X] [DecidableEq X] in
set_option maxRecDepth 8192 in
lemma energy_nn (Y : Finset X) (f : X → ℝ) : 0 ≤ energy Y f :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype X] [DecidableEq X] in
set_option maxRecDepth 8192 in
lemma diff_sum (hf : ∑ z ∈ Y, f z = 0) :
    (∑ z ∈ Y, ∑ t ∈ Y, (f z - f t)^2) = 2*Y.card*energy Y f := by
  have h (z : X) : (∑ t ∈ Y, (f z - f t)^2) = Y.card*(f z)^2 + energy Y f := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      ← mul_sum,hf,mul_zero,sub_zero,energy]
  simp only [h,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,energy]
  ring

set_option maxRecDepth 8192 in
theorem Sample.cov (s : Sample U Y ε w) (hn : 1 < (Y.card:ℝ)) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hf : ∑ z ∈ Y, f z = 0) (hi : i ∈ U) (hj : j ∈ U) :
    (Y.card:ℝ)*avg w (fun g => f (g i)*f (g j)) ≤
      ((if i = j then 1 else 0) + 2*ε)*energy Y f := by
  have hc (x : X) (hx : x ∈ U) :
      (Y.card:ℝ)*avg w (fun g => (f (g x))^2) ≤ (1+ε)*energy Y f :=
    (s.single hx (fun z => (f z)^2) (fun _ => sq_nonneg _)).2
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte,← sq]
    exact (hc _ hi).trans (mul_le_mul_of_nonneg_right (by linarith only [he]) (energy_nn _ _))
  have hd := (s.pair hi hj h (fun z t => (f z - f t)^2) (fun _ _ => sq_nonneg _)
    (fun z => by simp)).1
  rw [diff_sum hf] at hd
  have hx : 2*(1-ε)*energy Y f ≤ (Y.card:ℝ)*avg w (fun g => (f (g i) - f (g j))^2) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
    linarith only [hd,mul_nonneg (sub_nonneg.mpr he') (energy_nn Y f)]
  have hk : (fun g : Perm X => (f (g i)-f (g j))^2) =
      fun g => (f (g i))^2 + (f (g j))^2 - 2*(f (g i)*f (g j)) := by
    funext g
    ring
  rw [hk,avg_sub,avg_add,avg_mul] at hx
  rw [ite_eq_right h,zero_add]
  linarith only [hx,hc _ hi,hc _ hj]

end
end HexOrder

end

section

namespace HexOrder
open Finset Equiv Real Seventeen
noncomputable section

structure Limited (n R : ℕ) (W : ℝ) (D : Finset ℕ) (w : ℕ → ℕ) : Prop where
  degree : 2 ≤ n
  scale : 2 ≤ R
  pos : ∀ d ∈ D, 1 ≤ d
  bounded : ∀ d ∈ D, d ≤ n
  weight : ∀ d ∈ D, d ≤ w d
  total : (∑ d ∈ D, (w d:ℝ)) = n
  short : ∀ U ⊆ D, ∀ Q : ℕ, 1 ≤ Q → Q ≤ n^R → (∀ d ∈ U, d ∣ Q) →
    (∑ d ∈ U, (w d:ℝ)) < W

variable {n R : ℕ} {W : ℝ} {D : Finset ℕ} {w : ℕ → ℕ}

set_option maxRecDepth 8192 in
theorem limited {X : Type*} [Fintype X] [DecidableEq X] (h : Perm X)
    (hn : 2 ≤ Fintype.card X) (hr : 2 ≤ R)
    (hb : ∀ Q : ℕ, 1 ≤ Q → Q ≤ (Fintype.card X)^R →
      (((h^Q).supportᶜ).card:ℝ) < W) :
    ∃ D w, Limited (Fintype.card X) R W D w := by
  let f (x : X) := orderOf (h.cycleOf x)
  let D := univ.image f
  let w (d : ℕ) := (univ.filter fun x => f x = d).card
  have he (U : Finset ℕ) :
      (∑ d ∈ U, (w d:ℝ)) = ((univ.filter fun x => f x ∈ U).card:ℝ) := by
    unfold w
    exact_mod_cast sum_card_fiberwise_eq_card_filter univ U f
  refine ⟨D,w,hn,hr,?_,?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨x,_,rfl⟩ := mem_image.mp hd
    exact orderOf_pos _
  · intro d hd
    obtain ⟨x,_,rfl⟩ := mem_image.mp hd
    exact period_le _ _
  · intro d hd
    obtain ⟨x,_,rfl⟩ := mem_image.mp hd
    have ht := period_class h 0 x (by simp)
    simpa [f,w] using ht
  · rw [he,filter_eq_self.mpr (fun x hx => mem_image_of_mem _ hx),card_univ]
  · intro U _ Q hp hq hd
    rw [he]
    refine lt_of_le_of_lt ?_ (hb Q hp hq)
    apply Nat.cast_le.mpr
    refine card_le_card fun x hx => mem_compl.mpr (Perm.notMem_support.mpr ?_)
    exact (power_fixes h x Q).mpr (hd _ (mem_filter.mp hx).2)

namespace Limited
variable (H : Limited n R W D w)
include H

set_option maxRecDepth 8192 in
theorem light (d : ℕ) (hd : d ∈ D) : (w d:ℝ) < W := by
  have h := H.short {d} (singleton_subset_iff.mpr hd) d (H.pos d hd)
    ((H.bounded d hd).trans (le_self_pow₀ (le_trans (by decide : 1 ≤ 2) H.degree)
      (by have := H.scale; omega))) (fun a ha => (mem_singleton.mp ha).dvd)
  simpa using h

omit H in
set_option maxRecDepth 8192 in
theorem choose {s : ℕ} (hs : 1 ≤ s) {U : Finset ℕ} (hw : ∀ d ∈ U, W ≤ (s:ℝ)*w d) (hc : s ≤ U.card) :
    ∃ T ⊆ U, T.card = s ∧ W ≤ ∑ d ∈ T, (w d:ℝ) := by
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hc
  refine ⟨T,ht,hc,?_⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hs : (0:ℝ) < s)
  rw [mul_sum]
  have h := sum_le_sum (s := T) fun d hd => hw d (ht hd)
  rwa [sum_const,nsmul_eq_mul,hc] at h

set_option maxRecDepth 8192 in
theorem heavy {U : Finset ℕ} (hU : U ⊆ D)
    (hw : ∀ d ∈ U, W ≤ (R:ℝ)*w d) :
    (∑ d ∈ U, (w d:ℝ)) ≤ R*W := by
  have hr : 1 ≤ R := (by decide : 1 ≤ 2).trans H.scale
  by_cases hc : R ≤ U.card
  · obtain ⟨T,ht,hc,hs⟩ := choose hr hw hc
    have hd := ht.trans hU
    have hu : ∏ d ∈ T, d ≤ n^R := by
      rw [← hc,← prod_const]
      exact prod_le_prod fun d h => H.bounded d (hd h)
    exact False.elim (hs.not_gt (H.short T hd (∏ d ∈ T, d)
      (show 0 < ∏ d ∈ T, d from prod_pos fun d h => H.pos d (hd h)) hu (fun d h => dvd_prod_of_mem id h)))
  have hp : 0 ≤ W := by
    simpa using (H.short ∅ (empty_subset _) 1 le_rfl
      (one_le_pow₀ ((by decide : 1 ≤ 2).trans H.degree)) (by simp)).le
  calc
    _ ≤ ∑ _d ∈ U, W := sum_le_sum fun d hd => (H.light d (hU hd)).le
    _ = U.card * W := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lt_of_not_ge hc).le) hp

end Limited
end
end HexOrder

end

section

namespace HexOrder.Limited
open Finset Real
noncomputable section
variable {n R r : ℕ} {W : ℝ} {D : Finset ℕ} {w : ℕ → ℕ}

set_option maxRecDepth 8192 in
def tail (D : Finset ℕ) (w : ℕ → ℕ) (W : ℝ) (r : ℕ) :=
  D.filter fun d => (r:ℝ)*w d < W

set_option maxRecDepth 8192 in
lemma split_tail (D : Finset ℕ) (w : ℕ → ℕ) (W : ℝ) (r : ℕ) :
    tail D w W (2*r) ⊆ tail D w W r := by
  intro d hd
  obtain ⟨h,h'⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨h,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega : r ≤ 2*r)) (Nat.cast_nonneg _)) h'⟩

set_option maxRecDepth 8192 in
theorem sum_bound (H : Limited n R W D w) (hw : 0 < W)
    (hb : ∀ r : ℕ, 2 ≤ r → ∀ U ⊆ D, (∀ d ∈ U, (r:ℝ)*w d < W) →
      (∀ d ∈ U, W ≤ ((2*r:ℕ):ℝ)*w d) → (U.card:ℝ)*log n ≤ 46080*W*log (4*r)) :
    (n:ℝ)*log n ≤ R*W*log n + 184320*W^2*log (4*R)/R := by
  have hn := H.degree
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have aux (k r : ℕ) (hr : 2 ≤ r) (hk : W < (2:ℝ)^k*r) :
      (∑ d ∈ tail D w W r, (w d:ℝ))*log n ≤ 184320*W^2*log (4*r)/r := by
    induction k generalizing r with
    | zero =>
      rw [pow_zero,one_mul] at hk
      have he : tail D w W r = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
        obtain ⟨hd,h⟩ := mem_filter.mp hd
        have hd' : (1:ℝ) ≤ w d := by exact_mod_cast (H.pos d hd).trans (H.weight d hd)
        exact h.not_ge (hk.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hd'))
      rw [he,sum_empty,zero_mul]
      have ht : (2:ℝ) ≤ r := by exact_mod_cast hr
      have hlog : 0 ≤ log (4*r) := log_nonneg (by linarith)
      positivity
    | succ k ih =>
      have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
      have hp : (0:ℝ) < r := by linarith
      let U := tail D w W r \ tail D w W (2*r)
      have hd : U ⊆ D := sdiff_subset.trans (filter_subset _ _)
      have hu (d : ℕ) (h : d ∈ U) : (r:ℝ)*w d < W :=
        (mem_filter.mp (mem_sdiff.mp h).1).2
      have hu' (d : ℕ) (h : d ∈ U) : W ≤ ((2*r:ℕ):ℝ)*w d :=
        le_of_not_gt fun h' => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hd h,h'⟩)
      have hcount := hb r hr U hd hu hu'
      have hband : (∑ d ∈ U, (w d:ℝ))*log n ≤ 46080*W^2*log (4*r)/r := by
        have hsum : (∑ d ∈ U, (w d:ℝ)) ≤ U.card * (W/r) := by
          have h := sum_le_sum (s := U) fun d hd =>
            (le_div_iff₀ hp).mpr ((mul_comm (w d:ℝ) _).le.trans (hu d hd).le)
          rwa [sum_const,nsmul_eq_mul] at h
        refine (mul_le_mul_of_nonneg_right hsum hl).trans ?_
        rw [mul_right_comm]
        refine (mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ W/r)).trans_eq ?_
        ring
      have hk' : W < (2:ℝ)^k*↑(2*r:ℕ) := by
        rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,← pow_succ]
        exact hk
      have hh := ih (2*r) (by omega) hk'
      rw [Nat.cast_mul,Nat.cast_ofNat] at hh
      have hlog : log (4*(2*r)) ≤ 3/2 * log (4*r) := by
        have h := log_le_log (by norm_num : (0:ℝ) < 2^2)
          (by linarith : (2:ℝ)^2 ≤ 4*r)
        rw [log_pow] at h
        rw [show 4*(2*(r:ℝ)) = 2*(4*r) by ring,log_mul (by norm_num) (by positivity)]
        push_cast at h
        linarith only [h]
      have hh' := hh.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity))
      rw [← sum_sdiff (split_tail D w W r),add_mul]
      refine (add_le_add hband hh').trans_eq ?_
      ring
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt W (by norm_num : (1:ℝ) < 2)
  have hr : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by have := H.scale; omega)
  have ht := aux k R H.scale (hk.trans_le (le_mul_of_one_le_right (by positivity) hr))
  have hh := H.heavy (show D \ tail D w W R ⊆ D from sdiff_subset)
    (fun d h => le_of_not_gt fun h' => (mem_sdiff.mp h).2
      (mem_filter.mpr ⟨(mem_sdiff.mp h).1,h'⟩))
  have he : (∑ d ∈ D \ tail D w W R, (w d:ℝ)) + (∑ d ∈ tail D w W R, (w d:ℝ)) = n :=
    (sum_sdiff (show tail D w W R ⊆ D from filter_subset _ _)).trans H.total
  have hh' := add_le_add (mul_le_mul_of_nonneg_right hh hl) ht
  rwa [← add_mul,he] at hh'

end
end HexOrder.Limited

end

section

namespace HexOrder
open Finset WordBall LowDegree Sixteen Equiv Real Seventeen

variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {U V : Finset X} {k K d R : ℕ} {x₀ y₀ : X}

set_option maxRecDepth 8192 in
lemma initial (ha : ∀ g ∈ A, g⁻¹ ∈ A) (h9 : Nine A)
    (hn : 9 ≤ Fintype.card X) (hk : k ≤ 3) (hr : (Fintype.card X)^3 ≤ R) :
    Routes A k R := by
  intro x y
  obtain ⟨g,hg,he⟩ := nine_reach ha hn h9 (by omega : k ≤ 9) x y
  refine ⟨g,ball_mono ?_ hg,he⟩
  have hc := Fintype.card_le_of_injective (fun u : Tuple X k => (u : Fin k → X))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
  rw [Fintype.card_fun,Fintype.card_fin] at hc
  exact hc.trans ((pow_le_pow_right₀ (by omega : 1 ≤ Fintype.card X) (by omega : k ≤ 3)).trans hr)

set_option maxRecDepth 8192 in
lemma recurrence {b : ℕ} :
    b * (4+2*d) ^ k + (2*((1+d)*(b*(4+2*d)^k)) + b) ≤
      b * (4+2*d) ^ (k+1) := by
  have h : b ≤ b * (4+2*d)^k :=
    le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ (by omega))
  rw [pow_succ]
  calc
    _ ≤ b * (4+2*d) ^ k + (2*((1+d)*(b*(4+2*d)^k)) + b*(4+2*d)^k) := by omega
    _ = _ := by ring

set_option maxRecDepth 8192 in
theorem iterate_moves (ha : ∀ g ∈ A, g⁻¹ ∈ A) (h9 : Nine A)
    (hn : 9 ≤ Fintype.card X) (hr : (Fintype.card X)^3 ≤ R)
    (hs : (3*V.card)^d * (Fintype.card X)^3 < (Fintype.card X - K)^d) (hu : K ≤ U.card) (hd : Disjoint U V)
    (hx₀ : x₀ ∈ V) (hy₀ : y₀ ∈ V) (hne : x₀ ≠ y₀)
    (hmove : ∀ T : Finset X, T.card < K → Disjoint T V → (T \ U).card ≤ 3 →
      ∃ b ∈ ball A R, b x₀ = y₀ ∧ ∀ z ∈ T, b z = z) :
    Routes A K (R * (4+2*d)^K) := by
  have init (j : ℕ) (hj : j ≤ 3) :
      Routes A j (R * (4+2*d)^j) :=
    (initial ha h9 hn hj hr).mono
      (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ (by omega)))
  have aux (j : ℕ) (hj : j ≤ K) :
      Routes A j (R * (4+2*d)^j) := by
    induction j with
    | zero => exact init 0 (by omega)
    | succ j ih =>
      by_cases h : j < 3
      · exact init _ (by omega)
      · have hnext := succ_of_move (ih (by omega)) ha (by omega)
          ((Nat.le_of_succ_le hj).trans (hu.trans (card_le_univ _))) (hs.trans_le
            (Nat.pow_le_pow_left (Nat.sub_le_sub_left (by omega : j ≤ K) _) _))
          (show j ≤ U.card by omega) hd hx₀ hy₀ hne (R := R)
          (fun T hT => hmove T (by omega))
        exact hnext.mono recurrence
  exact aux K le_rfl

set_option maxRecDepth 8192 in
theorem polynomial {n : ℕ} {C : ℝ} (hL : 1 ≤ log n) (hC : 0 < C) (d : ℕ) :
    (4+2*d)^⌈C*log n⌉₊ ≤ n^((4+2*d)*⌈C+1⌉₊) := by
  have hp : (0:ℝ) < n := by
    have : n ≠ 0 := by intro h; rw [h,Nat.cast_zero,log_zero] at hL; norm_num at hL
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero this)
  have hl : 0 < log n := by linarith only [hL]
  have h₁ : (⌈C*log n⌉₊:ℝ) ≤ ⌈C+1⌉₊ * log n := by
    linarith only [hL, Nat.ceil_lt_add_one (by positivity : 0 ≤ C*log n),
      mul_le_mul_of_nonneg_right (Nat.le_ceil (C+1)) hl.le]
  let a : ℕ := 4+2*d
  have ha : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by unfold a; omega)
  have h₂ : log a ≤ (a:ℝ) := (Real.log_le_sub_one_of_pos
    (by linarith only [ha] : 0 < (a:ℝ))).trans (by linarith)
  suffices hh : (a:ℝ)^⌈C*log n⌉₊ ≤ (n:ℝ)^(a*⌈C+1⌉₊) by exact_mod_cast hh
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow,Nat.cast_mul,mul_assoc,mul_comm (⌈C*log n⌉₊:ℝ)]
  exact mul_le_mul h₂ h₁ (by positivity) (by positivity)

end HexOrder

end

section

namespace HexOrder
open Finset Equiv
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {R : ℕ} {T : ℝ}

set_option maxRecDepth 8192 in
theorem optimal (h : Perm X) (ht : 0 < T)
    (hint : ∃ Q : ℕ, 1 ≤ Q ∧ Q ≤ (Fintype.card X)^R ∧ T ≤ (((h^Q).supportᶜ).card:ℝ)) :
    ∃ Q : ℕ, 1 ≤ Q ∧ Q ≤ (Fintype.card X)^(R+1) ∧ T ≤ (((h^Q).supportᶜ).card:ℝ) ∧
      ∀ j : ℕ, 1 ≤ j → (((h^Q)^j).supportᶜ).card ≤ j*((h^Q).supportᶜ).card := by
  let n := Fintype.card X
  let f := fun Q : ℕ => ((h^Q).supportᶜ).card
  let D := (Icc 1 (n^(R+1))).filter fun Q => Q ≤ n^R * f Q
  have good {Q : ℕ} (hp : 1 ≤ Q) (hq : Q ≤ n^R * f Q) : Q ∈ D := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,?_⟩,hq⟩
    rw [pow_succ]
    exact hq.trans (Nat.mul_le_mul_left _ (card_le_univ _))
  obtain ⟨q,hq,hq',hf⟩ := hint
  have hf' : 1 ≤ f q := Nat.cast_pos.mp (ht.trans_le hf)
  have hqD := good hq (hq'.trans (le_mul_of_one_le_right (Nat.zero_le _) hf'))
  obtain ⟨Q,hQ,hmax⟩ := exists_max_image D f ⟨q,hqD⟩
  obtain ⟨hQ,hQ'⟩ := mem_filter.mp hQ
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hQ
  refine ⟨Q,h₁,h₂,hf.trans (Nat.cast_le.mpr (hmax q hqD)),?_⟩
  intro j hj
  rw [← pow_mul]
  change f (Q*j) ≤ j*f Q
  by_contra! he
  have hmem : Q*j ∈ D := by
    apply good (Nat.mul_pos h₁ hj)
    refine (Nat.mul_le_mul_right j hQ').trans ?_
    rw [Nat.mul_assoc,Nat.mul_comm (f Q)]
    exact Nat.mul_le_mul_left _ he.le
  exact he.not_ge ((hmax _ hmem).trans (le_mul_of_one_le_left (Nat.zero_le _) hj))

set_option maxRecDepth 8192 in
theorem window {n f : ℕ} (hf : 1 ≤ f) (hu : f ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k^2*f ≤ n ∧ n < (k+1)^2*f := by
  let D := (Icc 1 n).filter fun k => k^2*f ≤ n
  have hmem {k : ℕ} (hp : 1 ≤ k) (h : k^2*f ≤ n) : k ∈ D := by
    have ht := le_self_pow₀ hp (by decide : 2 ≠ 0)
    have ht' := le_mul_of_one_le_right (Nat.zero_le (k^2)) hf
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,ht.trans (ht'.trans h)⟩,h⟩
  obtain ⟨k,hk,h⟩ := exists_max_image D id ⟨1,hmem le_rfl (by simpa using hu)⟩
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  refine ⟨k,(mem_Icc.mp hk).1,hk',lt_of_not_ge ?_⟩
  exact fun hx => (Nat.not_succ_le_self k) (h _ (hmem (by omega) hx))

end
end HexOrder

end

section

namespace HexOrder
open Finset Equiv
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {T C U Y : Finset X}
  {ε μ : ℝ} {w : Perm X → ℝ} {i j : X}

set_option maxRecDepth 8192 in
def mark (C : Finset X) (x : X) : ℝ := if x ∈ C then 1 else 0
set_option maxRecDepth 8192 in
def hits (T C : Finset X) (g : Perm X) : ℝ := ∑ i ∈ T, mark C (g i)
set_option maxRecDepth 8192 in
def kept (T C : Finset X) (g : Perm X) := (T.filter fun i => g i ∈ C).image g

omit [Fintype X] in
set_option maxRecDepth 8192 in
lemma kept_card (T C : Finset X) (g : Perm X) : ((kept T C g).card:ℝ) = hits T C g := by
  simp only [kept,card_image_of_injective _ g.injective,hits,mark,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one]

omit [Fintype X] in
set_option maxRecDepth 8192 in
lemma mark_sum (hc : C ⊆ Y) : (∑ z ∈ Y, mark C z) = (C.card:ℝ) := by
  simp only [mark,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hc,
    sum_const,nsmul_eq_mul,mul_one]

omit [Fintype X] in
set_option maxRecDepth 8192 in
lemma mark_nn (C : Finset X) (z : X) : 0 ≤ mark C z := by unfold mark; split <;> norm_num

set_option maxRecDepth 8192 in
theorem Sample.first (s : Sample U Y ε w) (ht : T ⊆ U) (hc : C ⊆ Y) (hn : 0 < (Y.card:ℝ))
    (hm : Y.card*μ = (T.card:ℝ)*C.card) :
    (1-ε)*μ ≤ avg w (hits T C) ∧ avg w (hits T C) ≤ (1+ε)*μ := by
  have h (i : X) (hi : i ∈ T) := s.single (ht hi) (mark C) (mark_nn C)
  simp only [mark_sum hc] at h
  have hsum := avg_sum w T (fun i g => mark C (g i))
  change avg w (hits T C) = _ at hsum
  rw [hsum]
  constructor
  · apply le_of_mul_le_mul_left _ hn
    rw [mul_left_comm (Y.card:ℝ) (1-ε),hm,mul_sum]
    have he := sum_le_sum (s:=T) fun i hi => (h i hi).1
    rw [sum_const,nsmul_eq_mul] at he
    linarith only [he]
  · apply le_of_mul_le_mul_left _ hn
    rw [mul_left_comm (Y.card:ℝ) (1+ε),hm,mul_sum]
    have he := sum_le_sum (s:=T) fun i hi => (h i hi).2
    rw [sum_const,nsmul_eq_mul] at he
    linarith only [he]

set_option maxRecDepth 8192 in
lemma Sample.hit_pair (s : Sample U Y ε w) (he : 0 ≤ ε) (hn : 1 < (Y.card:ℝ))
    (hc : C ⊆ Y) (hi : i ∈ U) (hj : j ∈ U) :
    avg w (fun g => mark C (g i) * mark C (g j)) ≤
      (if i = j then avg w (fun g => mark C (g i)) else 0) +
      (1+ε)*(C.card:ℝ)^2 / (Y.card*((Y.card:ℝ)-1)) := by
  have hn' := sub_pos.mpr hn
  have hN : 0 < (Y.card:ℝ)*((Y.card:ℝ)-1) := mul_pos (zero_lt_one.trans hn) hn'
  by_cases h : i = j
  · subst j
    have hm (z : X) : mark C z * mark C z = mark C z := by unfold mark; split <;> simp
    simp only [hm,↓reduceIte]
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right h,zero_add,le_div_iff₀ hN,mul_comm]
  let F := fun z t => if z = t then (0:ℝ) else mark C z * mark C t
  have hf (z t) : 0 ≤ F z t := by
    unfold F
    split
    · exact le_rfl
    · exact mul_nonneg (mark_nn _ _) (mark_nn _ _)
  have hh := (s.pair hi hj h F hf (by intro z; simp [F])).2
  have heq (g : Perm X) : F (g i) (g j) = mark C (g i) * mark C (g j) :=
    ite_eq_right (g.injective.ne h)
  simp only [heq] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ ∑ z ∈ Y, ∑ t ∈ Y, mark C z * mark C t := by
      refine sum_le_sum fun z _ => sum_le_sum fun t _ => ?_
      unfold F
      split
      · exact mul_nonneg (mark_nn _ _) (mark_nn _ _)
      · exact le_rfl
    _ = _ := by rw [← sum_mul_sum,mark_sum hc,sq]

set_option maxRecDepth 8192 in
theorem Sample.second (s : Sample U Y ε w) (he : 0 ≤ ε) (hn : 1 < (Y.card:ℝ))
    (ht : T ⊆ U) (hc : C ⊆ Y) (hm : Y.card*μ = (T.card:ℝ)*C.card) :
    avg w (fun g => hits T C g ^ 2) ≤ avg w (hits T C) +
      ((1+ε)*(Y.card:ℝ) / ((Y.card:ℝ)-1))*μ^2 := by
  have h' := zero_lt_one.trans hn
  have hp := sub_pos.mpr hn
  have h := sum_le_sum (s:=T) fun i hi => sum_le_sum (s:=T) fun j hj =>
    s.hit_pair he hn hc (ht hi) (ht hj)
  simp only [sum_add_distrib,sum_ite_eq] at h
  rw [show (fun g => hits T C g ^ 2) = fun g => ∑ i ∈ T, ∑ j ∈ T,
        mark C (g i) * mark C (g j) by simp only [hits,sq,sum_mul_sum]]
  rw [show avg w (hits T C) = ∑ i ∈ T, avg w (fun g => mark C (g i)) from
    avg_sum w T (fun i g => mark C (g i))]
  simp only [avg_sum]
  refine h.trans_eq ?_
  rw [sum_congr rfl (show ∀ i ∈ T, (if i ∈ T then avg w (fun g => mark C (g i)) else 0) =
    avg w (fun g => mark C (g i)) from fun i hi => ite_eq_left hi)]
  simp only [sum_const,nsmul_eq_mul]
  congr 1
  field_simp
  linarith only [congrArg (fun x => x^2) hm]

end
end HexOrder

end

section

namespace HexOrder
open Real
noncomputable section

set_option maxRecDepth 8192 in
def rate (k : ℕ) : ℝ := min (19/20) (4/((k:ℝ)+1))

set_option maxRecDepth 8192 in
lemma rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

set_option maxRecDepth 8192 in
lemma rate_le (k : ℕ) : rate k ≤ 19/20 := min_le_left _ _

set_option maxRecDepth 8192 in
lemma rate_product (k : ℕ) : rate k * ((k:ℝ)+1) ≤ 4 :=
  (le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)).mp (min_le_right _ _)

set_option maxRecDepth 8192 in
theorem rate_power {n k f : ℕ} (hu : n < (k+1)^2*f) :
    (rate k)^130 * (n:ℝ) ≤ (f:ℝ)/8 := by
  have h₀ := rate_pos k
  have h₁ : rate k ^ 128 ≤ 1/128 :=
    (pow_le_pow_left₀ h₀.le (rate_le _) _).trans (by norm_num)
  have h₂ : rate k ^ 2 * ((k:ℝ)+1)^2 ≤ 16 := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) (rate_product k) 2).trans (by norm_num)
  have h₃ : (n:ℝ) ≤ ((k:ℝ)+1)^2*f := by exact_mod_cast hu.le
  calc
    _ ≤ rate k ^ 130 * (((k:ℝ)+1)^2*f) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = rate k ^ 128 * (rate k ^ 2 * ((k:ℝ)+1)^2) * f := by
      rw [show (130:ℕ) = 128+2 from rfl,pow_add]
      ring
    _ ≤ 1/128 * 16 * (f:ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul h₁ h₂ (by positivity) (by norm_num)) (Nat.cast_nonneg _)
    _ = _ := by ring

set_option maxRecDepth 8192 in
theorem rate_bound {n k f : ℕ} {N : ℝ} (hn : 100000000 ≤ n)
    (hN : N = (n:ℝ)-2) (hk : 1 ≤ k) (hf : 1 ≤ f)
    (h₁ : k^2*f ≤ n) (h₂ : 2*f ≤ n) :
    1 + k*((k:ℝ)*f/N) + ((k:ℝ)+1)*(2*(1/(n:ℝ))) ≤
      ((k:ℝ)+1)*(9/10 * rate k) := by
  have hn' : (100000000:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith only [hn']
  have hN' : 0 < N := by linarith only [hN,hn']
  have ht : (k:ℝ)^2*f ≤ n := by exact_mod_cast h₁
  have ht' : (k:ℝ)^2 ≤ n := by
    exact_mod_cast (le_mul_of_one_le_right (Nat.zero_le _) hf).trans h₁
  have hε : ((k:ℝ)+1)*(2*(1/(n:ℝ))) ≤ 1/20 := by
    rw [← mul_div_assoc,mul_one,← mul_div_assoc,div_le_iff₀ hn₀]
    linarith only [ht',hn',sq_nonneg ((k:ℝ)-40)]
  have hb : (k:ℝ)*((k:ℝ)*f/N) ≤ 11/10 := by
    rw [← mul_div_assoc,div_le_iff₀ hN']
    linarith only [hN,ht,hn']
  unfold rate
  rw [← mul_assoc ((k:ℝ)+1) (9/10:ℝ)]
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · by_cases h : k = 1
    · subst k
      have h₂' : 2*(f:ℝ) ≤ n := by exact_mod_cast h₂
      have hs : (f:ℝ)/N ≤ 3/5 := by
        rw [div_le_iff₀ hN']
        linarith only [hN,hn',h₂']
      norm_num at hε ⊢
      linarith only [hs,hε]
    have hk₂ : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    linarith only [hε,hb,hk₂]
  · rw [mul_right_comm _ (9/10:ℝ),mul_div_cancel₀ _ (by positivity)]
    linarith only [hb,hε]

end
end HexOrder

end

section

namespace HexOrder
open Finset Equiv
noncomputable section

set_option maxRecDepth 8192 in
lemma scatter {ε N μ M A B : ℝ} (he : ε ≤ 1/100000) (hN : 100000 ≤ N)
    (hm : 1000 ≤ μ) (ht : |M-1| ≤ ε)
    (h₁ : (1-ε)*μ ≤ A ∧ A ≤ (1+ε)*μ)
    (h₂ : B ≤ A + (1+ε)*N/(N-1)*μ^2) :
    B - 2*μ*A + M*μ^2 ≤ μ^2/200 := by
  have hp : 0 ≤ μ := by linarith only [hm]
  have h₃ : (1+ε)*N/(N-1) ≤ 1001/1000 := by
    rw [div_le_iff₀ (by linarith only [hN])]
    linarith only [hN,mul_le_mul_of_nonneg_right he (by linarith only [hN] : 0 ≤ N)]
  have h₄ : M ≤ 1+1/100000 := by linarith only [he,(abs_le.mp ht).2]
  have h₅ : 99999/100000*μ ≤ A := by
    linarith only [h₁.1,mul_le_mul_of_nonneg_right he hp]
  have h₆ : A ≤ 2*μ := by
    linarith only [h₁.2,mul_le_mul_of_nonneg_right he hp,hp]
  linarith only [h₂,h₆,mul_le_mul_of_nonneg_right h₃ (sq_nonneg μ),
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg μ),mul_le_mul_of_nonneg_right h₅ hp,
    mul_le_mul_of_nonneg_right hm hp,hp]

variable {X : Type} [Fintype X] [DecidableEq X] {U Y : Finset X}
  {ε μ H : ℝ} {w : Perm X → ℝ}

set_option maxRecDepth 8192 in
theorem Sample.select (s : Sample U Y ε w) (he : ε ≤ 1/100000)
    (hn : 100000 ≤ (Y.card:ℝ)) (hm : 1000 ≤ μ)
    (F G : Perm X → ℝ) (hg : ∀ g, 0 ≤ G g) (hH : 0 ≤ H)
    (h₁ : (1-ε)*μ ≤ avg w F ∧ avg w F ≤ (1+ε)*μ)
    (h₂ : avg w (fun g => (F g)^2) ≤ avg w F +
      ((1+ε)*(Y.card:ℝ) / ((Y.card:ℝ)-1))*μ^2)
    (h₃ : avg w G ≤ 9/10*H) :
    ∃ g, w g ≠ 0 ∧ μ/2 ≤ F g ∧ G g ≤ H := by
  let A := univ.filter fun g => w g ≠ 0 ∧ μ/2 ≤ F g
  have hp : 0 < μ := by linarith only [hm]
  have hd : avg w (fun g => (F g - μ)^2) ≤ μ^2/200 := by
    have hfun : (fun g => (F g - μ)^2) =
        fun g => (F g)^2 - 2*μ*F g + μ^2 := by funext g; ring
    rw [hfun,avg_add,avg_sub,avg_mul,avg_const]
    exact scatter he hn hm s.total h₁ h₂
  have hl : (∑ g, w g)*μ^2 ≤ (∑ g ∈ A, w g)*μ^2 +
      4*avg w (fun g => (F g - μ)^2) := by
    rw [show (∑ g ∈ A, w g) = ∑ g, if w g ≠ 0 ∧ μ/2 ≤ F g then w g else 0 from sum_filter _ _]
    rw [sum_mul,sum_mul,avg,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    have hw := s.nonneg g
    by_cases h : w g = 0
    · simp [h]
    by_cases ha : μ/2 ≤ F g
    · rw [ite_eq_left (And.intro h ha)]
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right (fun hh => ha hh.2),zero_mul,zero_add]
    have hx := pow_le_pow_left₀ (by positivity : 0 ≤ μ/2)
      (show μ/2 ≤ μ-F g by linarith only [lt_of_not_ge ha]) 2
    linarith only [mul_le_mul_of_nonneg_left hx hw]
  have hmass : 9/10 ≤ ∑ g ∈ A, w g := by
    have htot : 99/100 ≤ ∑ g, w g := by linarith only [he,(abs_le.mp s.total).1]
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    linarith only [hl,hd,mul_le_mul_of_nonneg_right htot (sq_nonneg μ),sq_nonneg μ]
  have hne : A.Nonempty := by
    by_contra! hh
    rw [hh,sum_empty] at hmass
    norm_num at hmass
  by_contra! hu
  have hs : (∑ g ∈ A, w g*H) < ∑ g ∈ A, w g*G g := by
    apply sum_lt_sum_of_nonempty hne
    intro g h
    obtain ⟨hw,hf⟩ := (mem_filter.mp h).2
    exact mul_lt_mul_of_pos_left (hu g hw hf) (lt_of_le_of_ne (s.nonneg g) hw.symm)
  rw [← sum_mul] at hs
  have ha : (∑ g ∈ A, w g*G g) ≤ avg w G :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => mul_nonneg (s.nonneg g) (hg g)
  exact hs.not_ge (ha.trans (h₃.trans (mul_le_mul_of_nonneg_right hmass hH)))

end
end HexOrder

end

section

namespace HexOrder.Sieve
open Finset Real
open scoped Classical

set_option maxRecDepth 8192 in
theorem half_log {z : ℕ} (hz : 2 ≤ z) : (1:ℝ)/2 ≤ log z := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at h
  have ht : (2:ℝ) ≤ z := by exact_mod_cast hz
  norm_num at h
  linarith only [h,log_le_log (by norm_num) ht]

set_option maxRecDepth 8192 in
theorem smooth_bound {z y : ℕ} (hz : 2 ≤ z) :
    H (A y z y) ≤ 20*log z := by
  let U := A y z y
  have hu (a : ℕ) (ha : a ∈ U) : 0 < a := (mem_Icc.mp (subset ha)).1
  have hs (a : ℕ) (ha : a ∈ U) (p : ℕ) (hp : p.Prime) (hd : p ∣ a) : p ≤ z := by
    have hpy := (Nat.le_of_dvd (hu a ha) hd).trans (mem_Icc.mp (subset ha)).2
    exact le_of_not_gt fun h => (mem_filter.mp ha).2 p hp h.le hpy hd
  have h₁ := smooth_log hz hu down hs
  let T := U.filter fun a => z^8 < a
  have h₂ : (8 * log z)*H T ≤ 4*H U*log z := by
    calc
      _ = ∑ m ∈ T, 8*log z*(m:ℝ)⁻¹ := by rw [H,mul_sum]
      _ ≤ ∑ m ∈ T, log m*(m:ℝ)⁻¹ := by
        refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hz' : (0:ℝ) < z := Nat.cast_pos.mpr (by omega)
        have ht : z^8 ≤ m := (mem_filter.mp hm).2.le
        have hl := Real.log_le_log (by positivity : (0:ℝ) < (z:ℝ)^8)
          (by exact_mod_cast ht : (z:ℝ)^8 ≤ m)
        rw [Real.log_pow] at hl
        simpa using hl
      _ ≤ ∑ m ∈ U, log m*(m:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m hm _ =>
          mul_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ m from hu m hm))) (by positivity)
      _ ≤ _ := h₁
  have hl := half_log hz
  have h₃ : 2*H T ≤ H U := by
    apply le_of_mul_le_mul_right _ (by linarith only [hl] : 0 < 4*log z)
    linarith only [h₂]
  have hsub : U \ T ⊆ Icc 1 (z^8) := by
    intro a ha
    obtain ⟨ha,ht⟩ := mem_sdiff.mp ha
    exact mem_Icc.mpr ⟨hu a ha,le_of_not_gt fun h => ht (mem_filter.mpr ⟨ha,h⟩)⟩
  have h₄ : H (U \ T) ≤ 1 + 8*log z := by
    calc
      _ ≤ H (Icc 1 (z^8)) := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (harmonic (z^8) : ℝ) := harmonic_real _
      _ ≤ 1 + log ((z^8:ℕ):ℝ) := harmonic_le_one_add_log _
      _ = _ := by rw [Nat.cast_pow,Real.log_pow]; norm_num
  have he : H (U \ T) + H T = H U :=
    sum_sdiff (show T ⊆ U by exact filter_subset _ _)
  change H U ≤ _
  linarith only [he,h₃,h₄,hl]

set_option maxRecDepth 8192 in
theorem card_bound {X z y : ℕ} (hz : 2 ≤ z) (hy : 2 ≤ y) (hxy : y ≤ X) :
    ((A X z y).card:ℝ)*log ((y+1:ℕ):ℝ) ≤ 640*(X:ℝ)*log z := by
  have hx : 2 ≤ X := hy.trans hxy
  have hp : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hpy : (0:ℝ) < y := Nat.cast_pos.mpr (by omega)
  have he := half_log hx
  have hl : 0 < log X := by linarith only [he]
  have hlow : log ((y+1:ℕ):ℝ) ≤ H (Icc 1 y) := by
    rw [harmonic_real]
    exact log_add_one_le_harmonic _
  have hup : H (Icc 1 (X*y)) ≤ 4*log X := by
    rw [harmonic_real]
    refine (harmonic_le_one_add_log _).trans ?_
    rw [Nat.cast_mul,log_mul hp.ne' hpy.ne']
    linarith only [he,log_le_log hpy (show (y:ℝ) ≤ X by exact_mod_cast hxy)]
  have htr := transfer X z y
  have hsmall := smooth_bound (y := y) hz
  have hc : ((A X z y).card:ℝ) * log X ≤ 8*(X:ℝ)*H (A X z y) := by
    refine (count subset down (by omega : 0 < X)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]) hp.le) (H_nonneg _)
  apply le_of_mul_le_mul_right _ hl
  calc
    _ ≤ ((A X z y).card:ℝ) * H (Icc 1 y) * log X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow (by positivity)) hl.le
    _ = ((A X z y).card:ℝ) * log X * H (Icc 1 y) := by ring
    _ ≤ 8*X*H (A X z y) * H (Icc 1 y) :=
      mul_le_mul_of_nonneg_right hc (H_nonneg _)
    _ = 8*X*(H (A X z y)*H (Icc 1 y)) := by ring
    _ ≤ 8*X*(4*log X*(20*log z)) :=
      mul_le_mul_of_nonneg_left (htr.trans (mul_le_mul hup hsmall (H_nonneg _) (by positivity)))
        (by positivity)
    _ = _ := by ring

set_option maxRecDepth 8192 in
theorem sieve (x y z : ℝ) (hxy : y ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) :
    (((Icc 1 ⌊x⌋₊).filter fun m => ∀ p : ℕ, p.Prime → z ≤ p → (p:ℝ) ≤ y →
      ¬ p ∣ m).card:ℝ) ≤ 640*x*log (2*z)/log y := by
  have he : ((Icc 1 ⌊x⌋₊).filter fun m => ∀ p : ℕ, p.Prime → z ≤ p → (p:ℝ) ≤ y →
      ¬ p ∣ m) = A ⌊x⌋₊ ⌈z⌉₊ ⌊y⌋₊ := by
    ext m
    simp only [A,Good,mem_filter,Nat.ceil_le,Nat.le_floor_iff (by linarith : 0 ≤ y)]
  have hl : 0 < log y := log_pos (by linarith)
  have hz' : 2 ≤ ⌈z⌉₊ := by
    exact_mod_cast (show (2:ℝ) ≤ ⌈z⌉₊ from hz.trans (Nat.le_ceil _))
  have hy' : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  rw [he,le_div_iff₀ hl]
  have h := card_bound hz' hy' (Nat.floor_mono hxy)
  refine le_trans ?_ (h.trans ?_)
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by
      rw [Nat.cast_add,Nat.cast_one]
      exact (Nat.lt_floor_add_one _).le)) (by positivity)
  · have hc : (⌈z⌉₊:ℝ) ≤ 2*z := by
      linarith only [hz,Nat.ceil_lt_add_one (by linarith : 0 ≤ z)]
    have hc' : (1:ℝ) ≤ ⌈z⌉₊ := by exact_mod_cast (show 1 ≤ ⌈z⌉₊ by omega)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))
      (log_le_log (by linarith only [hc']) hc) (log_nonneg hc') (by linarith)

end HexOrder.Sieve

end

section

namespace HexOrder.Sieve
open Finset Real
noncomputable section
open scoped Classical

set_option maxRecDepth 8192 in
def free (x y z : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun m => ∀ p : ℕ, p.Prime → z ≤ p → (p:ℝ) ≤ y → ¬p ∣ m

set_option maxRecDepth 8192 in
theorem free_bound {x y z : ℝ} (hxy : y ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) :
    ((free x y z).card:ℝ)*log y ≤ 640*x*log (2*z) :=
  (le_div_iff₀ (log_pos (by linarith : 1 < y))).mp (sieve x y z hxy hy hz)

variable {x y z : ℝ} {r : ℕ} {T : Finset ℕ} {a p : ℕ → ℕ}

set_option maxRecDepth 8192 in
def TopFactor (x y z : ℝ) (a p : ℕ → ℕ) (d : ℕ) : Prop :=
  1 ≤ a d ∧ d = a d * p d ∧ (d:ℝ) ≤ x ∧ z ≤ p d ∧ (p d:ℝ) ≤ y ∧
    ∀ q : ℕ, q.Prime → (p d:ℝ) < q → (q:ℝ) ≤ y → ¬q ∣ a d

set_option maxRecDepth 8192 in
theorem low_part (hy : 2 ≤ y) (hz : 2 ≤ z) (hzy : z ≤ y) (hx : y*y ≤ x)
    (hc : ∀ d ∈ T, TopFactor x y z a p d)
    (hr : ∀ b : ℕ, (T.filter fun d => a d = b).card ≤ r) :
    ((T.filter fun d => (p d:ℝ) < 2*z).card:ℝ)*log y ≤
      (r:ℝ)*(640*(x/z)*log (4*z)) := by
  have hz' : 0 < z := by linarith
  let S := T.filter fun d => (p d:ℝ) < 2*z
  have ha (d : ℕ) (hd : d ∈ S) : a d ∈ free (x/z) y (2*z) := by
    obtain ⟨hd,hp⟩ := mem_filter.mp hd
    obtain ⟨h₁,h₂,h₃,h₄,_,h₆⟩ := hc d hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,Nat.le_floor ((le_div_iff₀ hz').mpr ?_)⟩,?_⟩
    · exact (mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg _)).trans
        ((Nat.cast_mul _ _).symm.le.trans ((congrArg Nat.cast h₂.symm).le.trans h₃))
    · exact fun q hq hqz hqy => h₆ q hq (hp.trans_le hqz) hqy
  have h₁ : S.card ≤ r*(free (x/z) y (2*z)).card :=
    card_le_mul_card_image_of_maps_to ha r fun b _ =>
      le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) (hr b)
  have hy' : y ≤ x/z :=
    (le_div_iff₀ hz').mpr ((mul_le_mul_of_nonneg_left hzy (by linarith)).trans hx)
  have h₂ := free_bound hy' hy (by linarith : 2 ≤ 2*z)
  rw [show 2*(2*z) = 4*z by ring] at h₂
  refine le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast h₁ : (S.card:ℝ) ≤ (r:ℝ)*(free (x/z) y (2*z)).card)
    (log_nonneg (by linarith : 1 ≤ y))) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg r)

set_option maxRecDepth 8192 in
theorem top_bound (hy : 2 ≤ y) (hz : 2 ≤ z) (hx : y*y ≤ x)
    (hc : ∀ d ∈ T, TopFactor x y z a p d)
    (hr : ∀ b : ℕ, (T.filter fun d => a d = b).card ≤ r) :
    (T.card:ℝ)*log y ≤ 2560*r*(x/z)*log (4*z) := by
  have hx' : 0 ≤ x := (mul_self_nonneg _).trans hx
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt y (by norm_num : (1:ℝ) < 2)
  have hb : y < 2^k*z := hk.trans_le (le_mul_of_one_le_right (by positivity) (by linarith))
  clear hk
  induction k generalizing z T with
  | zero =>
    have he : T = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
      obtain ⟨_,_,_,h₁,h₂,_⟩ := hc d hd
      rw [pow_zero,one_mul] at hb
      exact hb.not_ge (h₁.trans h₂)
    rw [he,card_empty,Nat.cast_zero,zero_mul]
    have : 0 < z := by linarith
    exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  | succ k ih =>
    have hz' : 0 < z := by linarith
    by_cases hzy : z ≤ y
    swap
    · have he : T = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun d hd => ?_
        obtain ⟨_,_,_,h₁,h₂,_⟩ := hc d hd
        exact hzy (h₁.trans h₂)
      rw [he,card_empty,Nat.cast_zero,zero_mul]
      exact mul_nonneg (by positivity) (log_nonneg (by linarith))
    let U := T.filter fun d => ¬(p d:ℝ) < 2*z
    have hu (d : ℕ) (hd : d ∈ U) : TopFactor x y (2*z) a p d := by
      obtain ⟨hd,hd'⟩ := mem_filter.mp hd
      obtain ⟨h₁,h₂,h₃,_,h₅,h₆⟩ := hc d hd
      exact ⟨h₁,h₂,h₃,le_of_not_gt hd',h₅,h₆⟩
    have hv (b : ℕ) : (U.filter fun d => a d = b).card ≤ r :=
      le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) (hr b)
    rw [pow_succ,mul_assoc] at hb
    have hh := ih (by linarith : 2 ≤ 2*z) hu hv hb
    have hl := low_part hy hz hzy hx hc hr
    have hlog : log (4*(2*z)) ≤ 3/2*log (4*z) := by
      have ht := log_le_log (by norm_num : (0:ℝ) < 2^2)
        (by linarith : (2:ℝ)^2 ≤ 4*z)
      rw [log_pow] at ht
      rw [show 4*(2*z) = 2*(4*z) by ring,log_mul (by norm_num) (by positivity)]
      push_cast at ht
      linarith only [ht]
    have hc' := hh.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    have hf := card_filter_add_card_filter_not (s := T) (fun d => (p d:ℝ) < 2*z)
    rw [← hf,Nat.cast_add,add_mul]
    refine (add_le_add hl hc').trans_eq ?_
    field_simp
    ring

end
end HexOrder.Sieve

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace HexSym
open Equiv WordBall
open scoped Pointwise
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}

set_option maxRecDepth 8192 in
def evenLetters (S : Finset (Perm V)) : Finset (Perm V) := by
  classical
  exact (ball (S ∪ S⁻¹) 3).filter (fun g => g ∈ alternatingGroup V)

set_option maxRecDepth 8192 in
theorem mem_evenLetters {g : Perm V} :
    g ∈ evenLetters S ↔ g ∈ ball (S ∪ S⁻¹) 3 ∧ g ∈ alternatingGroup V :=
  by classical simp [evenLetters]

set_option maxRecDepth 8192 in
lemma pair_rep {a b : Perm V} (ha : a ∈ ball S 1) (hb : b ∈ ball S 1) :
    ∃ c ∈ ball S 1, Perm.sign c = Perm.sign (a*b) := by
  rw [map_mul]
  rcases Int.units_eq_one_or (Perm.sign a) with he|he
  · exact ⟨b,hb,by rw [he,one_mul]⟩
  rcases Int.units_eq_one_or (Perm.sign b) with hf|hf
  · exact ⟨a,ha,by rw [hf,mul_one]⟩
  exact ⟨1,one_mem _ _,by rw [map_one,he,hf,neg_mul_neg,one_mul]⟩

set_option maxRecDepth 8192 in
lemma split_word (l : List (Perm V)) (hl : ∀ a ∈ l, a ∈ S ∪ S⁻¹) :
    ∃ c ∈ ball (S ∪ S⁻¹) 1, c⁻¹ * l.prod ∈ Subgroup.closure (evenLetters S : Set (Perm V)) := by
  induction l with
  | nil => exact ⟨1,one_mem _ _,by simp⟩
  | cons a l ih =>
    obtain ⟨b,hb,hu⟩ := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
    have ha : a ∈ ball (S ∪ S⁻¹) 1 :=
      mem_ball.mpr ⟨[a],fun x hx => (List.mem_singleton.mp hx).symm ▸ hl a List.mem_cons_self,
        le_rfl,by simp⟩
    obtain ⟨c,hc,he⟩ := pair_rep ha hb
    have hm : c⁻¹ * (a*b) ∈ evenLetters S := by
      refine mem_evenLetters.mpr ⟨WordBall.mul_mem
        (WordBall.inv_mem (Diameter.symmetric S) hc) (WordBall.mul_mem ha hb),?_⟩
      rw [Perm.mem_alternatingGroup,map_mul,map_inv,he,inv_mul_cancel]
    refine ⟨c,hc,?_⟩
    have hh := (Subgroup.closure (evenLetters S : Set (Perm V))).mul_mem
      (Subgroup.subset_closure hm) hu
    rwa [List.prod_cons,← show c⁻¹ * (a*b) * (b⁻¹*l.prod) = c⁻¹ * (a*l.prod) by
      rw [mul_assoc,mul_assoc,mul_inv_cancel_left]]

set_option maxRecDepth 8192 in
theorem representative (hS : Subgroup.closure (S : Set (Perm V)) = ⊤) (g : Perm V) :
    ∃ c ∈ ball (S ∪ S⁻¹) 1, c⁻¹ * g ∈ Subgroup.closure (evenLetters S : Set (Perm V)) := by
  have hg := GroupGrowth.short (Diameter.symmetric S) ((Diameter.closure_symmetric S).trans hS) g
  obtain ⟨l,hl,_,rfl⟩ := GroupGrowth.mem_words.mp hg
  exact split_word l hl

set_option maxRecDepth 8192 in
theorem generate (hS : Subgroup.closure (S : Set (Perm V)) = ⊤) :
    Subgroup.closure (evenLetters S : Set (Perm V)) = alternatingGroup V := by
  have hle : Subgroup.closure (evenLetters S : Set (Perm V)) ≤ alternatingGroup V :=
    (Subgroup.closure_le _).mpr (fun _ hg => (mem_evenLetters.mp hg).2)
  refine le_antisymm hle ?_
  intro g hg
  obtain ⟨c,hc,hu⟩ := representative hS g
  have he : c ∈ alternatingGroup V := by
    have h := (alternatingGroup V).mul_mem hg ((alternatingGroup V).inv_mem (hle hu))
    rwa [mul_inv_rev,inv_inv,mul_inv_cancel_left] at h
  have hm := mem_evenLetters.mpr ⟨ball_mono (by decide : 1 ≤ 3) hc,he⟩
  have hh := (Subgroup.closure (evenLetters S : Set (Perm V))).mul_mem
    (Subgroup.subset_closure hm) hu
  rwa [mul_inv_cancel_left] at hh

end
end HexSym

end

section

namespace HexSym
open Equiv WordBall
open scoped Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
  {W : ℕ} {g : Perm V}

set_option maxRecDepth 8192 in
lemma expand_letter (hg : g ∈ evenLetters S ∪ (evenLetters S)⁻¹) :
    g ∈ ball (S ∪ S⁻¹) 3 := by
  rcases Finset.mem_union.mp hg with h|h
  · exact (mem_evenLetters.mp h).1
  obtain ⟨a,ha,rfl⟩ := Finset.mem_inv.mp h
  exact WordBall.inv_mem (Diameter.symmetric S) (mem_evenLetters.mp ha).1

set_option maxRecDepth 8192 in
theorem expand_word (hg : g ∈ ball (evenLetters S ∪ (evenLetters S)⁻¹) W) :
    g ∈ ball (S ∪ S⁻¹) (3*W) := by
  obtain ⟨l,hl,hk,rfl⟩ := mem_ball.mp hg
  apply WordBall.ball_mono (Nat.mul_le_mul_left 3 hk)
  clear hk hg
  induction l with
  | nil => exact one_mem _ _
  | cons a l ih =>
    rw [List.prod_cons,List.length_cons,Nat.mul_succ,add_comm]
    exact WordBall.mul_mem (expand_letter (hl a List.mem_cons_self))
      (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

set_option maxRecDepth 8192 in
theorem reduce_words (hS : Subgroup.closure (S : Set (Perm V)) = ⊤)
    (hA : ∀ a ∈ alternatingGroup V, a ∈ ball (evenLetters S ∪ (evenLetters S)⁻¹) W)
    (g : Perm V) : g ∈ ball (S ∪ S⁻¹) (3*W+1) := by
  obtain ⟨c,hc,hu⟩ := representative hS g
  rw [generate hS] at hu
  have h := WordBall.mul_mem hc (expand_word (hA _ hu))
  rwa [mul_inv_cancel_left,add_comm] at h

end HexSym

end

section

namespace Hexagon
open Real
noncomputable section

set_option maxRecDepth 8192 in
def stages (L : ℝ) := ⌈4 * log (2+log L)⌉₊

end
end Hexagon

end

section

namespace Hexagon.Batch
open Finset Law Equiv LowDegree Five Four Four.Grow Block
noncomputable section

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
    {q : ℕ} {d a : ℝ} {p : Prob V}
    {G : Fin q → (J → V) → Edges V}

set_option maxRecDepth 8192 in
def batch (G : Fin q → (J → V) → Edges V) (P : J → V) : Edges V := join (fun i => G i P)

set_option maxRecDepth 8192 in
theorem batch_mass [Nonempty V]
    (hm : ∀ i, (1-10*a)*Fintype.card V*d ≤ avg fun P => ((G i P).card:ℝ))
    (ho : ∀ i j, i ≠ j → avg (fun P => hit (G i P) (G j P)) ≤ 4*d^2) :
    (1-10*a)*Fintype.card V*(q*d) - 4*(q*d)^2 ≤
      avg fun P => ((batch G P).card:ℝ) := by
  let c (P : J → V) (i j : Fin q) := if i = j then 0 else hit (G i P) (G j P)
  have h (P : J → V) :
      ∑ i, ((G i P).card:ℝ) ≤ (batch G P).card + ∑ i, ∑ j, c P i j :=
    join_lower (fun i => G i P)
  have hu := avg_mono h
  rw [avg_sum,avg_add,avg_sum] at hu
  have hi (i : Fin q) : avg (fun P => ∑ j, c P i j) ≤ (q:ℝ)*(4*d^2) := by
    rw [avg_sum]
    have ht (j : Fin q) : avg (fun P => c P i j) ≤ 4*d^2 := by
      by_cases he : i = j
      · simp only [c,he,↓reduceIte,avg_const]
        positivity
      · simpa only [c,he,↓reduceIte] using ho i j he
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun j _ => ht j)
  have h₁ := sum_le_sum (s:=univ) (fun i _ => hm i)
  have h₂ := sum_le_sum (s:=univ) (fun i _ => hi i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁ h₂
  linarith only [hu,h₁,h₂]

set_option maxRecDepth 8192 in
theorem batch_error (he : ∀ i, disturbance (G i) p ≤ 1000*a^9*Fintype.card V*d) :
    disturbance (batch G) p ≤ 1000*a^9*Fintype.card V*(q*d) := by
  have h (P : J → V) :
      p.E (fun g => ∑ z, rowChange (batch G P) (batch G (g ∘ P)) g z) ≤
      ∑ i, p.E (fun g => ∑ z, rowChange (G i P) (G i (g ∘ P)) g z) := by
    unfold Prob.E
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun g _ => ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg g)
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    unfold rowChange
    conv_rhs => rw [sum_comm]
    exact sum_le_sum fun x _ => join_lipschitz (fun i => G i P)
      (fun i => G i (g ∘ P)) (z,x) (g z,g x)
  have hu := avg_mono h
  rw [avg_sum] at hu
  refine hu.trans ?_
  have hh := sum_le_sum (s:=univ) fun i _ => he i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.trans_eq (by ring)

set_option maxRecDepth 8192 in
theorem assemble [Nonempty V] {ξ ν : Prob V}
    (hr : ∀ i P, rowBound (G i P) d) (hc : ∀ i P x, col (G i P) x ≤ d)
    (hm : ∀ i, (1-10*a)*Fintype.card V*d ≤ avg fun P => ((G i P).card:ℝ))
    (ho : ∀ i j, i ≠ j → avg (fun P => hit (G i P) (G j P)) ≤ 4*d^2)
    (hξ : ∀ i, disturbance (G i) ξ ≤ 1000*a^9*Fintype.card V*d)
    (hν : ∀ i, disturbance (G i) ν ≤ 1000*a^9*Fintype.card V*d) :
    Quality (batch G) a (q*d) ξ ν := by
  have h (P : J → V) : rowBound (batch G P) (q*d) ∧ ∀ x, col (batch G P) x ≤ q*d := by
    simpa only [batch,Fintype.card_fin] using join_degrees (fun i => G i P)
      (fun i => hr i P) (fun i => hc i P)
  exact ⟨fun P => (h P).1,fun P => (h P).2,batch_mass hm ho,batch_error hξ,batch_error hν⟩

end
end Hexagon.Batch

end

section

namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

variable {ξ ν : Prob V}

set_option maxRecDepth 8192 in
def bill (n d t a : ℝ) := 10*a*t*d + 11*(t*d)^2/n

set_option maxRecDepth 8192 in
lemma bill_bound {n s : ℝ} (hn : 0 < n) (hd : 1 ≤ d) (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hs : 0 ≤ s) (hs' : s ≤ t) :
    s*d-bill n d t a ≤
      s/n*((1-10*a)*n*d-4*d^2) - n*(2*(s/n*d)^2+5*(1/n^2)) := by
  have hd' : 0 ≤ d := by linarith
  have ht' : 0 ≤ t := by linarith
  have h₁ : s*d^2 ≤ (t*d)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have h₂ : (s*d)^2 ≤ (t*d)^2 :=
    pow_le_pow_left₀ (by positivity) (by gcongr) _
  have h₃ : 1 ≤ (t*d)^2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ht hd)
  have h₄ := mul_le_mul_of_nonneg_left hs' (show 0 ≤ n*a*d by positivity)
  unfold bill
  field_simp
  linarith only [h₁,h₂,h₃,h₄]

set_option maxRecDepth 8192 in
lemma at_set [Nonempty V] (h : Quality A a d ξ ν)
    (hn : 100 ≤ Fintype.card V) (hd : 1 ≤ d) (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hξ : Close ξ 6 ((Fintype.card V:ℝ)^(-50:ℝ))) (U : Finset V) (hu : (U.card:ℝ) ≤ t) :
    U.card*d-bill (Fintype.card V) d t a ≤
      avg fun P => ξ.E fun g => ((nb (U.map g.toEmbedding) (A P)).card:ℝ) := by
  let n : ℝ := Fintype.card V
  let r := (U.card:ℝ)/n
  have hn' : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 ≤ r := by unfold r; positivity
  have hempty (x : V) : col ∅ x ≤ d := by simpa [col,bit] using (show 0 ≤ d by linarith)
  have hb (P : J → V) :
      r*((A P).card:ℝ)-n*(2*(r*d)^2+5*(1/n^2)) ≤
        ξ.E (fun g => ((nb (U.map g.toEmbedding) (A P)).card:ℝ)) := by
    simpa [overlap,bit,nb,r,n] using expected_size hn hξ U (h.col P) hempty
  have hh := avg_mono hb
  rw [avg_sub,avg_mul,avg_const] at hh
  exact (bill_bound hn' hd ht ha (Nat.cast_nonneg _) hu).trans
    ((sub_le_sub (mul_le_mul_of_nonneg_left h.mass hr) le_rfl).trans hh)

set_option maxRecDepth 8192 in
def amount (S : Scheme V) : ℝ := ∑ i, S.w i*((S.U i).card:ℝ)

set_option maxRecDepth 8192 in
lemma nb_lipschitz {G : Finset (V × V)} (hr : rowBound G d)
    (U W : Finset V) (g : Perm V) (hd : 1 ≤ d) :
    ((nb (U.map g.toEmbedding) G).card:ℝ) ≤ (nb W G).card + 2*d*setChange U W g := by
  have he : rowBound (∅ : Finset (V × V)) d :=
    fun _ => by simpa using (show (0:ℝ) ≤ d by linarith)
  have h := expand_diff U W G ∅ g ((nb (U.map g.toEmbedding) G).card:ℝ) hr he
  change max (((nb (U.map g.toEmbedding) G).card:ℝ) - (nb W G).card) 0 ≤
    max (((nb (U.map g.toEmbedding) G).card:ℝ)-(nb (U.map g.toEmbedding) G).card) 0 + _ at h
  rw [sub_self,max_self,zero_add] at h
  linarith only [(le_max_left _ _).trans h]

set_option maxRecDepth 8192 in
theorem gain [Nonempty V] (h : Quality A a d ξ ν)
    (hn : 100 ≤ Fintype.card V) (hd : 1 ≤ d) (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hξ : Close ξ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (S : Scheme V) (hu : ∀ i, ((S.U i).card:ℝ) ≤ t) :
    amount S*d-bill (Fintype.card V) d t a ≤ amount (advance S A)+2*d*S.transport ξ := by
  let f (P : J → V) (U : Finset V) := ((nb U (A P)).card:ℝ)
  have h₁ (i : S.I) : (S.U i).card*d-bill (Fintype.card V) d t a ≤
      avg (fun P => ξ.E (fun g => f P (S.W i g))) +
        2*d*ξ.E (fun g => setChange (S.U i) (S.W i g) g) := by
    have hf (P : J → V) :
        ξ.E (fun g => f P ((S.U i).map g.toEmbedding)) ≤
        ξ.E (fun g => f P (S.W i g)) + 2*d*ξ.E (fun g => setChange (S.U i) (S.W i g) g) := by
      rw [← Prob.E_mul,← Scale.E_add]
      exact Scale.E_mono ξ (fun g => nb_lipschitz (h.row P) _ _ _ hd)
    have hh := avg_mono hf
    rw [avg_add,avg_const] at hh
    exact (at_set h hn hd ht ha hξ _ (hu i)).trans hh
  have h₂ (P : J → V) :
      ∑ i, S.w i*ξ.E (fun g => f P (S.W i g)) = ∑ i, S.w i*f P (S.U i) := by
    rw [Scale.mean_E S.w ξ (fun i g => f P (S.W i g))]
    simp_rw [S.distribution]
    exact ξ.E_const _
  have h₃ : ∑ i, S.w i*avg (fun P => ξ.E (fun g => f P (S.W i g))) = amount (advance S A) := by
    change _ = ∑ i : S.I × (J → V), Scale.drawOne S.w i * f i.2 (S.U i.1)
    simp_rw [← avg_mul]
    rw [← avg_sum]
    simp_rw [h₂]
    exact (Scale.drawOne_eq S.w (fun i P => f P (S.U i))).symm
  have hall := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (S.nn i)
  simp only [mul_sub,sum_sub_distrib,mul_add,sum_add_distrib,← mul_assoc,← sum_mul,S.total,one_mul] at hall
  rw [h₃] at hall
  refine hall.trans (add_le_add le_rfl (le_of_eq ?_))
  unfold Scheme.transport
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

end
end Hexagon.Block

end

section

namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section

open Four.Scale
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}

variable {G H : Finset (V × V)}

set_option maxRecDepth 8192 in
lemma occupied (U : Finset V) (G : Finset (V × V)) (x : V) :
    bit (nb U G) x ≤ ∑ z ∈ U, bit G (z,x) := by
  have h := expand_occupied x U G ∅
  rw [show incoming ∅ U 1 x = 0 by simp [incoming],Nat.cast_zero,add_zero] at h
  refine h.trans_eq ?_
  simp only [incoming,Perm.one_apply,Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : (z,x) ∈ G <;> simp [bit,he]

set_option maxRecDepth 8192 in
lemma nb_size (U : Finset V) (h : rowBound G d) :
    ((nb U G).card:ℝ) ≤ (U.card:ℝ)*d := by
  rw [← bit_sum]
  refine (sum_le_sum (s:=univ) fun x _ => occupied U G x).trans ?_
  rw [sum_comm]
  exact (sum_le_sum (s:=U) fun z _ => row_total h 1 z).trans_eq
    (by simp [sum_const])

set_option maxRecDepth 8192 in
lemma moved (U W : Finset V) (G : Finset (V × V)) (g : Perm V) (h : rowBound H d) :
    setChange (nb U G) (nb W H) g ≤
      (∑ z ∈ U, rowChange G H g z)+d*setChange U W g := by
  have hz (z : V) : rowChange G G 1 z = 0 := by simp [rowChange]
  refine le_trans ?_ (show (∑ x, |(incoming G U 1 x:ℝ)-incoming H W 1 (g x)|) ≤ _ by
    simpa only [hz,sum_const_zero,zero_add] using change_counts G G H U W 1 g h)
  refine sum_le_sum fun x _ => ?_
  have he (A : Finset (V × V)) (Y : Finset V) (v : V) :
      bit (nb Y A) v = if 0 < incoming A Y 1 v then 1 else 0 := by
    simp [bit,nb,mem_expandSet,show incoming ∅ Y 1 v = 0 by simp [incoming]]
  rw [he,he]
  generalize incoming G U 1 x = m
  generalize incoming H W 1 (g x) = n
  split_ifs with h₁ h₂ h₂
  · simpa only [sub_self,abs_zero] using abs_nonneg ((m:ℝ)-n)
  · rw [show n = 0 by omega]
    simpa using (show (1:ℝ) ≤ m by exact_mod_cast h₁)
  · rw [show m = 0 by omega]
    simpa using (show (1:ℝ) ≤ n by exact_mod_cast h₂)
  · simpa only [sub_self,abs_zero] using abs_nonneg ((m:ℝ)-n)

variable [Nonempty V]

set_option maxRecDepth 8192 in
theorem point (S : Scheme V) {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ x, S.marginal x ≤ r) (hc : ∀ P x, col (A P) x ≤ d) (x : V) :
    (advance S A).marginal x ≤ r*d := by
  let f (i : S.I) (P : J → V) := bit (nb (S.U i) (A P)) x
  change (∑ i : S.I × (J → V), drawOne S.w i * f i.1 i.2) ≤ _
  rw [drawOne_eq S.w f]
  change avg (fun P => ∑ i, S.w i*f i P) ≤ _
  refine avg_upper ?_
  rw [mul_comm]
  refine le_trans ?_ (show (∑ _P : J → V, r*d) ≤ _ by rw [sum_const,card_univ,nsmul_eq_mul])
  refine sum_le_sum fun P _ => ?_
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (occupied (S.U i) (A P) x) (S.nn i)) ?_
  exact (mean_mask S.w S.U hm (fun z => bit (A P) (z,x))
    (fun z => by unfold bit; split <;> norm_num)).trans (mul_le_mul_of_nonneg_left (hc P x) hr)

set_option maxRecDepth 8192 in
theorem transfer (S : Scheme V) {r : ℝ} (hm : ∀ x, S.marginal x ≤ r)
    (hc : ∀ P, rowBound (A P) d) (ρ : Prob V) :
    (advance S A).transport ρ ≤ r*disturbance A ρ+d*S.transport ρ := by
  let f (i : S.I) (P : J → V) := ρ.E (fun g =>
    setChange (nb (S.U i) (A P)) (nb (S.W i g) (A (g ∘ P))) g)
  let R (P : J → V) (g : Perm V) (z : V) := rowChange (A P) (A (g ∘ P)) g z
  have h (P : J → V) :
      ∑ i, S.w i*f i P ≤ r*ρ.E (fun g => ∑ z, R P g z)+d*S.transport ρ := by
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Scale.E_mono ρ (fun g => moved (S.U i) (S.W i g) (A P) g (hc (g ∘ P)))) (S.nn i)) ?_
    simp only [Scale.E_add,Prob.E_mul,mul_add,sum_add_distrib]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [mean_E S.w ρ (fun i g => ∑ z ∈ S.U i, R P g z),← Prob.E_mul]
      refine Scale.E_mono ρ fun g => ?_
      exact mean_mask S.w S.U hm _ (fun z => sum_nonneg fun _ _ => abs_nonneg _)
    · unfold Scheme.transport
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  change (∑ i : S.I × (J → V), drawOne S.w i * f i.1 i.2) ≤ _
  rw [drawOne_eq S.w f]
  have hh := avg_mono h
  rw [avg_add,avg_mul,avg_const] at hh
  exact hh

end
end Hexagon.Block

end

section

namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

abbrev Idx (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (finrank ℝ E)

set_option maxRecDepth 8192 in
def diag {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E) (s : I → ℝ) : E →ₗ[ℝ] E :=
  e.toBasis.constr ℝ (fun i => s i • e i)

omit [FiniteDimensional ℝ E] in
set_option maxRecDepth 8192 in
lemma diag_val {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E) (s : I → ℝ) (i : I) :
    diag e s (e i) = s i • e i := by
  exact e.toBasis.constr_basis ℝ (fun j => s j • e j) i

omit [FiniteDimensional ℝ E] in
set_option maxRecDepth 8192 in
lemma diag_entry {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E) (s : I → ℝ) (i : I) (x : E) :
    ⟪e i,diag e s x⟫ = s i * ⟪e i,x⟫ := by
  have he : diag e s x = ∑ j, ⟪e j,x⟫ • (s j • e j) := by
    simpa only [map_sum,map_smul,diag_val] using congrArg (diag e s) (e.sum_repr' x).symm
  rw [he,inner_sum,sum_eq_single i]
  · rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,e.norm_eq_one]
    ring
  · intro j _ hj
    rw [real_inner_smul_right,real_inner_smul_right,e.inner_eq_zero (Ne.symm hj)]
    ring
  · simp

structure Data (T : E →ₗ[ℝ] F) where
  e : OrthonormalBasis (Idx E) ℝ E
  s : Idx E → ℝ
  pos : ∀ i, 0 ≤ s i
  gram : ∀ i x, ⟪T (e i),T x⟫ = s i ^ 2 * ⟪e i,x⟫

set_option maxRecDepth 8192 in
def make (T : E →ₗ[ℝ] F) : Data T := by
  let H := T.isSymmetric_adjoint_comp_self
  let e := H.eigenvectorBasis rfl
  let θ := H.eigenvalues rfl
  let s (j) := ‖T (e j)‖
  have eig (j) : T.adjoint (T (e j)) = θ j • e j := by
    simpa only [LinearMap.comp_apply,RCLike.ofReal_real_eq_id,id_eq] using
      H.apply_eigenvectorBasis rfl j
  have gram (j) (x : E) : ⟪T (e j),T x⟫ = θ j * ⟪e j,x⟫ := by
    rw [← T.adjoint_inner_left,eig,real_inner_smul_left]
  have sqval (j) : θ j = s j ^ 2 := by
    have hh := gram j (e j)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,mul_one] at hh
    exact hh.symm
  exact ⟨e,s,fun j => norm_nonneg _,fun j x => (gram j x).trans (by rw [sqval])⟩

namespace Data
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {T : E →ₗ[ℝ] F} (D : Data T)

set_option maxRecDepth 8192 in
def H : E →ₗ[ℝ] E := diag D.e D.s
set_option maxRecDepth 8192 in
def lift : E →ₗ[ℝ] F := T.comp (diag D.e (fun i => (D.s i)⁻¹))

set_option maxRecDepth 8192 in
lemma represent (x : E) : ‖D.H x‖^2 = ‖T x‖^2 := by
  have hx : T x = ∑ j, ⟪D.e j,x⟫ • T (D.e j) := by
    simpa only [map_sum,map_smul] using congrArg T (D.e.sum_repr' x).symm
  rw [← D.e.sum_sq_inner_right,← real_inner_self_eq_norm_sq (T x)]
  conv_rhs => lhs; rw [hx]
  rw [sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,D.gram,H,diag_entry]
  ring

set_option maxRecDepth 8192 in
lemma contract (x : E) : ‖D.lift x‖^2 ≤ ‖x‖^2 := by
  rw [lift,LinearMap.comp_apply,← D.represent,← D.e.sum_sq_inner_right,
    ← D.e.sum_sq_inner_right x]
  refine sum_le_sum fun i _ => ?_
  rw [H,diag_entry,diag_entry,← mul_assoc]
  by_cases h : D.s i = 0
  · simp [h,sq_nonneg]
  · rw [mul_inv_cancel₀ h,one_mul]

set_option maxRecDepth 8192 in
lemma preimage (x : E) : D.lift (D.H x) = T x := by
  let B := diag D.e (fun i => (D.s i)⁻¹)
  have hh : D.H (B (D.H x) - x) = 0 := by
    apply Polar.coordinates D.e
    intro i
    unfold B H
    rw [diag_entry,inner_sub_right,diag_entry,diag_entry,inner_zero_right]
    by_cases h : D.s i = 0
    · rw [h,zero_mul]
    · rw [← mul_assoc,inv_mul_cancel₀ h,one_mul,sub_self,mul_zero]
  have hz := D.represent (B (D.H x)-x)
  rw [hh,norm_zero,zero_pow (by decide : 2 ≠ 0),map_sub] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz.symm))

set_option maxRecDepth 8192 in
lemma entry (i : Idx E) (x : E) :
    ⟪D.lift (D.e i),T x⟫ = D.s i * ⟪D.e i,x⟫ := by
  rw [lift,LinearMap.comp_apply,diag_val,map_smul,real_inner_smul_left,D.gram]
  by_cases h : D.s i = 0
  · simp [h]
  · field_simp

set_option maxRecDepth 8192 in
lemma eigen (i : Idx E) : D.H (D.e i) = D.s i • D.e i := diag_val _ _ _

set_option maxRecDepth 8192 in
lemma factor (i : Idx E) : T (D.e i) = D.s i • D.lift (D.e i) := by
  rw [← D.preimage,D.eigen,map_smul]

end Data

end
end Hexagon.Factor

end

section

namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

variable {I J : Type} [Fintype I] [Fintype J]

set_option maxRecDepth 8192 in
def mass (e : OrthonormalBasis I ℝ E) (T : E →ₗ[ℝ] F) := ∑ i, ‖T (e i)‖^2

set_option maxRecDepth 8192 in
lemma adj_mass (e : OrthonormalBasis I ℝ E) (f : OrthonormalBasis J ℝ F)
    (T : E →ₗ[ℝ] F) : mass e T = mass f T.adjoint := by
  unfold mass
  have h (i : I) : ‖T (e i)‖^2 = ∑ j, ⟪T.adjoint (f j),e i⟫^2 := by
    simp_rw [T.adjoint_inner_left,f.sum_sq_inner_right]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => e.sum_sq_inner_left _

set_option maxRecDepth 8192 in
lemma same_mass (e : OrthonormalBasis I ℝ E) (b : OrthonormalBasis J ℝ E)
    (T : E →ₗ[ℝ] F) : mass e T = mass b T := by
  let f := stdOrthonormalBasis ℝ F
  exact (adj_mass e f T).trans (adj_mass b f T).symm

set_option maxRecDepth 8192 in
lemma contract_adj {L : E →ₗ[ℝ] F} (h : ∀ x, ‖L x‖^2 ≤ ‖x‖^2) (y : F) :
    ‖L.adjoint y‖^2 ≤ ‖y‖^2 := by
  let x := L.adjoint y
  have hx : ‖L x‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h x)
  have he : ‖x‖^2 = ⟪y,L x⟫ := by
    rw [← L.adjoint_inner_left]
    exact (real_inner_self_eq_norm_sq x).symm
  have hu := (abs_le.mp (abs_real_inner_le_norm y (L x))).2.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  change ‖x‖^2 ≤ ‖y‖^2
  linarith only [hu,he,sq_nonneg (‖x‖-‖y‖)]

set_option maxRecDepth 8192 in
lemma frame_bound (e : OrthonormalBasis I ℝ E) {L : E →ₗ[ℝ] F}
    (h : ∀ x, ‖L x‖^2 ≤ ‖x‖^2) (y : F) :
    ∑ i, ⟪L (e i),y⟫^2 ≤ ‖y‖^2 := by
  simp_rw [← L.adjoint_inner_right,e.sum_sq_inner_right]
  exact contract_adj h y

set_option maxRecDepth 8192 in
lemma scalar (s t a b : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s*a-t*a)^2 ≤ (s*a-t*b)^2+(s*b-t*a)^2 := by
  linarith only [sq_nonneg ((s-t)*b),mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a-b))]

end
end Hexagon.Factor

end

end BabaiDiameter
