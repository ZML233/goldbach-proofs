import Mathlib
import Conjectures.BenGreen.U4Cubic

namespace Conjectures.BenGreen.U4Slice.Core

open scoped BigOperators Classical
open Finset

noncomputable section

private def dotV {p n : ℕ} (u v : Fin n → ZMod p) : ZMod p :=
  ∑ j : Fin n, u j * v j

private lemma dotV_add_left {p n : ℕ} (u₁ u₂ v : Fin n → ZMod p) :
    dotV (u₁ + u₂) v = dotV u₁ v + dotV u₂ v := by
  simp [dotV, add_mul, Finset.sum_add_distrib]

private lemma dotV_sub_left {p n : ℕ} (u₁ u₂ v : Fin n → ZMod p) :
    dotV (u₁ - u₂) v = dotV u₁ v - dotV u₂ v := by
  simp [dotV, sub_mul, Finset.sum_sub_distrib]

private lemma dotV_sub_right {p n : ℕ} (u v₁ v₂ : Fin n → ZMod p) :
    dotV u (v₁ - v₂) = dotV u v₁ - dotV u v₂ := by
  simp [dotV, mul_sub, Finset.sum_sub_distrib]

private lemma dotV_smul_left {p n : ℕ} (c : ZMod p) (u v : Fin n → ZMod p) :
    dotV (c • u) v = c * dotV u v := by
  simp [dotV, Finset.mul_sum, mul_assoc]

private lemma dotV_single_left {p n : ℕ} (j₀ : Fin n) (v : Fin n → ZMod p) :
    dotV (Pi.single j₀ (1 : ZMod p)) v = v j₀ := by
  simp [dotV, Pi.single_apply]

private lemma totalDegree_sum_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (m : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ m) :
    (∑ i ∈ s, f i).totalDegree ≤ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a t)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

private lemma totalDegree_aeval_le_of_deg_le_one
    {σ τ R : Type*} [CommSemiring R]
    (g : σ → MvPolynomial τ R) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (P : MvPolynomial σ R) :
    (MvPolynomial.aeval g P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  refine totalDegree_sum_le (R := R) P.support
    (fun d => MvPolynomial.aeval g (MvPolynomial.monomial d (P.coeff d))) P.totalDegree fun d hd => ?_
  rw [MvPolynomial.aeval_monomial]
  have h1 : (MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, g i ^ d i).totalDegree ≤
      (∏ i ∈ d.support, g i ^ d i).totalDegree := by
    calc
      (MvPolynomial.C (P.coeff d) * ∏ i ∈ d.support, g i ^ d i).totalDegree
          ≤ (MvPolynomial.C (P.coeff d) : MvPolynomial τ R).totalDegree +
              (∏ i ∈ d.support, g i ^ d i).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ = 0 + (∏ i ∈ d.support, g i ^ d i).totalDegree := by rw [MvPolynomial.totalDegree_C]
      _ = (∏ i ∈ d.support, g i ^ d i).totalDegree := zero_add _
  have h2 : (∏ i ∈ d.support, g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, (g i ^ d i).totalDegree := by
    induction d.support using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)
  have h3 : ∑ i ∈ d.support, (g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (g i ^ d i).totalDegree ≤ d i * (g i).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ d i * 1 := Nat.mul_le_mul_left _ (hg i)
      _ = d i := mul_one _
  have h4 : ∑ i ∈ d.support, d i ≤ P.totalDegree :=
    Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum (fun _ e => e)) hd
  have heq : (Finsupp.prod d fun i k => g i ^ k) = ∏ i ∈ d.support, g i ^ d i := rfl
  rw [MvPolynomial.algebraMap_eq, heq]
  exact le_trans h1 (le_trans h2 (le_trans h3 h4))

private lemma eval_aeval_eq
    {σ τ R : Type*} [CommSemiring R]
    (g : σ → MvPolynomial τ R) (v : τ → R) (P : MvPolynomial σ R) :
    MvPolynomial.eval v (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun z => MvPolynomial.eval v (g z)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, MvPolynomial.eval_C]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

private lemma totalDegree_affine {p n : ℕ} [Fact p.Prime] (c₀ : ZMod p) (c : Fin n → ZMod p) :
    (MvPolynomial.C c₀ + ∑ j : Fin n, MvPolynomial.C (c j) * MvPolynomial.X j).totalDegree ≤ 1 := by
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]; omega
  · refine totalDegree_sum_le Finset.univ _ 1 fun j _ => ?_
    calc
      (MvPolynomial.C (c j) * MvPolynomial.X j).totalDegree
          ≤ (MvPolynomial.C (c j) : MvPolynomial (Fin n) (ZMod p)).totalDegree +
              (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      _ = 1 := by omega

private lemma totalDegree_linear_sub {p n : ℕ} [Fact p.Prime]
    (ψ₀ : MvPolynomial (Fin n) (ZMod p)) (hψ₀ : ψ₀.totalDegree ≤ 3)
    (ξ : Fin n → ZMod p) :
    (ψ₀ - ∑ j : Fin n, MvPolynomial.C (ξ j) * MvPolynomial.X j).totalDegree ≤ 3 := by
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le hψ₀ ?_)
  rw [MvPolynomial.totalDegree_neg]
  have h1 : (∑ j : Fin n, MvPolynomial.C (ξ j) * MvPolynomial.X j).totalDegree ≤ 1 := by
    have := totalDegree_affine (p := p) (n := n) 0 ξ
    simpa using this
  omega

private lemma eval_linear_sum {p n : ℕ} (ξ v : Fin n → ZMod p) :
    MvPolynomial.eval v (∑ j : Fin n, MvPolynomial.C (ξ j) * MvPolynomial.X j) = dotV ξ v := by
  simp [dotV, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]

private lemma stdAddChar_sum {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ZMod p) :
    (ZMod.stdAddChar (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (ZMod.stdAddChar (f i) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma stdAddChar_ne_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    (ZMod.stdAddChar a : ℂ) ≠ 1 := by
  rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one]
  exact ZMod.injective_stdAddChar.ne ha

private lemma sum_stdAddChar_submodule {p n : ℕ} [Fact p.Prime]
    (U : Submodule (ZMod p) (Fin n → ZMod p)) (v : Fin n → ZMod p) :
    (∑ ξ : U, (ZMod.stdAddChar (dotV (ξ : Fin n → ZMod p) v) : ℂ)) =
      if (∀ ξ ∈ U, dotV ξ v = 0) then (Fintype.card U : ℂ) else 0 := by
  split_ifs with h
  · have h1 : ∀ ξ : U, (ZMod.stdAddChar (dotV (ξ : Fin n → ZMod p) v) : ℂ) = 1 := by
      intro ξ
      rw [h ξ.1 ξ.2, AddChar.map_zero_eq_one]
    simp [h1]
  · push Not at h
    obtain ⟨ξ₀, hξ₀U, hne⟩ := h
    set S : ℂ := ∑ ξ : U, (ZMod.stdAddChar (dotV (ξ : Fin n → ZMod p) v) : ℂ) with hS_def
    have hshift : (ZMod.stdAddChar (dotV ξ₀ v) : ℂ) * S = S := by
      rw [hS_def, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (⟨ξ₀, hξ₀U⟩ : U)) _ _ fun ξ => ?_
      change (ZMod.stdAddChar (dotV ξ₀ v) : ℂ) *
          (ZMod.stdAddChar (dotV (ξ : Fin n → ZMod p) v) : ℂ) =
        (ZMod.stdAddChar (dotV (ξ₀ + (ξ : Fin n → ZMod p)) v) : ℂ)
      rw [dotV_add_left, AddChar.map_add_eq_mul]
    have hchar_ne : (ZMod.stdAddChar (dotV ξ₀ v) : ℂ) ≠ 1 := stdAddChar_ne_one hne
    have hzero : ((ZMod.stdAddChar (dotV ξ₀ v) : ℂ) - 1) * S = 0 := by
      calc
        ((ZMod.stdAddChar (dotV ξ₀ v) : ℂ) - 1) * S
            = (ZMod.stdAddChar (dotV ξ₀ v) : ℂ) * S - S := by ring
        _ = 0 := sub_eq_zero.mpr hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hchar_ne)

/-- Complete reduction of U4Slice from U4Cubic. -/
theorem u4_slice_of_cubic
    (hCubic :
      ∃ K : ℝ, 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ n : ℕ,
      let V := Fin n → ZMod p
      let N := (p : ℝ) ^ n
      ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      let D := fun h : Fin (3 + 1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f
      δ ^ (2 ^ (3 + 1) : ℕ) ≤
        ((((p : ℂ) ^ n) ^ (3 + 2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (3 + 1) → V, D h x).re →
      let x := Real.log (1 / δ)
      let L := Real.log p
      ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
        Real.exp (-(K * x * L * min (1 + x) L)) ≤
          ‖((p : ℂ) ^ n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ) ^ n
    ∀ (k : ℕ) (d : Fin k → ℕ),
    let W := fun i => Fin (d i) → ZMod p
    let Y := (i : Fin k) → W i
    ∀ (a : V) (L : Y →ₗ[ZMod p] V), Function.Injective L →
    ∀ (Q : MvPolynomial (Σ i, Fin (d i)) (ZMod p)), Q.totalDegree ≤ 3 →
    ∀ (g : (i : Fin k) → W i → ℂ) (u : Fin k → ℝ),
    (∀ i y, ‖g i y‖ ≤ 1) → (∀ i, 0 < u i ∧ u i ≤ 1) →
    (∀ i : Fin k,
      let D := fun h : Fin (3 + 1) → W i => (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) (g i)
      (u i) ^ (2 ^ (3 + 1) : ℕ) ≤
        ((((p : ℂ) ^ (d i)) ^ (3 + 2 : ℕ))⁻¹ * ∑ x : W i, ∑ h : Fin (3 + 1) → W i, D h x).re) →
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    (∀ y : Y,
      f (a + L y) =
        ZMod.stdAddChar (MvPolynomial.eval (fun z : Σ i, Fin (d i) => y z.1 z.2) Q) *
          ∏ i, g i (y i)) →
    let x := fun i => Real.log (1 / u i)
    let b := Real.log p
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
      Real.exp (-(((n - ∑ i, d i : ℕ) : ℝ) * b) - K * b * ∑ i, x i * min (1 + x i) b) ≤
        ‖((p : ℂ) ^ n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖ := by
  obtain ⟨K, hK_pos, hCub⟩ := hCubic
  refine ⟨K, hK_pos, ?_⟩
  intro p _ hp n V _N k d W Y a L hLinj Q hQdeg g u hg hu hU4 f _hf hslice x b
  have hp_pos_nat : 0 < p := (Fact.out : p.Prime).pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_nat
  have hp_ne_c : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos_nat.ne'
  have hblock : ∀ i : Fin k,
      ∃ ψi : MvPolynomial (Fin (d i)) (ZMod p), ψi.totalDegree ≤ 3 ∧
        Real.exp (-(K * x i * b * min (1 + x i) b)) ≤
          ‖((p : ℂ) ^ (d i))⁻¹ * ∑ yi : W i, g i yi * ZMod.stdAddChar (-(MvPolynomial.eval yi ψi))‖ := by
    intro i
    exact hCub p hp (d i) (g i) (hg i) (u i) (hu i).1 (hu i).2 (hU4 i)
  choose ψb hψb_deg hψb_corr using hblock
  let P : MvPolynomial (Σ i, Fin (d i)) (ZMod p) :=
    Q + ∑ i : Fin k, MvPolynomial.rename (Sigma.mk i) (ψb i)
  have hP_deg : P.totalDegree ≤ 3 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le hQdeg ?_)
    refine totalDegree_sum_le Finset.univ _ 3 fun i _ => ?_
    exact le_trans (MvPolynomial.totalDegree_rename_le _ _) (hψb_deg i)
  have hP_eval : ∀ y : Y,
      MvPolynomial.eval (fun z : Σ i, Fin (d i) => y z.1 z.2) P =
        MvPolynomial.eval (fun z : Σ i, Fin (d i) => y z.1 z.2) Q +
          ∑ i : Fin k, MvPolynomial.eval (y i) (ψb i) := by
    intro y
    simp only [P, map_add, map_sum, MvPolynomial.eval_rename]
    rfl
  obtain ⟨R, hRL⟩ := LinearMap.exists_leftInverse_of_injective L (LinearMap.ker_eq_bot.mpr hLinj)
  have hRL_apply : ∀ y : Y, R (L y) = y := fun y => LinearMap.congr_fun hRL y
  have hv_expand : ∀ v : V, v = ∑ j : Fin n, v j • Pi.single j (1 : ZMod p) := by
    intro v
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hRv_expand : ∀ (v : V) (z : Σ i, Fin (d i)),
      R v z.1 z.2 = ∑ j : Fin n, v j * (R (Pi.single j 1)) z.1 z.2 := by
    intro v z
    conv_lhs => rw [hv_expand v]
    rw [map_sum]
    have h1 : ∀ f' : Fin n → Y, (∑ j : Fin n, f' j) z.1 z.2 = ∑ j : Fin n, (f' j) z.1 z.2 := by
      intro f'
      rw [Finset.sum_apply, Finset.sum_apply]
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    rfl
  let aff : (Σ i, Fin (d i)) → MvPolynomial (Fin n) (ZMod p) := fun z =>
    MvPolynomial.C (-(R a z.1 z.2)) +
      ∑ j : Fin n, MvPolynomial.C ((R (Pi.single j 1)) z.1 z.2) * MvPolynomial.X j
  have haff_deg : ∀ z, (aff z).totalDegree ≤ 1 := fun z => totalDegree_affine _ _
  have haff_eval : ∀ (v : V) (z : Σ i, Fin (d i)),
      MvPolynomial.eval v (aff z) = R (v - a) z.1 z.2 := by
    intro v z
    simp only [aff, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_sub]
    change -(R a z.1 z.2) + ∑ j : Fin n, (R (Pi.single j 1)) z.1 z.2 * v j =
      R v z.1 z.2 - R a z.1 z.2
    rw [hRv_expand v z]
    have hcomm : ∑ j : Fin n, (R (Pi.single j 1)) z.1 z.2 * v j =
        ∑ j : Fin n, v j * (R (Pi.single j 1)) z.1 z.2 :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hcomm]
    ring
  let ψ0 : MvPolynomial (Fin n) (ZMod p) := MvPolynomial.aeval aff P
  have hψ0_deg : ψ0.totalDegree ≤ 3 := le_trans (totalDegree_aeval_le_of_deg_le_one aff haff_deg P) hP_deg
  have hψ0_eval : ∀ y : Y,
      MvPolynomial.eval (a + L y) ψ0 = MvPolynomial.eval (fun z : Σ i, Fin (d i) => y z.1 z.2) P := by
    intro y
    rw [eval_aeval_eq]
    exact congrArg (fun env => MvPolynomial.eval env P) (funext fun z => by
      rw [haff_eval (a + L y) z, add_sub_cancel_left, hRL_apply y])
  let h : V → ℂ := fun v => f v * (ZMod.stdAddChar (-(MvPolynomial.eval v ψ0)) : ℂ)
  have hh_slice : ∀ y : Y,
      h (a + L y) = ∏ i : Fin k, g i (y i) * (ZMod.stdAddChar (-(MvPolynomial.eval (y i) (ψb i))) : ℂ) := by
    intro y
    dsimp only [h]
    rw [hslice y, hψ0_eval y, hP_eval y, neg_add, AddChar.map_add_eq_mul]
    have hcancel :
        (ZMod.stdAddChar (MvPolynomial.eval (fun z : Σ i, Fin (d i) => y z.1 z.2) Q) : ℂ) *
          (ZMod.stdAddChar (-(MvPolynomial.eval (fun z : Σ i, Fin (d i) => y z.1 z.2) Q)) : ℂ) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hsum_char :
        (ZMod.stdAddChar (-(∑ i : Fin k, MvPolynomial.eval (y i) (ψb i))) : ℂ) =
          ∏ i : Fin k, (ZMod.stdAddChar (-(MvPolynomial.eval (y i) (ψb i))) : ℂ) := by
      rw [← Finset.sum_neg_distrib, stdAddChar_sum]
    rw [hsum_char]
    calc
      ((ZMod.stdAddChar (MvPolynomial.eval (fun z : Σ i, Fin (d i) => y z.1 z.2) Q) : ℂ) *
          ∏ i : Fin k, g i (y i)) *
        ((ZMod.stdAddChar (-(MvPolynomial.eval (fun z : Σ i, Fin (d i) => y z.1 z.2) Q)) : ℂ) *
          ∏ i : Fin k, (ZMod.stdAddChar (-(MvPolynomial.eval (y i) (ψb i))) : ℂ))
          = ((ZMod.stdAddChar (MvPolynomial.eval (fun z : Σ i, Fin (d i) => y z.1 z.2) Q) : ℂ) *
              (ZMod.stdAddChar (-(MvPolynomial.eval (fun z : Σ i, Fin (d i) => y z.1 z.2) Q)) : ℂ)) *
            ((∏ i : Fin k, g i (y i)) *
              ∏ i : Fin k, (ZMod.stdAddChar (-(MvPolynomial.eval (y i) (ψb i))) : ℂ)) := by ring
      _ = 1 * ∏ i : Fin k, (g i (y i) * (ZMod.stdAddChar (-(MvPolynomial.eval (y i) (ψb i))) : ℂ)) := by
            rw [hcancel, Finset.prod_mul_distrib]
      _ = ∏ i : Fin k, (g i (y i) * (ZMod.stdAddChar (-(MvPolynomial.eval (y i) (ψb i))) : ℂ)) := one_mul _
  have hslice_sum :
      ((p : ℂ) ^ (∑ i : Fin k, d i))⁻¹ * ∑ y : Y, h (a + L y) =
        ∏ i : Fin k, (((p : ℂ) ^ (d i))⁻¹ *
          ∑ yi : W i, g i yi * (ZMod.stdAddChar (-(MvPolynomial.eval yi (ψb i))) : ℂ)) := by
    have hprod_sum :
        ∑ y : Y, h (a + L y) =
          ∏ i : Fin k, ∑ yi : W i, g i yi * (ZMod.stdAddChar (-(MvPolynomial.eval yi (ψb i))) : ℂ) := by
      simp_rw [hh_slice]
      exact (Fintype.prod_sum (fun i yi => g i yi * (ZMod.stdAddChar (-(MvPolynomial.eval yi (ψb i))) : ℂ))).symm
    rw [hprod_sum, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have hslice_norm :
      Real.exp (-(K * b * ∑ i : Fin k, x i * min (1 + x i) b)) ≤
        ‖((p : ℂ) ^ (∑ i : Fin k, d i))⁻¹ * ∑ y : Y, h (a + L y)‖ := by
    rw [hslice_sum, norm_prod]
    have hexp_prod :
        Real.exp (-(K * b * ∑ i : Fin k, x i * min (1 + x i) b)) =
          ∏ i : Fin k, Real.exp (-(K * x i * b * min (1 + x i) b)) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hexp_prod]
    have hprod_le : ∀ (s : Finset (Fin k)),
        ∏ i ∈ s, Real.exp (-(K * x i * b * min (1 + x i) b)) ≤
          ∏ i ∈ s, ‖((p : ℂ) ^ (d i))⁻¹ * ∑ yi : W i, g i yi * (ZMod.stdAddChar (-(MvPolynomial.eval yi (ψb i))) : ℂ)‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i t hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (hψb_corr i) ih
          (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le) (norm_nonneg _)
    exact hprod_le Finset.univ
  let eY : (Σ i, Fin (d i)) → Y := fun z i j =>
    if hij : i = z.1 then (if (hij ▸ j) = z.2 then (1 : ZMod p) else 0) else 0
  have heY_apply : ∀ (z : Σ i, Fin (d i)) (i : Fin k) (j : Fin (d i)),
      eY z i j = if z = ⟨i, j⟩ then 1 else 0 := by
    intro z i j
    cases z with
    | mk zi zj =>
      dsimp only [eY]
      by_cases hij : i = zi
      · subst hij
        simp only [dite_true]
        by_cases hjj : j = zj
        · subst hjj; simp
        · have hne : (⟨i, zj⟩ : Σ i', Fin (d i')) ≠ ⟨i, j⟩ := fun h => hjj (eq_of_heq (Sigma.mk.inj h).2).symm
          simp [hjj, hne]
      · have hne : (⟨zi, zj⟩ : Σ i', Fin (d i')) ≠ ⟨i, j⟩ := fun h => hij (Sigma.mk.inj h).1.symm
        simp [hij, hne]
  have heY_expand : ∀ y : Y, y = ∑ z : Σ i, Fin (d i), (y z.1 z.2) • eY z := by
    intro y
    ext i j
    have hsum_app : (∑ z : Σ i', Fin (d i'), (y z.1 z.2) • eY z) i j =
        ∑ z : Σ i', Fin (d i'), (y z.1 z.2) * eY z i j := by
      rw [Finset.sum_apply, Finset.sum_apply]
      rfl
    rw [hsum_app]
    rw [Finset.sum_eq_single (⟨i, j⟩ : Σ i', Fin (d i'))]
    · rw [heY_apply, if_pos rfl, mul_one]
    · intro z _ hne
      rw [heY_apply, if_neg hne, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let Ldual : V →ₗ[ZMod p] Y :=
    { toFun := fun ξ i j => dotV ξ (L (eY ⟨i, j⟩))
      map_add' := fun ξ₁ ξ₂ => by ext i j; exact dotV_add_left ξ₁ ξ₂ _
      map_smul' := fun c ξ => by ext i j; exact dotV_smul_left c ξ _ }
  let Rdual : Y →ₗ[ZMod p] V :=
    { toFun := fun w j => ∑ z : Σ i, Fin (d i), w z.1 z.2 * (R (Pi.single j 1)) z.1 z.2
      map_add' := fun w₁ w₂ => by
        ext j
        change (∑ z : Σ i, Fin (d i), (w₁ z.1 z.2 + w₂ z.1 z.2) * (R (Pi.single j 1)) z.1 z.2) =
          (∑ z : Σ i, Fin (d i), w₁ z.1 z.2 * (R (Pi.single j 1)) z.1 z.2) +
          (∑ z : Σ i, Fin (d i), w₂ z.1 z.2 * (R (Pi.single j 1)) z.1 z.2)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => add_mul _ _ _
      map_smul' := fun c w => by
        ext j
        change (∑ z : Σ i, Fin (d i), (c * w z.1 z.2) * (R (Pi.single j 1)) z.1 z.2) =
          c * ∑ z : Σ i, Fin (d i), w z.1 z.2 * (R (Pi.single j 1)) z.1 z.2
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => mul_assoc _ _ _ }
  have hRdual_dot : ∀ (w : Y) (v : V),
      dotV (Rdual w) v = ∑ z : Σ i, Fin (d i), w z.1 z.2 * (R v) z.1 z.2 := by
    intro w v
    simp only [dotV, Rdual, LinearMap.coe_mk, AddHom.coe_mk, hRv_expand v, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hLdual_Rdual : ∀ w : Y, Ldual (Rdual w) = w := by
    intro w
    ext i j
    change dotV (Rdual w) (L (eY ⟨i, j⟩)) = w i j
    rw [hRdual_dot, hRL_apply]
    rw [Finset.sum_eq_single (⟨i, j⟩ : Σ i', Fin (d i'))]
    · rw [heY_apply, if_pos rfl, mul_one]
    · intro z _ hne
      rw [heY_apply]
      have hne' : (⟨i, j⟩ : Σ i', Fin (d i')) ≠ ⟨z.1, z.2⟩ := fun h => hne (by cases z; exact h.symm)
      rw [if_neg hne', mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hLdual_surj : Function.Surjective Ldual := fun w => ⟨Rdual w, hLdual_Rdual w⟩
  let Uperp : Submodule (ZMod p) V := LinearMap.ker Ldual
  have hUperp_mem : ∀ ξ : V, ξ ∈ Uperp ↔ ∀ y : Y, dotV ξ (L y) = 0 := by
    intro ξ
    constructor
    · intro hξ y
      rw [heY_expand y, map_sum]
      have hsum_v : ∀ f' : (Σ i, Fin (d i)) → V, ∀ j : Fin n,
          (∑ z, f' z) j = ∑ z, f' z j := fun f' j => Finset.sum_apply j _ _
      simp only [dotV, hsum_v, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun z _ => ?_
      have hz : dotV ξ (L (eY z)) = 0 := by
        have h0 := LinearMap.mem_ker.mp hξ
        have h1 : (Ldual ξ) z.1 z.2 = (0 : Y) z.1 z.2 := congr_fun (congr_fun h0 z.1) z.2
        exact h1
      calc
        ∑ j : Fin n, ξ j * (L ((y z.1 z.2) • eY z)) j
            = ∑ j : Fin n, y z.1 z.2 * (ξ j * (L (eY z)) j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [map_smul]
                change ξ j * (y z.1 z.2 * (L (eY z)) j) = y z.1 z.2 * (ξ j * (L (eY z)) j)
                ring
        _ = y z.1 z.2 * dotV ξ (L (eY z)) := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hz, mul_zero]
    · intro hξ
      rw [LinearMap.mem_ker]
      ext i j
      exact hξ (eY ⟨i, j⟩)
  have hrange_iff : ∀ v : V, (∃ y : Y, L y = v) ↔ (∀ ξ ∈ Uperp, dotV ξ v = 0) := by
    intro v
    constructor
    · rintro ⟨y, rfl⟩ ξ hξ
      exact (hUperp_mem ξ).mp hξ y
    · intro hv
      by_contra hnot
      set w : V := v - L (R v) with hw_def
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hnot
        refine ⟨R v, ?_⟩
        exact (sub_eq_zero.mp hw0).symm
      have hRw : R w = 0 := by
        rw [hw_def, map_sub, hRL_apply, sub_self]
      have hexj : ∃ j₀ : Fin n, w j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hw_ne (funext hall)
      obtain ⟨j₀, hj₀⟩ := hexj
      let α : Y := fun i m => (L (eY ⟨i, m⟩)) j₀
      let ξ : V := Pi.single j₀ (1 : ZMod p) - Rdual α
      have hξU : ξ ∈ Uperp := by
        rw [LinearMap.mem_ker]
        ext i m
        change dotV (Pi.single j₀ (1 : ZMod p) - Rdual α) (L (eY ⟨i, m⟩)) = 0
        rw [dotV_sub_left, dotV_single_left]
        have h2 : dotV (Rdual α) (L (eY ⟨i, m⟩)) = α i m := by
          have := congr_fun (congr_fun (hLdual_Rdual α) i) m
          simpa [Ldual] using this
        rw [h2]
        exact sub_self _
      have hdot_w : dotV ξ w = 0 := by
        rw [hw_def, dotV_sub_right, hv ξ hξU, (hUperp_mem ξ).mp hξU (R v), sub_self]
      have hdot_w2 : dotV ξ w = w j₀ := by
        dsimp only [ξ]
        rw [dotV_sub_left, dotV_single_left, hRdual_dot, hRw]
        have hzero_sum : (∑ z : Σ i, Fin (d i), α z.1 z.2 * (0 : Y) z.1 z.2) = 0 :=
          Finset.sum_eq_zero fun z _ => mul_zero _
        rw [hzero_sum, sub_zero]
      rw [hdot_w2] at hdot_w
      exact hj₀ hdot_w
  have hcard_Y : Fintype.card Y = p ^ (∑ i : Fin k, d i) := by
    dsimp only [Y, W]
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [Finset.prod_pow_eq_pow_sum]
  have hfinrank_V : Module.finrank (ZMod p) V = n := by simp [V]
  have hfinrank_Y : Module.finrank (ZMod p) Y = ∑ i : Fin k, d i := by
    have h1 : Fintype.card Y = (Fintype.card (ZMod p)) ^ Module.finrank (ZMod p) Y :=
      Module.card_eq_pow_finrank (K := ZMod p) (V := Y)
    rw [hcard_Y, ZMod.card] at h1
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h1).symm
  have hrank_null : Module.finrank (ZMod p) (LinearMap.range Ldual) + Module.finrank (ZMod p) Uperp = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Ldual
    rw [hfinrank_V] at h1
    exact h1
  have hrange_top : LinearMap.range Ldual = ⊤ := LinearMap.range_eq_top.mpr hLdual_surj
  have hfinrank_range : Module.finrank (ZMod p) (LinearMap.range Ldual) = ∑ i : Fin k, d i := by
    rw [hrange_top, finrank_top, hfinrank_Y]
  have hd_le_n : ∑ i : Fin k, d i ≤ n := by omega
  have hfinrank_Uperp : Module.finrank (ZMod p) Uperp = n - ∑ i : Fin k, d i := by omega
  have hcard_Uperp : Fintype.card Uperp = p ^ (n - ∑ i : Fin k, d i) := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := Uperp), ZMod.card, hfinrank_Uperp]
  have hexpand :
      ((p : ℂ) ^ (∑ i : Fin k, d i))⁻¹ * ∑ y : Y, h (a + L y) =
        ∑ ξ : Uperp, (ZMod.stdAddChar (-(dotV (ξ : V) a)) : ℂ) *
          (((p : ℂ) ^ n)⁻¹ * ∑ v : V, h v * (ZMod.stdAddChar (dotV (ξ : V) v) : ℂ)) := by
    have hinner :
        ∑ ξ : Uperp, (ZMod.stdAddChar (-(dotV (ξ : V) a)) : ℂ) *
          (∑ v : V, h v * (ZMod.stdAddChar (dotV (ξ : V) v) : ℂ)) =
        (Fintype.card Uperp : ℂ) * ∑ y : Y, h (a + L y) := by
      calc
        ∑ ξ : Uperp, (ZMod.stdAddChar (-(dotV (ξ : V) a)) : ℂ) *
            (∑ v : V, h v * (ZMod.stdAddChar (dotV (ξ : V) v) : ℂ))
            = ∑ ξ : Uperp, ∑ v : V, h v * (ZMod.stdAddChar (dotV (ξ : V) (v - a)) : ℂ) := by
                refine Finset.sum_congr rfl fun ξ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [dotV_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul]
                ring
        _ = ∑ v : V, h v * ∑ ξ : Uperp, (ZMod.stdAddChar (dotV (ξ : V) (v - a)) : ℂ) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ v : V, h v * (if (∃ y : Y, L y = v - a) then (Fintype.card Uperp : ℂ) else 0) := by
                refine Finset.sum_congr rfl fun v _ => ?_
                rw [sum_stdAddChar_submodule]
                congr 1
                by_cases hcond : ∃ y : Y, L y = v - a
                · rw [if_pos ((hrange_iff (v - a)).mp hcond), if_pos hcond]
                · rw [if_neg (fun h' => hcond ((hrange_iff (v - a)).mpr h')), if_neg hcond]
        _ = (Fintype.card Uperp : ℂ) * ∑ v ∈ Finset.univ.filter (fun v : V => ∃ y : Y, L y = v - a), h v := by
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun v _ => ?_
                split_ifs <;> ring
        _ = (Fintype.card Uperp : ℂ) * ∑ y : Y, h (a + L y) := by
                congr 1
                symm
                refine Finset.sum_nbij (fun y : Y => a + L y) ?_ ?_ ?_ ?_
                · intro y _
                  rw [Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, ⟨y, by abel⟩⟩
                · intro y₁ _ y₂ _ heq
                  exact hLinj (add_left_cancel heq)
                · intro v hv
                  rw [Finset.mem_coe, Finset.mem_filter] at hv
                  obtain ⟨y, hy⟩ := hv.2
                  refine ⟨y, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
                  dsimp only
                  rw [hy]
                  abel
                · intro y _; rfl
    have hpow_split : (p : ℂ) ^ n = (Fintype.card Uperp : ℂ) * (p : ℂ) ^ (∑ i : Fin k, d i) := by
      rw [hcard_Uperp, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hd_le_n]
    have hUperp_ne : (Fintype.card Uperp : ℂ) ≠ 0 := by
      rw [hcard_Uperp, Nat.cast_pow]
      exact pow_ne_zero _ hp_ne_c
    symm
    calc
      ∑ ξ : Uperp, (ZMod.stdAddChar (-(dotV (ξ : V) a)) : ℂ) *
          (((p : ℂ) ^ n)⁻¹ * ∑ v : V, h v * (ZMod.stdAddChar (dotV (ξ : V) v) : ℂ))
          = ((p : ℂ) ^ n)⁻¹ *
              ∑ ξ : Uperp, (ZMod.stdAddChar (-(dotV (ξ : V) a)) : ℂ) *
                (∑ v : V, h v * (ZMod.stdAddChar (dotV (ξ : V) v) : ℂ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ξ _ => by ring
      _ = ((p : ℂ) ^ n)⁻¹ * ((Fintype.card Uperp : ℂ) * ∑ y : Y, h (a + L y)) := by rw [hinner]
      _ = ((p : ℂ) ^ (∑ i : Fin k, d i))⁻¹ * ∑ y : Y, h (a + L y) := by
            rw [hpow_split, mul_inv]
            field_simp [hUperp_ne, pow_ne_zero _ hp_ne_c]
  have havg_bound :
      ‖((p : ℂ) ^ (∑ i : Fin k, d i))⁻¹ * ∑ y : Y, h (a + L y)‖ ≤
        ∑ ξ : Uperp, ‖((p : ℂ) ^ n)⁻¹ * ∑ v : V, h v * (ZMod.stdAddChar (dotV (ξ : V) v) : ℂ)‖ := by
    rw [hexpand]
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun ξ _ => ?_
    rw [norm_mul]
    have hch1 : ‖(ZMod.stdAddChar (-(dotV (ξ : V) a)) : ℂ)‖ = 1 := by
      simp [ZMod.stdAddChar_apply]
    rw [hch1, one_mul]
  have hex_ξ : ∃ ξ : Uperp,
      (Fintype.card Uperp : ℝ)⁻¹ * ‖((p : ℂ) ^ (∑ i : Fin k, d i))⁻¹ * ∑ y : Y, h (a + L y)‖ ≤
        ‖((p : ℂ) ^ n)⁻¹ * ∑ v : V, h v * (ZMod.stdAddChar (dotV (ξ : V) v) : ℂ)‖ := by
    have hcard_pos : (0 : ℝ) < (Fintype.card Uperp : ℝ) := by
      rw [hcard_Uperp]; positivity
    by_contra hall
    push Not at hall
    have hlt :
        ∑ ξ : Uperp, ‖((p : ℂ) ^ n)⁻¹ * ∑ v : V, h v * (ZMod.stdAddChar (dotV (ξ : V) v) : ℂ)‖ <
          ∑ _ξ : Uperp, (Fintype.card Uperp : ℝ)⁻¹ *
            ‖((p : ℂ) ^ (∑ i : Fin k, d i))⁻¹ * ∑ y : Y, h (a + L y)‖ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ξ _ => hall ξ
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hlt
    linarith
  obtain ⟨ξ, hξ_corr⟩ := hex_ξ
  let ψ : MvPolynomial (Fin n) (ZMod p) :=
    ψ0 - ∑ j : Fin n, MvPolynomial.C ((ξ : V) j) * MvPolynomial.X j
  refine ⟨ψ, totalDegree_linear_sub ψ0 hψ0_deg (ξ : V), ?_⟩
  have hsum_eq :
      ∑ v : V, h v * (ZMod.stdAddChar (dotV (ξ : V) v) : ℂ) =
        ∑ v : V, f v * (ZMod.stdAddChar (-(MvPolynomial.eval v ψ)) : ℂ) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [h, ψ]
    rw [map_sub, eval_linear_sum, neg_sub, sub_eq_add_neg, add_comm, AddChar.map_add_eq_mul]
    ring
  rw [← hsum_eq]
  refine le_trans ?_ hξ_corr
  have hcard_inv :
      (Fintype.card Uperp : ℝ)⁻¹ = Real.exp (-(((n - ∑ i : Fin k, d i : ℕ) : ℝ) * b)) := by
    rw [hcard_Uperp, Nat.cast_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp_pos]
  rw [hcard_inv, sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hslice_norm (Real.exp_pos _).le

end

end Conjectures.BenGreen.U4Slice.Core

theorem Conjectures.BenGreen.U4Slice : (by
  classical
  exact
    ∃ K : ℝ, 0 < K ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ (k : ℕ) (d : Fin k → ℕ),
    let W := fun i => Fin (d i) → ZMod p
    let Y := (i : Fin k) → W i
    ∀ (a : V) (L : Y →ₗ[ZMod p] V), Function.Injective L →
    ∀ (Q : MvPolynomial (Σ i, Fin (d i)) (ZMod p)), Q.totalDegree ≤ 3 →
    ∀ (g : (i : Fin k) → W i → ℂ) (u : Fin k → ℝ),
    (∀ i y, ‖g i y‖ ≤ 1) → (∀ i, 0 < u i ∧ u i ≤ 1) →
    (∀ i : Fin k,
    let D := fun h : Fin (3+1) → W i => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) (g i)
    (u i)^(2^(3+1) : ℕ) ≤ ((((p : ℂ)^(d i))^(3+2 : ℕ))⁻¹ * ∑ x : W i, ∑ h : Fin (3+1) → W i, D h x).re) →
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    (∀ y : Y, f (a + L y) = ZMod.stdAddChar (MvPolynomial.eval (fun z : Σ i, Fin (d i) => y z.1 z.2) Q) * ∏ i, g i (y i)) →
    let x := fun i => Real.log (1 / u i)
    let b := Real.log p
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
    Real.exp (-(((n - ∑ i, d i : ℕ) : ℝ) * b) - K * b * ∑ i, x i * min (1 + x i) b) ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) := by
  classical
  exact Conjectures.BenGreen.U4Slice.Core.u4_slice_of_cubic Conjectures.BenGreen.U4Cubic
