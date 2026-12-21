import Conjectures.TwinPrimes.F3bgcPureOneDimExpChowlaAllF3k.Liouville

/-
SPDX-License-Identifier: Apache-2.0
Uniform two-point estimates over a finite field of characteristic three.
The preceding files give the spectral and short-sum estimates, followed by
content removal and the square-divisor transfer. Here we specialize to the
four allowed pairs of weights and the given coefficient character.
-/

namespace PureThree
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

def mobValue (P : Polynomial K) : ℤ :=
  if P = 0 then 0 else if Squarefree P then (-1)^(normalizedFactors P).card else 0

def liouvilleValue (P : Polynomial K) : ℤ :=
  if P = 0 then 0 else (-1)^(normalizedFactors P).card

def integerValue (b : Bool) (P : Polynomial K) : ℤ :=
  if b then liouvilleValue P else mobValue P

def realValue (b : Bool) (P : Polynomial K) : ℝ :=
  if b then
    if ¬P.Monic then 0 else if (normalizedFactors P).card % 2 = 0 then 1 else -1
  else
    if ¬P.Monic then 0 else if ¬Squarefree P then 0
    else if (normalizedFactors P).card % 2 = 0 then 1 else -1

omit [Fintype K] [CharP K 3] in
theorem weight_eq (b : Bool) {P : Polynomial K} (h : P.Monic) :
    (realValue b P : ℂ) = (integerValue b P : ℂ) := by
  cases b <;> by_cases hs : Squarefree P <;>
    simp [realValue,integerValue,liouvilleValue,mobValue,h,h.ne_zero,hs,
      neg_one_pow_eq_ite,Nat.even_iff,apply_ite] <;> split <;> (intro; omega)

omit [Fintype K] [CharP K 3] in
theorem mob_spec : Chowla06.Mob (mobValue (K := K)) := by
  intro P
  exact ⟨fun h => by rw [mobValue,ite_eq_left h],
    fun hn => ⟨fun hs => by rw [mobValue,ite_eq_right hn,ite_eq_left hs],
      fun hs => by rw [mobValue,ite_eq_right hn,ite_eq_right hs]⟩⟩

omit [Fintype K] [CharP K 3] in
theorem liouville_spec (P : Polynomial K) :
    (P = 0 → liouvilleValue P = 0) ∧
    (P ≠ 0 → liouvilleValue P = (-1 : ℤ)^(normalizedFactors P).card) :=
  ⟨fun h => ite_eq_left h,fun h => ite_eq_right h⟩

def Decay (f g : Polynomial K → ℤ) : Prop :=
  ∃ κ δ B : ℝ, 0 < κ ∧ 0 < δ ∧ 0 < B ∧
  ∀ m : ℕ, 1 ≤ m → ∀ a b c d : Polynomial K,
    a ≠ 0 → c ≠ 0 → a*d-c*b ≠ 0 →
    (a.natDegree : ℝ) ≤ κ*m → (c.natDegree : ℝ) ≤ κ*m →
    (∀ Y ∈ Square.monicDeg m, (a*Y+b).Monic ∧ (a*Y+b).natDegree = m+a.natDegree) →
    (∀ Y ∈ Square.monicDeg m, (c*Y+d).Monic ∧ (c*Y+d).natDegree = m+c.natDegree) →
    ∀ ψ : Polynomial K → ℂ, Chowla06.Twist ψ →
    ‖((Fintype.card K : ℂ)^m)⁻¹ *
      ∑ Y ∈ Square.monicDeg m, ψ (Y-X^m) * (f (a*Y+b) : ℂ) * (g (c*Y+d) : ℂ)‖ ≤
      B * (Fintype.card K : ℝ)^(-(δ*(m:ℝ)))

omit [CharP K 3] in
theorem Decay.swap {f g : Polynomial K → ℤ} (h : Decay f g) : Decay g f := by
  obtain ⟨κ,δ,B,hκ,hδ,hB,H⟩ := h
  refine ⟨κ,δ,B,hκ,hδ,hB,?_⟩
  intro m hm a b c d ha hc hw he hi h₁ h₂ ψ hψ
  have hw' : c*b-a*d ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hw
  refine le_trans (le_of_eq ?_) (H m hm c d a b hc ha hw' hi he h₂ h₁ ψ hψ)
  apply congrArg norm
  apply congrArg (((Fintype.card K : ℂ)^m)⁻¹ * ·)
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem decay (b₀ b₁ : Bool) :
    Decay (integerValue (K := K) b₀) (integerValue b₁) := by
  have hμ : Decay (mobValue (K := K)) mobValue := by
    obtain ⟨κ,δ,B,hκ,hδ,hB,H⟩ := Chowla06.uniform_decay (𝕂 := K)
    refine ⟨κ,δ,B,hκ,hδ,hB,?_⟩
    intro m hm a b c d ha hc hw he hi h₁ h₂ ψ hψ
    exact H m hm (Square.monicDeg m) (fun _ => Square.mem_monicDeg) mobValue mob_spec
      a b c d ha hc hw he hi h₁ h₂ ψ hψ.1 hψ.2.1 hψ.2.2
  obtain ⟨κ,δ,B,hκ,hδ,hB,H⟩ := Square.conjunct3_of_smallSlope (𝕂 := K)
    (Chowla06.uniform_decay (𝕂 := K))
  have hmixed : Decay (mobValue (K := K)) liouvilleValue := by
    refine ⟨κ,δ,B,hκ,hδ,hB,?_⟩
    intro m hm a b c d ha hc hw he hi h₁ h₂ ψ hψ
    exact (H m hm (Square.monicDeg m) (fun _ => Square.mem_monicDeg) mobValue liouvilleValue
      mob_spec liouville_spec a b c d ha hc hw he hi h₁ h₂ ψ hψ.1 hψ.2.1 hψ.2.2).2
  have hboth : Decay (liouvilleValue (K := K)) liouvilleValue := by
    refine ⟨κ,δ,B,hκ,hδ,hB,?_⟩
    intro m hm a b c d ha hc hw he hi h₁ h₂ ψ hψ
    exact (H m hm (Square.monicDeg m) (fun _ => Square.mem_monicDeg) mobValue liouvilleValue
      mob_spec liouville_spec a b c d ha hc hw he hi h₁ h₂ ψ hψ.1 hψ.2.1 hψ.2.2).1
  cases b₀ <;> cases b₁
  · exact hμ
  · exact hmixed
  · exact hmixed.swap
  · exact hboth

def tracePhase (tr : K →+ ZMod 3) {m : ℕ} (v : Fin m → K) (P : Polynomial K) : ℂ :=
  ZMod.stdAddChar (tr (∑ j : Fin m, v j * P.coeff j.1))

omit [Fintype K] [DecidableEq K] [CharP K 3] in
theorem tracePhase_twist (tr : K →+ ZMod 3) {m : ℕ} (v : Fin m → K) :
    Chowla06.Twist (tracePhase tr v) := by
  refine ⟨by simp [tracePhase],?_,fun _ => AddChar.norm_apply _ _⟩
  intro P Q
  simp only [tracePhase,coeff_add,mul_add,sum_add_distrib,map_add,AddChar.map_add_eq_mul]

omit [Fintype K] [DecidableEq K] [CharP K 3] in
theorem tracePhase_eq (tr : K →+ ZMod 3) {m : ℕ} (v : Fin m → K) (P : Polynomial K) :
    tracePhase tr v P =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((tr (∑ j : Fin m, v j * P.coeff j.1)).val : ℂ) / 3) := by
  rw [tracePhase,ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  push_cast
  congr 1

end
end PureThree

theorem Conjectures.TwinPrimes.F3bgcPureOneDimExpChowlaAllF3k : (by
  classical
  exact (
  let monicOf : ∀ (K : Type) [Field K] (d : ℕ), (Fin d → K) → Polynomial K :=
    fun _ _ d c => Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let polyVec : ∀ (K : Type) [Field K] (d : ℕ), (Fin d → K) → Polynomial K :=
    fun _ _ d c => ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (monicOf K d) Finset.univ;
  let vecFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (polyVec K d) Finset.univ;
  let primeFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.filter (Polynomial K) (fun P => Irreducible P) (Classical.decPred _) (monicFinset K d);
  let isHayesChar : ∀ (K : Type) [Field K], Polynomial K → ℕ → (Polynomial K → ℂ) → Prop :=
    fun K _ D l chi => chi 1 = 1 ∧
      (∀ A B : Polynomial K, A.Monic → B.Monic → chi (A * B) = chi A * chi B) ∧
      (∀ A : Polynomial K, A.Monic → ¬IsCoprime A D → chi A = 0) ∧
      (∀ A : Polynomial K, A.Monic → IsCoprime A D → ‖chi A‖ = 1) ∧
      (∀ A B : Polynomial K, A.Monic → B.Monic → D ∣ (A - B) →
        (∀ i : ℕ, i ≤ l → A.reverse.coeff i = B.reverse.coeff i) → chi A = chi B);
  let fMu : ∀ (K : Type) [Field K] [DecidableEq K], Polynomial K → ℝ := fun _ _ _ F =>
    if ¬F.Monic then 0 else if ¬Squarefree F then 0
    else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let fLam : ∀ (K : Type) [Field K] [DecidableEq K], Polynomial K → ℝ := fun _ _ _ F =>
    if ¬F.Monic then 0 else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (tr : K →+ ZMod 3) (b₀ b₁ : Bool),
    ringChar K = 3 → (∃ x : K, tr x ≠ 0) →
    let q : ℕ := Fintype.card K;
    let f₀ : Polynomial K → ℝ := fun F => if b₀ then fLam K F else fMu K F;
    let f₁ : Polynomial K → ℝ := fun F => if b₁ then fLam K F else fMu K F;
    ∃ (κ_q c_q C_q : ℝ) (m₀ : ℕ), 0 < κ_q ∧ 0 < c_q ∧ 0 < C_q ∧
      ∀ (m : ℕ) (lam₀ lam₁ : K) (L₀ L₁ a₀ a₁ : Polynomial K) (ψ₀ : Fin m → K),
        m₀ ≤ m → lam₀ ≠ 0 → lam₁ ≠ 0 → L₀.Monic → L₁.Monic →
        ((L₀.natDegree + L₁.natDegree : ℕ) : ℝ) ≤ κ_q * (m : ℝ) →
        (∀ Y ∈ monicFinset K m, (Polynomial.C lam₀ * L₀ * Y + a₀).Monic ∧ (Polynomial.C lam₀ * L₀ * Y + a₀).natDegree = m + L₀.natDegree ∧
                               (Polynomial.C lam₁ * L₁ * Y + a₁).Monic ∧ (Polynomial.C lam₁ * L₁ * Y + a₁).natDegree = m + L₁.natDegree) →
        Polynomial.C lam₀ * L₀ * a₁ ≠ Polynomial.C lam₁ * L₁ * a₀ →
        ‖∑ Y ∈ monicFinset K m,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((tr (∑ j : Fin m, ψ₀ j * (Y - Polynomial.X ^ m).coeff j.1)).val : ℕ) : ℂ) / 3) *
            ((f₀ (Polynomial.C lam₀ * L₀ * Y + a₀) * f₁ (Polynomial.C lam₁ * L₁ * Y + a₁) : ℝ) : ℂ)‖
          ≤ C_q * (q : ℝ) ^ ((1 - c_q) * (m : ℝ)))
)) := by
  classical
  dsimp only
  intro K _ _ _ tr b₀ b₁ hK _
  let _ : CharP K 3 := ringChar.of_eq hK
  obtain ⟨κ,δ,B,hκ,hδ,hB,H⟩ := PureThree.decay (K := K) b₀ b₁
  refine ⟨κ,δ,B,1,hκ,hδ,hB,?_⟩
  intro m s t L M a b v hm hs ht hL hM hdeg hrow hdet
  have hset : @Finset.image (Fin m → K) (Polynomial K) (Classical.decEq _)
      (fun c => Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ i.val)
      Finset.univ = PureThree.Square.monicDeg m := by
    ext Y
    simp only [Finset.mem_image,PureThree.Square.monicDeg,PureThree.Square.polyOfVec]
  rw [hset] at hrow ⊢
  let A := Polynomial.C s * L
  let D := Polynomial.C t * M
  have hA : A ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hs) hL.ne_zero
  have hD : D ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr ht) hM.ne_zero
  have e₀ : A.natDegree = L.natDegree := Polynomial.natDegree_C_mul hs
  have e₁ : D.natDegree = M.natDegree := Polynomial.natDegree_C_mul ht
  have h₀ : (A.natDegree : ℝ) ≤ κ*m := by
    rw [e₀]
    exact le_trans (Nat.cast_le.mpr (Nat.le_add_right _ _)) hdeg
  have h₁ : (D.natDegree : ℝ) ≤ κ*m := by
    rw [e₁]
    exact le_trans (Nat.cast_le.mpr (Nat.le_add_left _ _)) hdeg
  have hl (Y : Polynomial K) (hy : Y ∈ PureThree.Square.monicDeg m) :
      (A*Y+a).Monic ∧ (A*Y+a).natDegree = m+A.natDegree := by
    rw [e₀]
    exact ⟨(hrow Y hy).1,(hrow Y hy).2.1⟩
  have hr (Y : Polynomial K) (hy : Y ∈ PureThree.Square.monicDeg m) :
      (D*Y+b).Monic ∧ (D*Y+b).natDegree = m+D.natDegree := by
    rw [e₁]
    exact (hrow Y hy).2.2
  have h := H m hm A a D b hA hD (sub_ne_zero.mpr hdet) h₀ h₁ hl hr
    (PureThree.tracePhase tr v) (PureThree.tracePhase_twist tr v)
  rw [PureThree.Chowla06.normalized_iff,PureThree.Chowla06.scale] at h
  rw [sub_mul,one_mul]
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  refine Finset.sum_congr rfl fun Y hy => ?_
  change _ * ((PureThree.realValue b₀ (A*Y+a) * PureThree.realValue b₁ (D*Y+b) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul,PureThree.weight_eq _ (hl Y hy).1,PureThree.weight_eq _ (hr Y hy).1,
    PureThree.tracePhase_eq]
  exact (mul_assoc _ _ _).symm
