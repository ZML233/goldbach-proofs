import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part01Matrix
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part12Gains
-- SPDX-License-Identifier: Apache-2.0

-- Goals
namespace ShiftFactor

def MainGoal : Prop := by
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
  (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (c_bnd ε : ℝ) (isLam : Bool),
    3 ≤ ringChar K → 0 < c_bnd → c_bnd < (1 : ℝ) / 4 → 0 < ε →
    let q : ℕ := Fintype.card K;
    let f : Polynomial K → ℝ := fun F => if isLam then fLam K F else fMu K F;
    ∃ C₀ > (0 : ℝ), ∃ n₀ : ℕ, ∀ (n a : ℕ) (lam₀ : K) (h : Polynomial K),
      n₀ ≤ n → c_bnd * (n : ℝ) ≤ (a : ℝ) → (a : ℝ) ≤ ((1 : ℝ) / 2 - c_bnd) * (n : ℝ) → lam₀ ≠ 0 →
      ((lam₀ = 1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨ (lam₀ ≠ 1 ∧ h.natDegree ≤ n ∧ h.coeff n = 1 - lam₀)) →
      let b := n - a;
      (∀ (u : Polynomial K → ℂ) (v : Polynomial K → ℂ),
        ‖∑ A₁ ∈ monicFinset K a, ∑ B₁ ∈ monicFinset K b, star (u A₁) * (f (Polynomial.C lam₀ * (A₁ * B₁) + h) : ℂ) * v B₁‖
          ≤ C₀ * (q : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) *
            Real.sqrt (∑ A₁ ∈ monicFinset K a, ‖u A₁‖ ^ 2) * Real.sqrt (∑ B₁ ∈ monicFinset K b, ‖v B₁‖ ^ 2)) ∧
      ((∑ A₁ ∈ monicFinset K a, ∑ A₂ ∈ (@Finset.filter (Polynomial K) (fun A₂ => A₂ ≠ A₁) (Classical.decPred _) (monicFinset K a)),
          (∑ B₁ ∈ monicFinset K b, f (Polynomial.C lam₀ * (A₁ * B₁) + h) * f (Polynomial.C lam₀ * (A₂ * B₁) + h)) ^ 2)
        ≤ C₀ * (q : ℝ) ^ (2 * n) * (n : ℝ) ^ (-2 + ε)))
)

def SplitGoal : Prop := by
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
  (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (c_bnd ε A : ℝ) (isLam : Bool),
    3 ≤ ringChar K → 0 < c_bnd → c_bnd < (1 : ℝ) / 4 → 0 < ε → 1 ≤ A →
    let q : ℕ := Fintype.card K;
    let f : Polynomial K → ℝ := fun F => if isLam then fLam K F else fMu K F;
    ∃ (C_K C_hit C_low : ℝ) (n₀ : ℕ), 0 < C_K ∧ 0 < C_hit ∧ 0 < C_low ∧
      ∀ (n a : ℕ) (lam₀ : K) (h : Polynomial K),
        n₀ ≤ n → c_bnd * (n : ℝ) ≤ (a : ℝ) → (a : ℝ) ≤ ((1 : ℝ) / 2 - c_bnd) * (n : ℝ) → lam₀ ≠ 0 →
        ((lam₀ = 1 ∧ h ≠ 0 ∧ h.natDegree < n) ∨ (lam₀ ≠ 1 ∧ h.natDegree ≤ n ∧ h.coeff n = 1 - lam₀)) →
        let b := n - a;
        ∃ (hitPred : Polynomial K → Polynomial K → Prop),
          (∀ (u : Polynomial K → ℂ) (v : Polynomial K → ℂ),
            ‖∑ A₁ ∈ monicFinset K a, ∑ B₁ ∈ monicFinset K b,
              if hitPred A₁ B₁ then star (u A₁) * (f (Polynomial.C lam₀ * (A₁ * B₁) + h) : ℂ) * v B₁ else 0‖
            ≤ C_hit * (q : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-A) *
              Real.sqrt (∑ A₁ ∈ monicFinset K a, ‖u A₁‖ ^ 2) * Real.sqrt (∑ B₁ ∈ monicFinset K b, ‖v B₁‖ ^ 2)) ∧
          (∀ (u : Polynomial K → ℂ) (v : Polynomial K → ℂ),
            ‖∑ A₁ ∈ monicFinset K a, ∑ B₁ ∈ monicFinset K b,
              if ¬hitPred A₁ B₁ then star (u A₁) * (f (Polynomial.C lam₀ * (A₁ * B₁) + h) : ℂ) * v B₁ else 0‖
            ≤ C_low * (q : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2 + ε) *
              Real.sqrt (∑ A₁ ∈ monicFinset K a, ‖u A₁‖ ^ 2) * Real.sqrt (∑ B₁ ∈ monicFinset K b, ‖v B₁‖ ^ 2)) ∧
          (∑ A₁ ∈ monicFinset K a, ∑ A₂ ∈ monicFinset K a,
            |∑ B₁ ∈ monicFinset K b, (if ¬hitPred A₁ B₁ then f (Polynomial.C lam₀ * (A₁ * B₁) + h) else 0) *
              (if ¬hitPred A₂ B₁ then f (Polynomial.C lam₀ * (A₂ * B₁) + h) else 0)| ^ 2
            ≤ C_low * (q : ℝ) ^ (2 * n) * (n : ℝ) ^ (-2 + ε)))
)

end ShiftFactor

-- Forward
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

def exOff {ι κ : Type*} (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) :=
  ∑ i ∈ I, ∑ a ∈ (@Finset.filter ι (fun a => a ≠ i) (Classical.decPred _) I), (row J M i a)^2

lemma exOff_eq {ι κ : Type*} (I : Finset ι) (J : Finset κ) (M : ι → κ → ℝ) :
    exOff I J M = off I J M := by
  refine sum_congr rfl fun i _ => ?_
  have hd : Classical.decPred (fun a => a ≠ i) = (inferInstance : DecidablePred _) :=
    Subsingleton.elim _ _
  rw [hd]

theorem main_of_rect (h : RectangleGoal) : MainGoal := by
  intro K _ _ _ c ε lam hk hc hc' he q f
  obtain ⟨D,hD,n₀,hs⟩ := h K c ε lam hk hc hc' he
  refine ⟨D+1, by positivity, max n₀ 1, ?_⟩
  intro n a u t hn ha ha' hu ht b
  obtain ⟨hh,hv⟩ := full_consequences hD (le_of_max_le_right hn) he
    (hs n a u t (le_of_max_le_left hn) ⟨ha,ha',hu,ht⟩)
  refine ⟨hh,?_⟩
  exact (exOff_eq _ _ _).le.trans ((off_le _ _ _).trans hv)

theorem split_of_rect (h : RectangleGoal) : SplitGoal := by
  intro K _ _ _ c ε A lam hk hc hc' he _ q f
  obtain ⟨D,hD,n₀,hs⟩ := h K c ε lam hk hc hc' he
  refine ⟨1,1,D+1,max n₀ 1,zero_lt_one,zero_lt_one,by positivity,?_⟩
  intro n a u t hn ha ha' hu ht b
  obtain ⟨hh,hv⟩ := full_consequences hD (le_of_max_le_right hn) he
    (hs n a u t (le_of_max_le_left hn) ⟨ha,ha',hu,ht⟩)
  refine ⟨fun _ _ => False,?_,?_,?_⟩
  · intro x y
    simp only [ite_false,sum_const_zero,norm_zero]
    positivity
  · simp only [not_false_eq_true,ite_true]
    exact hh
  · simp only [not_false_eq_true,ite_true,sq_abs]
    exact hv

end
end ShiftFactor

-- Reverse
namespace ShiftFactor
open Finset Polynomial
open scoped Classical
noncomputable section

theorem rect_of_main (h : MainGoal) : RectangleGoal := by
  intro K _ _ _ c ε lam hk hc hc' he
  obtain ⟨D,hD,n₀,hs⟩ := h K c ε lam hk hc hc' he
  refine ⟨D+4/c^2,by positivity,max n₀ 1,?_⟩
  intro n a u t hn h0
  refine full_of_partial hc (le_of_max_le_right hn) he h0 ?_
  unfold partialSum rectScale
  rw [←exOff_eq,←mul_assoc]
  exact (hs n a u t (le_of_max_le_left hn) h0.1 h0.2.1 h0.2.2.1 h0.2.2.2).2

lemma extra_bound {q n a : ℕ} (D : ℝ) {ε : ℝ} (hn : 1 ≤ n) (ha : a ≤ n) (he : 0 < ε) :
    6 * (D*(q:ℝ)^((n:ℝ)/2)*(n:ℝ)^(-(1:ℝ)))^2 * (q:ℝ)^a * (q:ℝ)^(n-a) ≤
      (6*D^2)*rectScale q n ε := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scale_mono hn he.le) (by positivity))
  unfold rectScale
  rw [add_zero,mul_assoc _ ((q:ℝ)^a),←pow_add,Nat.add_sub_of_le ha,mul_pow,mul_pow,
    ←Real.rpow_mul_natCast (by positivity),←Real.rpow_mul_natCast (by positivity),
    show (n:ℝ)/2 * (↑(2:ℕ):ℝ) = (n:ℝ) by push_cast;ring, Real.rpow_natCast,
    show -(1:ℝ) * (↑(2:ℕ):ℝ) = -(2:ℝ) by push_cast;ring, two_mul n,pow_add]
  exact le_of_eq (by ring)

lemma mask_complement {ι κ : Type*} (M : ι → κ → ℝ) (P : ι → κ → Prop) :
    mask (fun i j => ¬ P i j) M = fun i j => if ¬ P i j then M i j else 0 := by
  funext i j
  by_cases hp : P i j <;> simp [mask,hp]

theorem rect_of_split (h : SplitGoal) : RectangleGoal := by
  intro K _ _ _ c ε lam hk hc hc' he
  obtain ⟨_,D,R,n₀,_,_,hR,hs⟩ := h K c ε 1 lam hk hc hc' he le_rfl
  refine ⟨3*R+6*D^2,by positivity,max n₀ 1,?_⟩
  intro n a u t hn h0
  obtain ⟨P,hp,_,hr⟩ := hs n a u t (le_of_max_le_left hn) h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
  let I := monics K a
  let J := monics K (n-a)
  let M := kernel lam u t
  let B := D*(Fintype.card K:ℝ)^((n:ℝ)/2)*(n:ℝ)^(-(1:ℝ))
  have hh : normBound I J (mask P M) B := by
    intro x y
    rw [mask_pair]
    exact hp x y
  have hl : rect I J (mask (fun i j => ¬ P i j) M) ≤ R * rectScale (Fintype.card K) n ε := by
    unfold rectScale
    rw [←rect_abs,←mul_assoc,mask_complement]
    exact hr
  refine (split_bound (fun i _ j _ => kernel_small lam u t i j) hh hl).trans ?_
  unfold I J
  rw [monics_card,monics_card,Nat.cast_pow,Nat.cast_pow,add_mul,←mul_assoc 3]
  exact add_le_add le_rfl (extra_bound D (le_of_max_le_right hn) (h0.le hc) he)

theorem equivalent : MainGoal ↔ SplitGoal :=
  ⟨fun h => split_of_rect (rect_of_main h),fun h => main_of_rect (rect_of_split h)⟩

end
end ShiftFactor

-- Transition
namespace ShiftFactor
open Polynomial Finset Filter
open scoped Classical
noncomputable section

variable {K : Type} [Field K] {n a : ℕ} {s : K} {h : K[X]} {c : ℝ}

def shift (s : K) (h : K[X]) := -C s⁻¹ * h

lemma affine (hs : s ≠ 0) (h F : K[X]) :
    C s*(F-shift s h) = C s*F+h := by
  rw [shift,neg_mul,sub_neg_eq_add,mul_add,←mul_assoc,←map_mul,mul_inv_cancel₀ hs,map_one,one_mul]

lemma shape.shift_degree (h0 : shape c n a s h) :
    shift s h ≠ 0 ∧ (shift s h).natDegree ≤ n := by
  have h1 : h ≠ 0 ∧ h.natDegree ≤ n := by
    rcases h0.2.2.2 with ⟨_,hh,hd⟩|⟨hs,hd,he⟩
    · exact ⟨hh,hd.le⟩
    refine ⟨?_,hd⟩
    rintro rfl
    rw [coeff_zero] at he
    exact hs (sub_eq_zero.mp he.symm).symm
  have hs := h0.2.2.1
  exact ⟨mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero hs))) h1.1,
    natDegree_mul_le.trans (by rw [natDegree_neg,natDegree_C,zero_add];exact h1.2)⟩

lemma shape.second (h0 : shape c n a s h) (hc : 0 < c) : c*n ≤ ((n-a:ℕ):ℝ) := by
  rw [Nat.cast_sub (h0.le hc)]
  nlinarith [h0.2.1,Nat.cast_nonneg (α:=ℝ) n]

variable [Fintype K] [DecidableEq K]

def Plan.hit (p : Plan) (H : K[X]) (n k : ℕ) (M : K[X] → K[X] → ℝ) :=
  mask (fun i j => ¬ p.Sparse n k H i j) M

def Plan.tested (p : Plan) (lam : Bool) (n a k : ℕ) (s : K) (h : K[X]) :=
  cross (monics K a) (monics K (n-a)) (kernel lam s h) (p.hit (shift s h) n k (kernel lam s h))

def Plan.Pass (p : Plan) (lam : Bool) (n a k : ℕ) (s : K) (h : K[X]) :=
  ∀ A ∈ monics K a, ∀ B ∈ monics K (n-a),
    |p.tested lam n a k s h A B| ≤ (Fintype.card K:ℝ)^n / (n:ℝ)^2

def Probe :=
  ∀ (p : Plan) (K : Type) [Field K] [Fintype K] [DecidableEq K] (c : ℝ) (lam : Bool),
    3 ≤ ringChar K → 0 < c → c < (1:ℝ)/4 →
    ∀ᶠ n : ℕ in atTop, ∀ (a : ℕ) (s : K) (h : K[X]), shape c n a s h →
      ∃ k : ℕ, (k:ℝ) ≤ p.η*p.count (p.level n) ∧ p.Pass lam n a k s h

lemma hit_volume (K : Type) [Field K] [Fintype K] [DecidableEq K] (ha : a ≤ n) :
    ((monics K a).card:ℝ)*(monics K (n-a)).card * ((Fintype.card K:ℝ)^n/(n:ℝ)^2) =
      rectScale (Fintype.card K) n 0 := by
  unfold rectScale
  rw [monics_card,monics_card,Nat.cast_pow,Nat.cast_pow,←pow_add,Nat.add_sub_of_le ha, add_zero,Real.rpow_neg (by positivity),Real.rpow_two,two_mul n,pow_add,div_eq_mul_inv,mul_assoc]

theorem rect_of_probe (h : Probe) : RectangleGoal := by
  intro K _ _ _ c ε lam hk hc hc' he
  obtain ⟨p,hpe⟩ := Plan.exists_plan he
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((p.supplies K hc).and (h p K c lam hk hc hc')).and (eventually_ge_atTop 1))
  refine ⟨p.cost+4,by linarith [p.cost_pos],N,?_⟩
  intro n a u t hn h0
  obtain ⟨⟨hs,hg⟩,h1⟩ := hN n hn
  obtain ⟨k,hk',hp⟩ := hg a u t h0
  have hab := Nat.add_sub_of_le (h0.le hc)
  have ht := hs (shift u t) h0.shift_degree.1 h0.shift_degree.2 a (n-a)
    hab h0.1 (h0.second hc)
  have hl := p.unhit_bound ht h1 hab hk' (kernel_small lam u t)
  have hm := rectangle_mask (P:=p.Sparse n k (shift u t)) (I:=monics K a) (J:=monics K (n-a))
    (kernel_small lam u t) hp
  rw [hit_volume K (h0.le hc)] at hm
  rw [add_mul]
  exact hm.trans (add_le_add (hl.trans (mul_le_mul_of_nonneg_left (scale_mono h1 hpe)
    p.cost_pos.le)) (mul_le_mul_of_nonneg_left (scale_mono h1 he.le) (by norm_num)))

theorem pair_of_probe (h : Probe) : MainGoal ∧ SplitGoal :=
  ⟨main_of_rect (rect_of_probe h),split_of_rect (rect_of_probe h)⟩

end
end ShiftFactor
