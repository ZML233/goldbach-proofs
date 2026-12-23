import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Average
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.AnalyticCore
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Selberg
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.LiftCost

section
open scoped Classical Polynomial
open Polynomial Finset Filter OddTwin
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Analytic Conjectures.Goldbach.DswProp26Bridge
open FruitG1Affine.Reduction FruitG1Affine.Average

namespace FruitG1Affine.Dispersion
noncomputable section

variable {F : Type} [Field F] [Fintype F]

def frequencies (F : Type) [Field F] [Fintype F] (H : ℕ) : Finset (V F H) :=
  univ.filter (fun t => t.val ≠ 0)

def column (ψ : AddChar F ℂ) (H : ℕ) (h Q B : F[X]) : ℂ :=
  if IsCoprime B Q then
    ∑ t ∈ frequencies F H,
      ψ (-(t.val.coeff (H-1))) * residueChar F ψ Q (h*t.val*polyModInv Q B)
  else 0

def mass (c : ℕ) (Q : F[X]) : ℂ :=
  ∑ B ∈ (univ : Finset (M F c)).filter (fun B => IsCoprime B.val Q),
    (OddTwin.moebius F B.val : ℂ)

def wave (ψ : AddChar F ℂ) (H c : ℕ) (Q T h : F[X]) : ℂ :=
  ∑ B : M F c, (OddTwin.moebius F B.val : ℂ) * column ψ H h Q (T*B.val)

theorem column_complete {H d : ℕ} (hH : 0 < H) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {Q h : F[X]} (hm : Q.Monic) (hd : Q.natDegree = d+H) (hh : IsCoprime h Q) (B : F[X]) :
    (Fintype.card F:ℂ)^H *
      (∑ J : M F d, if Q ∣ B * J.val - h then (1:ℂ) else 0) =
      (if IsCoprime B Q then (1:ℂ) else 0) + column ψ H h Q B := by
  have hs := ap_centered_single_eq_fourier (R' := d+H) hH (by omega) hψ
    (Q := ⟨Q,hm,hd⟩) hh B
  have hq : (Fintype.card F:ℂ)^H ≠ 0 := by
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hh' := congrArg (fun z : ℂ => (Fintype.card F:ℂ)^H*z) hs
  dsimp only at hh'
  rw [Nat.add_sub_cancel, mul_sub, ← mul_assoc, mul_inv_cancel₀ hq, one_mul, mul_ite,
    ← mul_assoc, mul_inv_cancel₀ hq, one_mul, mul_zero] at hh'
  exact sub_eq_iff_eq_add'.mp hh'

theorem product_complete {H d : ℕ} (hH : 0 < H) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {Q h T : F[X]} (hm : Q.Monic) (hd : Q.natDegree = d+H) (hh : IsCoprime h Q)
    (ht : IsCoprime T Q) (c : ℕ) :
    (Fintype.card F:ℂ)^H * productSum d c Q T h = mass c Q + wave ψ H c Q T h := by
  unfold productSum mass wave
  rw [mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  simp_rw [show ∀ J : F[X], T*(J*B.val) = T*B.val*J by intro J; ring]
  rw [mul_left_comm, column_complete hH hψ hm hd hh, mul_add, IsCoprime.mul_left_iff]
  simp only [ht, true_and, mul_ite, mul_one, mul_zero]

def meanWave (ψ : AddChar F ℂ) (r : ℝ) (n y R H c : ℕ) (W T h : F[X]) : ℂ :=
  ∑ A ∈ A0Good F R y h, evenWeight r n A.val * wave ψ H c (A.val*W) T h

def meanMass (r : ℝ) (n y R c : ℕ) (W h : F[X]) : ℂ :=
  ∑ A ∈ A0Good F R y h, evenWeight r n A.val * mass c (A.val*W)

theorem mean_complete {H d R : ℕ} (hH : 0 < H) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {W T h : F[X]} (hw : W.Monic) (hd : R+W.natDegree = d+H)
    (hh : IsCoprime h W) (ht : IsCoprime T W) {y : ℕ}
    (hta : ∀ A ∈ A0Good F R y h, IsCoprime T A.val ∧ IsCoprime W A.val)
    (r : ℝ) (n c : ℕ) :
    (Fintype.card F:ℂ)^H * weightedProduct r n y R d c W T h =
      meanMass r n y R c W h + meanWave ψ r n y R H c W T h := by
  unfold weightedProduct meanMass meanWave
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A hA => ?_
  have ha := A.property.1
  have hah := (mem_filter.mp hA).2.2.2
  rw [mul_left_comm, product_complete hH hψ (ha.mul hw)
    (by rw [ha.natDegree_mul hw, A.property.2, hd])
    (hah.symm.mul_right hh) ((hta A hA).1.mul_right ht), mul_add]

theorem mean_mass_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ) (n y R c : ℕ) (W h : F[X]), W.Monic →
      ‖meanMass r n y R c W h‖ ≤
        (Fintype.card F:ℝ)^R * (C * (Fintype.card F:ℝ)^(ε*((c+R+W.natDegree:ℕ):ℝ))) := by
  obtain ⟨C,hC,hb⟩ := zero_frequency_moebius_sum_bound (F := F) hε
  refine ⟨C,hC,fun r n y R c W h hw => ?_⟩
  let B := C * (Fintype.card F:ℝ)^(ε*((c+R+W.natDegree:ℕ):ℝ))
  have hp : 0 ≤ B := by unfold B; positivity
  have hc : (A0Good F R y h).card ≤ (Fintype.card F)^R := by
    rw [← card_M, ← card_univ]
    exact card_le_univ _
  unfold meanMass
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _A ∈ A0Good F R y h, B := by
      refine sum_le_sum fun A _ => ?_
      have hb' := hb (A.property.1.mul hw) c
      rw [A.property.1.natDegree_mul hw, A.property.2, ← Nat.add_assoc] at hb'
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_evenWeight_le r n A.val)).trans hb'
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp

end
end FruitG1Affine.Dispersion
end

section
/- Monic completion with the normalization used by DswFourMarginReflectionRectangle.
   We keep the exact transform, including its constant frequency. -/

open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Selberg

noncomputable section
namespace FruitG1Affine.Dispersion

variable {F : Type} [Field F] [Fintype F]

lemma sum_lower {Q : F[X]} (hm : Q.Monic) {v : ℕ} (hv : v < Q.natDegree)
    (f : F[X] → ℂ) :
    (∑ B ∈ (univ : Finset (M F v)).filter (fun B => IsCoprime B.val Q), f B.val) =
    ∑ x ∈ (univ : Finset (V F Q.natDegree)).filter (fun x => IsCoprime x.val Q),
      (if x.val %ₘ Q ∈ M F v then (1:ℂ) else 0) * f x.val := by
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [← sum_filter]
  let toV : M F v → V F Q.natDegree := fun B =>
    ⟨B.val,mem_degreeLT.mpr (by
      rw [degree_eq_natDegree B.property.1.ne_zero,B.property.2,Nat.cast_lt]
      exact hv)⟩
  have hrem (x : V F Q.natDegree) : x.val %ₘ Q = x.val :=
    congrArg Subtype.val (rep_eq hm x)
  refine sum_bij (fun B _ => toV B) ?_ ?_ ?_ ?_
  · intro B hB
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hB).2⟩,
      by rw [hrem];exact B.property⟩
  · intro B _ C _ he
    exact Subtype.ext (congrArg (fun x : V F Q.natDegree => x.val) he)
  · intro x hx
    obtain ⟨hc,hx⟩ := mem_filter.mp hx
    rw [hrem] at hx
    exact ⟨⟨x.val,hx⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩,Subtype.ext rfl⟩
  · intro B _
    rfl

def completeSum (ψ : AddChar F ℂ) (j : ℕ) (Q w : F[X]) : ℂ :=
  ∑ b : V F j, ψ (-(b.val.coeff (j-1))) * polyKloostermanSum ψ Q w b.val

theorem complete_monic {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {Q : F[X]} (hm : Q.Monic) {v j : ℕ} (hv : v < Q.natDegree)
    (hj : Q.natDegree-v = j) (w : F[X]) :
    (∑ B ∈ (univ : Finset (M F v)).filter (fun B => IsCoprime B.val Q),
      residueChar F ψ Q (w*polyModInv Q B.val)) =
    ((Fintype.card F:ℂ)^j)⁻¹ * completeSum ψ j Q w := by
  subst j
  rw [sum_lower hm hv (fun B => residueChar F ψ Q (w * polyModInv Q B)), completeSum]
  have hs (b : V F (Q.natDegree-v)) :
      polyKloostermanSum ψ Q w b.val =
        polyKloostermanSum ψ Q b.val w := Selberg.symmetric hm hψ _ _
  simp_rw [hs,polyKloostermanSum,mul_sum]
  rw [sum_comm (s := (univ : Finset (V F (Q.natDegree-v))))]
  refine sum_congr rfl fun x _ => ?_
  rw [monic_box_orthogonality_of_nontrivial_char F ψ hψ
    (D := Q.natDegree) (Q := Q) ⟨hm,rfl⟩ hv,mul_sum,sum_mul]
  exact sum_congr rfl fun b _ => by rw [residueChar_add];ring

omit [Fintype F] in
lemma inv_descent {M N B : F[X]} (hd : M ∣ N) (hc : IsCoprime B N) :
    M ∣ polyModInv N B - polyModInv M B := by
  have hc' : IsCoprime B M := by
    obtain ⟨t,ht⟩ := hd
    rw [ht] at hc
    exact (IsCoprime.mul_right_iff.mp hc).1
  exact dvd_sub_polyModInv_of_mul_sub_one hc' (hd.trans (dvd_mul_polyModInv_sub_one hc))

omit [Fintype F] in
lemma lift_phase {ψ : AddChar F ℂ} {M D N B : F[X]} (hm : M.Monic)
    (hd : D.Monic) (he : N = D*M) (hc : IsCoprime B N) (w : F[X]) :
    residueChar F ψ M (w*polyModInv M B) =
      residueChar F ψ N (D*(w*polyModInv N B)) := by
  subst N
  rw [char_scale ψ hd hm]
  symm
  exact OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ hm
    (by rw [← mul_sub];exact dvd_mul_of_dvd_right (inv_descent (dvd_mul_left M D) hc) _)

lemma pair_phase (ψ : AddChar F ℂ) {P R A B : F[X]} (hp : P.Monic) (hr : R.Monic)
    (ha : A.Monic) (hc : IsCoprime B (P*R*A)) (h t t' : F[X]) :
    residueChar F ψ (P*A) (h*t*polyModInv (P*A) B) *
      conj (residueChar F ψ (R*A) (h*t'*polyModInv (R*A) B)) =
      residueChar F ψ (P*R*A) (h*(t*R-t'*P)*polyModInv (P*R*A) B) := by
  rw [lift_phase (hp.mul ha) hr (show P*R*A = R*(P*A) by ring) hc,
    lift_phase (hr.mul ha) hp (mul_assoc P R A) hc,conj_residueChar,← residueChar_add]
  congr 1
  ring

end FruitG1Affine.Dispersion
end
end

section
open scoped Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid OddTwin OddTwin.AsymmetricRough
open Conjectures.Goldbach.DswProp26Bridge FruitG1Affine.Average

namespace FruitG1Affine.Dispersion
noncomputable section

variable {F : Type} [Field F]

def above (z : ℕ) (A : F[X]) : Prop := ∀ P ∈ normalizedFactors A, z ≤ P.natDegree

def group (z : ℕ) (h A : F[X]) : Prop :=
  Squarefree A ∧ IsCoprime A h ∧ Even (normalizedFactors A).card ∧ above z A

def rest (z : ℕ) (h U : F[X]) : Prop :=
  Squarefree U ∧ IsCoprime U h ∧ Odd (normalizedFactors U).card ∧ above z U

lemma factors_mul {P U : F[X]} (hm : P.Monic) (hp : Irreducible P) (hu : U.Monic) :
    normalizedFactors (P*U) = P ::ₘ normalizedFactors U := by
  rw [normalizedFactors_mul hm.ne_zero hu.ne_zero,
    normalizedFactors_irreducible hp, hm.normalize_eq_self, Multiset.singleton_add]

lemma degree_factors {A : F[X]} (hm : A.Monic) :
    ((normalizedFactors A).map natDegree).sum = A.natDegree := by
  have aux (m : Multiset F[X]) (h : ∀ P ∈ m, P.Monic) :
      m.prod.Monic ∧ (m.map natDegree).sum = m.prod.natDegree := by
    induction m using Multiset.induction_on with
    | empty => simp [monic_one]
    | cons a t ih =>
      obtain ⟨hm',hd⟩ := ih (fun p hp => h p (Multiset.mem_cons_of_mem hp))
      have ha := h a (Multiset.mem_cons_self _ _)
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, ha.natDegree_mul hm', hd]
      exact ⟨ha.mul hm', rfl⟩
  have H := aux (normalizedFactors A) fun P hP =>
    ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hP).2.1
  rw [H.2, eq_of_monic_of_associated H.1 hm (prod_normalizedFactors hm.ne_zero)]

lemma degree_min {A : F[X]} (hm : A.Monic) {z : ℕ} (ha : above z A) :
    z * (normalizedFactors A).card ≤ A.natDegree := by
  rw [← degree_factors hm]
  unfold above at ha
  generalize normalizedFactors A = m at ha ⊢
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have h := ih (fun p hp => ha p (Multiset.mem_cons_of_mem hp))
    have ha' := ha a (Multiset.mem_cons_self _ _)
    rw [Multiset.card_cons, Nat.mul_succ, Multiset.map_cons, Multiset.sum_cons]
    omega

lemma rest_prime {h U : F[X]} (hm : U.Monic) {z : ℕ}
    (hu : rest z h U) (hz : U.natDegree < 3*z) : Irreducible U := by
  have hcard : (normalizedFactors U).card = 1 := by
    obtain ⟨l,hl⟩ := hu.2.2.1
    by_contra hn
    have h3 : 3 ≤ (normalizedFactors U).card := by omega
    have := (Nat.mul_le_mul_left z h3).trans (degree_min hm hu.2.2.2)
    omega
  obtain ⟨P,hP⟩ := Multiset.card_eq_one.mp hcard
  have hi := irreducible_of_normalized_factor P
    (show P ∈ normalizedFactors U by simp [hP])
  have h := prod_normalizedFactors hm.ne_zero
  rw [hP, Multiset.prod_singleton] at h
  exact h.irreducible hi

lemma group_mul {z : ℕ} {P U h : F[X]} (hm : P.Monic) (hp : Irreducible P)
    (hz : P.natDegree = z) (hu : U.Monic) :
    group z h (P*U) ↔ IsCoprime P h ∧ rest z h U ∧ ¬P ∣ U := by
  have hpar : Even ((normalizedFactors U).card + 1) ↔ Odd (normalizedFactors U).card := by
    rw [Nat.even_iff, Nat.odd_iff]
    omega
  simp only [group, rest, above, squarefree_mul_iff, hp.squarefree, isRelPrime_iff_isCoprime,
    hp.coprime_iff_not_dvd, IsCoprime.mul_left_iff, factors_mul hm hp hu,
    Multiset.card_cons, Multiset.mem_cons, hpar]
  have hall : (∀ p, p = P ∨ p ∈ normalizedFactors U → z ≤ p.natDegree) ↔
      ∀ p ∈ normalizedFactors U, z ≤ p.natDegree := by
    refine ⟨fun a p b => a p (.inr b), fun a p b => ?_⟩
    rcases b with rfl | b
    · exact hz.ge
    · exact a p b
  rw [hall]
  tauto

variable [Fintype F]

def primes (z : ℕ) (h : F[X]) : Finset (M F z) :=
  univ.filter fun P => Irreducible P.val ∧ IsCoprime P.val h

def tails (z Y : ℕ) (h : F[X]) : Finset (M F Y) :=
  univ.filter fun U => rest z h U.val

def tags (z : ℕ) (A : F[X]) : Finset (M F z) :=
  univ.filter fun P => Irreducible P.val ∧ P.val ∣ A

def multiplicity (z : ℕ) (U : F[X]) : ℂ :=
  ((tags z U).card + 1 : ℂ)⁻¹

lemma tags_mul {z : ℕ} (P : M F z) (hp : Irreducible P.val) {U : F[X]} (hu : U.Monic) :
    tags z (P.val*U) = insert P (tags z U) := by
  ext p
  have h : (Irreducible p.val ∧ p.val ∣ P.val*U) ↔
      p = P ∨ Irreducible p.val ∧ p.val ∣ U := by
    rw [show (Irreducible p.val ∧ p.val ∣ P.val*U) ↔ p.val ∈ normalizedFactors (P.val*U)
        by rw [Polynomial.mem_normalizedFactors_iff (P.property.1.mul hu).ne_zero]; simp [p.property.1],
      factors_mul P.property.1 hp hu, Multiset.mem_cons,
      Polynomial.mem_normalizedFactors_iff hu.ne_zero, Subtype.val_inj]
    simp [p.property.1]
  simp only [tags, mem_insert, mem_filter, mem_univ, true_and, h]

lemma multiplicity_eq {z : ℕ} (P : M F z) (hp : Irreducible P.val)
    {U : F[X]} (hu : U.Monic) (hnu : ¬ P.val ∣ U) :
    ((tags z (P.val*U)).card : ℂ)⁻¹ = multiplicity z U := by
  have h : P ∉ tags z U := fun h => hnu (mem_filter.mp h).2.2
  rw [tags_mul P hp hu, card_insert_of_notMem h, Nat.cast_add, Nat.cast_one, multiplicity]

lemma norm_multiplicity (z : ℕ) (U : F[X]) : ‖multiplicity z U‖ ≤ 1 := by
  rw [multiplicity, norm_inv, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by push_cast; simp)

def levels (r : ℝ) (n R : ℕ) : Finset ℕ :=
  (range (R+1)).filter fun z => r*n ≤ (z : ℝ) ∧ 2*z ≤ R

def layer (R z : ℕ) (h : F[X]) : Finset (M F R) :=
  univ.filter fun A => group z h A.val ∧ (tags z A.val).Nonempty

lemma layer_le {R z : ℕ} {A : M F R} {h : F[X]} (ha : A ∈ layer R z h) :
    2*z ≤ R := by
  obtain ⟨hg,P,hP⟩ := (mem_filter.mp ha).2
  have hp := (mem_filter.mp hP).2
  have hmem := (Polynomial.mem_normalizedFactors_iff A.property.1.ne_zero).mpr
    ⟨hp.1,P.property.1,hp.2⟩
  have hpos : 0 < (normalizedFactors A.val).card := by
    apply Multiset.card_pos.mpr
    intro he
    rw [he] at hmem
    simp at hmem
  obtain ⟨k,hk⟩ := hg.2.2.1
  have h2 : 2 ≤ (normalizedFactors A.val).card := by omega
  have := (Nat.mul_le_mul_left z h2).trans (degree_min A.property.1 hg.2.2.2)
  rw [A.property.2] at this
  omega

lemma layer_unique {R z w : ℕ} {A : M F R} {h : F[X]}
    (ha : A ∈ layer R z h) (hb : A ∈ layer R w h) : z = w := by
  have lower {x y : ℕ} (h₁ : A ∈ layer R x h) (h₂ : A ∈ layer R y h) : x ≤ y := by
    obtain ⟨P,hP⟩ := (mem_filter.mp h₂).2.2
    have hp := (mem_filter.mp hP).2
    rw [← P.property.2]
    exact (mem_filter.mp h₁).2.1.2.2.2 P.val
      ((Polynomial.mem_normalizedFactors_iff A.property.1.ne_zero).mpr
        ⟨hp.1,P.property.1,hp.2⟩)
  exact le_antisymm (lower ha hb) (lower hb ha)

end
end FruitG1Affine.Dispersion
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin
open OddTwin.Char3Prop26Closure OddTwin.Char3Prop26Final
open Conjectures.Goldbach.DswProp26Analytic

namespace FruitG1Affine.Dispersion
noncomputable section

variable {F : Type} [Field F] [Fintype F]

lemma sum_tame {ι : Type} (S : Finset ι) (f : ι → ℂ) (L : ℝ)
    (hf : ∀ P ∈ S, ‖f P‖ ≤ L) :
    ‖∑ P ∈ S, f P‖ ≤ (S.card:ℝ) * L := by
  apply ((norm_sum_le _ _).trans (sum_le_sum hf)).trans_eq
  rw [sum_const, nsmul_eq_mul]

lemma sum_monic {m : ℕ} (S : Finset (M F m)) (f : M F m → ℂ)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ P ∈ S, ‖f P‖ ≤ L) :
    ‖∑ P ∈ S, f P‖ ≤ (Fintype.card F:ℝ)^m * L := by
  have h := card_le_univ S
  rw [card_M] at h
  exact (sum_tame S f L hf).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hL)

lemma sum_multiples {m z : ℕ} (hz : z ≤ m) (P : M F z) (S : Finset (M F m))
    (f : M F m → ℂ) {L : ℝ} (hL : 0 ≤ L) (hf : ∀ U ∈ S, ‖f U‖ ≤ L) :
    ‖∑ U ∈ S.filter (fun U => P.val ∣ U.val), f U‖ ≤ (Fintype.card F:ℝ)^(m-z) * L := by
  have hd := card_M_dvd_eq (d := m) P.property.1 (by rw [P.property.2]; exact hz)
  rw [P.property.2] at hd
  have hc := (card_le_card (filter_subset_filter (fun U : M F m => P.val ∣ U.val)
    (subset_univ S))).trans_eq hd
  apply (sum_tame _ _ L (fun U hU => hf U (mem_filter.mp hU).1)).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hL

lemma column_norm (ψ : AddChar F ℂ) (H : ℕ) (h Q B : F[X]) :
    ‖column ψ H h Q B‖ ≤ (Fintype.card F:ℝ)^H := by
  unfold column
  split
  · have hc := card_le_univ (frequencies F H)
    rw [card_V] at hc
    apply (sum_tame _ _ 1 (fun t _ => ?_)).trans
    · rw [mul_one]
      exact_mod_cast hc
    rw [norm_mul, residueChar, norm_addChar_eq_one, norm_addChar_eq_one, one_mul]
  rw [norm_zero]
  positivity

lemma wave_norm (ψ : AddChar F ℂ) (H c : ℕ) (Q T h : F[X]) :
    ‖wave ψ H c Q T h‖ ≤ (Fintype.card F:ℝ)^(c+H) := by
  rw [wave,pow_add]
  refine sum_monic _ _ (by positivity) fun B _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le_one B.val)).trans
    (column_norm ψ H h Q (T*B.val))

lemma weighted_cauchy {ι : Type} (S : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ S, a i * b i‖ ^ 2 ≤ S.card * ∑ i ∈ S, ‖b i‖^2 := by
  have h : ‖∑ i ∈ S, a i * b i‖ ≤ ∑ i ∈ S, ‖b i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha i hi)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖b i‖)

end
end FruitG1Affine.Dispersion
end

section
open scoped Classical Polynomial
open Polynomial Finset Filter OddTwin
open Conjectures.Goldbach.DswProp26Analytic Conjectures.Goldbach.DswProp26Bridge
open FruitG1Affine.Reduction FruitG1Affine.Average

namespace FruitG1Affine.Dispersion
noncomputable section
variable {F : Type} [Field F] [Fintype F]

def WaveReady (ψ : AddChar F ℂ) (r a b l e : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ (s : Fˣ) (h : F[X]), Good n s h →
    ∀ d₁ d₂ : ℕ, (d₁:ℝ)/n ∈ Set.Ico l e → (d₂:ℝ)/n ∈ Set.Ico a b →
      ∀ y d c H : ℕ, (y:ℝ) ≤ η*n → d ≤ d₂ → (d₂:ℝ) ≤ d + η*n →
        ∀ W T : F[X], W.Monic → T.Monic → (W.natDegree:ℝ) ≤ η*n →
          (T.natDegree:ℝ) ≤ η*n → T.natDegree + d + c = n →
          0 < H → n-d₁+W.natDegree = d+H → Squarefree W →
          IsCoprime h W → IsCoprime T W →
          (∀ A ∈ A0Good F (n-d₁) y h, IsCoprime T A.val ∧ IsCoprime W A.val) →
          ‖meanWave ψ r n y (n-d₁) H c W T h‖ ≤
            (Fintype.card F:ℝ)^(-η*(n:ℝ)) * (Fintype.card F:ℝ)^(n-d₁+c)

lemma absorb {q C η θ : ℝ} {n c R w : ℕ}
    (hq : 1 < q) (hθ' : θ ≤ 1/100)
    (hη : 2*θ ≤ η) (hw : w ≤ n) (hr : R ≤ n)
    (hc : c ≤ n) (hc' : (n:ℝ) ≤ 2*c)
    (hbn : C ≤ q^(θ*(n:ℝ))) (h2 : 2 ≤ q^(θ*(n:ℝ))) :
    q^R * (C * q^((1/32:ℝ)*((c+R+w:ℕ):ℝ))) + q^(-η*(n:ℝ)) * q^(R+c) ≤
      q^(-θ*(n:ℝ)) * q^(R+w+c) := by
  have hp := zero_lt_one.trans hq
  have hr' : (R:ℝ) ≤ n := by exact_mod_cast hr
  have hw' : (w:ℝ) ≤ n := by exact_mod_cast hw
  have hc'' : (c:ℝ) ≤ n := by exact_mod_cast hc
  have htn := mul_le_mul_of_nonneg_right hθ' (Nat.cast_nonneg n (α := ℝ))
  have hen := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg n (α := ℝ))
  let A := q^(-2*θ*(n:ℝ)) * q^(R+w+c)
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ A+A := by
      unfold A
      refine add_le_add ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbn (by positivity)) (by positivity)).trans ?_) ?_
      · rw [← Real.rpow_natCast q R, ← Real.rpow_natCast q (R+w+c),
          ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
        apply Real.rpow_le_rpow_of_exponent_le hq.le
        push_cast
        linarith
      · rw [← Real.rpow_natCast q (R+c), ← Real.rpow_natCast q (R+w+c),
          ← Real.rpow_add hp, ← Real.rpow_add hp]
        apply Real.rpow_le_rpow_of_exponent_le hq.le
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) w]
    _ ≤ q^(θ*(n:ℝ))*A := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right h2 hA
    _ = _ := by
      unfold A
      rw [← mul_assoc, ← Real.rpow_add hp]
      congr 2
      ring

theorem mean_ready {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {r a b l e : ℝ} (hb : b ≤ 19/40) (he : e ≤ 19/40)
    (h : WaveReady ψ r a b l e) : MeanReady F r a b l e := by
  obtain ⟨η,hη,h⟩ := h
  let θ := min (η/2) (1/100)
  have hθ : 0 < θ := lt_min (half_pos hη) (by norm_num)
  have hθ' : θ ≤ 1/100 := min_le_right _ _
  have hη' : 2*θ ≤ η := by linarith [show θ ≤ η/2 from min_le_left _ _]
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by
    unfold q
    exact_mod_cast (show 1 < Fintype.card F from Fintype.one_lt_card)
  obtain ⟨C,hC,hm⟩ := mean_mass_bound (F := F) (ε := 1/32) (by norm_num)
  refine ⟨θ,hθ,?_⟩
  filter_upwards [h, eventually_ge_atTop 1,
    eventually_linear hq hθ (max C 2)] with n hn hn' hL
  intro s h hh d₁ d₂ h₁ h₂ y d c hy hd hd' W T hw ht hw' hwθ htθ htotal hsq hhw htw hta
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hn0 : (0:ℝ) < n := by linarith
  have h₁' := (div_lt_iff₀ hn0).mp (h₁.2.trans_le he)
  have h₂' := (div_lt_iff₀ hn0).mp (h₂.2.trans_le hb)
  have hd₂ : (d:ℝ) ≤ d₂ := by exact_mod_cast hd
  have hsum : d₁+d < n := by
    have : (d₁:ℝ)+d < n := by linarith
    exact_mod_cast this
  let H := n-d₁+W.natDegree-d
  have hH : 0 < H := by unfold H; omega
  have Hdef : n-d₁+W.natDegree = d+H := by unfold H; omega
  have hθη := mul_le_mul_of_nonneg_right (show θ ≤ η by linarith) hn0.le
  have hmain := hn s h hh d₁ d₂ h₁ h₂ y d c H (hy.trans hθη) hd
    (hd'.trans (by linarith)) W T hw ht (hwθ.trans hθη) (htθ.trans hθη) htotal
    hH Hdef hsq hhw htw hta
  have hc' : (n:ℝ) ≤ 2*c := by
    have htotal' : (T.natDegree:ℝ)+d+c = n := by exact_mod_cast htotal
    linarith [mul_le_mul_of_nonneg_right hθ' hn0.le]
  have hL' : max C 2 ≤ q^(θ*(n:ℝ)) :=
    (le_mul_of_one_le_right (by positivity) hn1).trans hL.le
  have hu := absorb (w := W.natDegree) (R := n-d₁) hq hθ' hη'
    hw' (Nat.sub_le _ _) (by omega) hc' ((le_max_left _ _).trans hL')
    ((le_max_right _ _).trans hL')
  have hhq : ‖(Fintype.card F:ℂ)^H‖ = q^H := by
    rw [norm_pow, Complex.norm_natCast]
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans hq) H)
  rw [← hhq, ← norm_mul, mean_complete hH hψ hw Hdef hhw htw hta, hhq]
  apply ((norm_add_le _ _).trans (add_le_add (hm r n y (n-d₁) c W h hw) hmain)).trans
  apply hu.trans_eq
  rw [mul_left_comm, ← pow_add, show H+(d+c) = n-d₁+W.natDegree+c by omega]

end
end FruitG1Affine.Dispersion
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Selberg

namespace FruitG1Affine.Dispersion
noncomputable section

variable {F : Type} [Field F]

lemma reciprocity (ψ : AddChar F ℂ) {M B : F[X]} (hm : M.Monic)
    (hb : B.Monic) (hc : IsCoprime B M) (u : F[X]) :
    residueChar F ψ M (u*polyModInv M B) =
      residueChar F ψ (M*B) u * residueChar F ψ B (-u*polyModInv B M) := by
  have hd : M*B ∣ B*(u*polyModInv M B) - (u + M*(-u*polyModInv B M)) := by
    apply hc.symm.mul_dvd
    · have h := dvd_mul_of_dvd_right (dvd_mul_polyModInv_sub_one hc) u
      rw [show B*(u*polyModInv M B) - (u + M*(-u*polyModInv B M)) =
        u*(B*polyModInv M B-1) - M*(-u*polyModInv B M) by ring]
      exact dvd_sub h (dvd_mul_right _ _)
    · have h := dvd_mul_of_dvd_right (dvd_mul_polyModInv_sub_one hc.symm) u
      rw [show B*(u*polyModInv M B) - (u + M*(-u*polyModInv B M)) =
        B*(u*polyModInv M B) + u*(M*polyModInv B M-1) by ring]
      exact dvd_add (dvd_mul_right _ _) h
  have h := OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ (hm.mul hb) hd
  rw [residueChar_add, char_scale ψ hm hb, mul_comm M B, char_scale ψ hb hm] at h
  simpa only [mul_comm B M] using h

lemma top_phase (ψ : AddChar F ℂ) {n H : ℕ} (hH : 0 < H)
    {M h : F[X]} (hm : M.Monic) (hd : M.natDegree = n+H)
    (hh : h.natDegree ≤ n) (t : V F H) :
    residueChar F ψ M (h*t.val) = ψ (h.coeff n * t.val.coeff (H-1)) := by
  have ht : t.val.natDegree ≤ H-1 := by
    by_cases h0 : t.val = 0
    · simp [h0]
    have ha := mem_degreeLT.mp t.property
    rw [degree_eq_natDegree h0,Nat.cast_lt] at ha
    omega
  have hlt : (h*t.val).degree < M.degree := by
    rw [degree_eq_natDegree hm.ne_zero,hd]
    apply lt_of_le_of_lt degree_le_natDegree
    rw [Nat.cast_lt]
    exact (natDegree_mul_le).trans_lt (by omega)
  rw [residueChar,residueCoeff,(modByMonic_eq_self_iff hm).mpr hlt,
    hd, Nat.add_sub_assoc hH,coeff_mul_add_eq_of_natDegree_le hh ht]

lemma split_inverse {Q R U G : F[X]} (hr : IsCoprime R Q) (hu : IsCoprime U Q)
    (h : IsCoprime (R*U) (G*Q)) :
    Q ∣ polyModInv (G*Q) (R*U) - polyModInv Q R * polyModInv Q U := by
  have hi := dvd_mul_polyModInv_sub_one hr
  have hj := dvd_mul_polyModInv_sub_one hu
  have hk : Q ∣ (R*U)*(polyModInv Q R*polyModInv Q U)-1 := by
    rw [show (R*U)*(polyModInv Q R*polyModInv Q U)-1 =
      (R*polyModInv Q R-1)*(U*polyModInv Q U) + (U*polyModInv Q U-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hi _) hj
  have hl := (dvd_mul_left Q G).trans (dvd_mul_polyModInv_sub_one h)
  apply (hr.mul_left hu).symm.dvd_of_dvd_mul_left
  simpa only [sub_sub_sub_cancel_right,mul_sub] using dvd_sub hl hk

lemma inverse_drop (ψ : AddChar F ℂ) {G Q R U : F[X]}
    (hg : G.Monic) (hq : Q.Monic) (hc : IsCoprime (R*U) (G*Q))
    (h t : F[X]) :
    residueChar F ψ (G*Q) (-(G*h*t)*polyModInv (G*Q) (R*U)) =
      residueChar F ψ Q ((-h*polyModInv Q R)*t*polyModInv Q U) := by
  obtain ⟨hr,hu⟩ := IsCoprime.mul_left_iff.mp (IsCoprime.mul_right_iff.mp hc).2
  rw [show -(G*h*t)*polyModInv (G*Q) (R*U) = G*((-h*t)*polyModInv (G*Q) (R*U)) by ring,
    char_scale ψ hg hq]
  apply OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ hq
  rw [show -h*polyModInv Q R*t*polyModInv Q U =
    (-h*t)*(polyModInv Q R*polyModInv Q U) by ring, ← mul_sub]
  exact dvd_mul_of_dvd_right (split_inverse hr hu hc) _

variable [Fintype F]

def opposite (ψ : AddChar F ℂ) (H : ℕ) (slope : F) (Q w U : F[X]) : ℂ :=
  if IsCoprime U Q then
    ∑ t ∈ frequencies F H,
      ψ (slope*t.val.coeff (H-1)) * residueChar F ψ Q (w*t.val*polyModInv Q U)
  else 0

theorem reflect_column {n H : ℕ} (hH : 0 < H) (ψ : AddChar F ℂ)
    {G Q R U h : F[X]} (hg : G.Monic) (hq : Q.Monic)
    (hr : R.Monic) (hu : U.Monic) (hc : IsCoprime R (G*Q)) (hu' : IsCoprime U G)
    (hd : (R*U).natDegree + (G*Q).natDegree = n+H) (hh : (G*h).natDegree ≤ n) :
    column ψ H (G*h) (R*U) (G*Q) =
      opposite ψ H ((G*h).coeff n-1) Q (-h*polyModInv Q R) U := by
  have hiff : IsCoprime (G*Q) (R*U) ↔ IsCoprime U Q := by
    rw [IsCoprime.mul_right_iff, and_iff_right hc.symm]
    exact ⟨fun h => (IsCoprime.mul_right_iff.mp h.symm).2, fun h => (hu'.mul_right h).symm⟩
  unfold column opposite
  rw [hiff]
  split
  next hc' =>
    refine sum_congr rfl fun t _ => ?_
    have hcop := hiff.mpr hc'
    have hdeg : (R*U*(G*Q)).natDegree = n+H := by
      rw [(hr.mul hu).natDegree_mul (hg.mul hq),hd]
    rw [reciprocity ψ (hr.mul hu) (hg.mul hq) hcop, top_phase ψ hH
      ((hr.mul hu).mul (hg.mul hq)) hdeg hh, inverse_drop ψ hg hq hcop.symm,
      ← mul_assoc, ← ψ.map_add_eq_mul]
    congr 2
    ring
  rfl

end
end FruitG1Affine.Dispersion
end

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin
open OddTwin.Char3Prop26Closure

noncomputable section
namespace FruitG1Affine.Dispersion

variable {F : Type} [Field F] [Fintype F]

def delta (P R t t' : F[X]) : F[X] := t*R-t'*P

def signs (ψ : AddChar F ℂ) {H : ℕ} (t t' : V F H) : ℂ :=
  ψ (-(t.val.coeff (H-1))) * conj (ψ (-(t'.val.coeff (H-1))))

lemma norm_signs (ψ : AddChar F ℂ) {H : ℕ} (t t' : V F H) :
    ‖signs ψ t t'‖ = 1 := by
  rw [signs,norm_mul,Complex.norm_conj,norm_addChar_eq_one,norm_addChar_eq_one,one_mul]

lemma common_unit (B P R A : F[X]) :
    IsCoprime B (P*R*A) ↔ IsCoprime B (P*A) ∧ IsCoprime B (R*A) := by
  simp only [IsCoprime.mul_right_iff]
  tauto

lemma column_pair {P R A : F[X]} (hp : P.Monic) (hr : R.Monic) (ha : A.Monic)
    (ψ : AddChar F ℂ) (H : ℕ) (h B : F[X]) :
    column ψ H h (P*A) B * conj (column ψ H h (R*A) B) =
    ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H, signs ψ t t' *
      (if IsCoprime B (P*R*A) then
        residueChar F ψ (P*R*A) (h * delta P R t.val t'.val * polyModInv (P*R*A) B)
      else 0) := by
  unfold column
  by_cases hc : IsCoprime B (P*R*A)
  · obtain ⟨h₁,h₂⟩ := (common_unit B P R A).mp hc
    simp only [hc,h₁,h₂,ite_true,map_sum,map_mul,sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun t _ => sum_congr rfl fun t' _ => ?_
    rw [signs,delta,← pair_phase ψ hp hr ha hc]
    ring
  · have hneg := mt (common_unit B P R A).mpr hc
    rw [not_and_or] at hneg
    rcases hneg with h1 | h2
    · simp [hc,h1]
    · simp [hc,h2]

def pairComplete (ψ : AddChar F ℂ) (H j : ℕ) (P R A h : F[X]) : ℂ :=
  ∑ t ∈ frequencies F H, ∑ t' ∈ frequencies F H, signs ψ t t' *
    completeSum ψ j (P*R*A) (h * delta P R t.val t'.val)

lemma pair_monic {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {P R A : F[X]} (hp : P.Monic) (hr : R.Monic) (ha : A.Monic)
    {v j : ℕ} (hv : v < (P*R*A).natDegree) (hj : (P*R*A).natDegree-v = j)
    (H : ℕ) (h : F[X]) :
    (∑ B : M F v, column ψ H h (P*A) B.val * conj (column ψ H h (R*A) B.val)) =
      ((Fintype.card F:ℂ)^j)⁻¹ * pairComplete ψ H j P R A h := by
  simp_rw [column_pair hp hr ha]
  rw [sum_comm,pairComplete,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun t' _ => ?_
  rw [← mul_sum,← sum_filter,complete_monic hψ ((hp.mul hr).mul ha) hv hj,mul_left_comm]

omit [Fintype F] in
lemma delta_unit {P R : F[X]} (hp : Irreducible P) (hr : Irreducible R)
    (hpr : IsCoprime P R) {H : ℕ} (hz : H ≤ P.natDegree) (hz' : H ≤ R.natDegree)
    {t t' : V F H} (ht : t.val ≠ 0) (ht' : t'.val ≠ 0) :
    IsCoprime (delta P R t.val t'.val) (P*R) := by
  have hlt (x : V F H) (hx : x.val ≠ 0) : x.val.natDegree < H := by
    have h := mem_degreeLT.mp x.property
    rwa [degree_eq_natDegree hx,Nat.cast_lt] at h
  have hc : IsCoprime P t.val := hp.coprime_iff_not_dvd.mpr
    fun hd => (hlt t ht).not_ge (hz.trans (natDegree_le_of_dvd hd ht))
  have hc' : IsCoprime R t'.val := hr.coprime_iff_not_dvd.mpr
    fun hd => (hlt t' ht').not_ge (hz'.trans (natDegree_le_of_dvd hd ht'))
  refine IsCoprime.mul_right ?_ ?_
  · apply IsCoprime.symm
    rw [hp.coprime_iff_not_dvd,delta,dvd_sub_left (dvd_mul_left P t'.val)]
    exact hp.coprime_iff_not_dvd.mp (hc.mul_right hpr)
  · apply IsCoprime.symm
    rw [hr.coprime_iff_not_dvd,delta,dvd_sub_right (dvd_mul_left R t.val)]
    exact hr.coprime_iff_not_dvd.mp (hc'.mul_right hpr.symm)

end FruitG1Affine.Dispersion
end
end

section
open scoped Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid OddTwin OddTwin.AsymmetricRough
open Conjectures.Goldbach.DswProp26Bridge FruitG1Affine.Average

namespace FruitG1Affine.Dispersion
noncomputable section

variable {F : Type} [Field F] [Fintype F]

lemma layer_exists {r : ℝ} {n R y : ℕ} {A : M F R} {h : F[X]}
    (hR : 0 < R) (hy : (y:ℝ) < r*n) :
    (A ∈ A0Good F R y h ∧ Even (normalizedFactors A.val).card ∧
      ∀ P ∈ normalizedFactors A.val, r*n ≤ (P.natDegree : ℝ)) ↔
    ∃ z ∈ levels r n R, A ∈ layer R z h := by
  have hm := A.property.1
  constructor
  · rintro ⟨hA,he,hmin⟩
    obtain ⟨hs,_,hc⟩ := (mem_filter.mp hA).2
    have hn : (factorSet A.val).Nonempty := by
      by_contra hn
      have hnf : normalizedFactors A.val = 0 := by
        by_contra h'
        obtain ⟨P,hP⟩ := Multiset.exists_mem_of_ne_zero h'
        exact hn ⟨P,Multiset.mem_toFinset.mpr hP⟩
      have hd := degree_factors hm
      rw [hnf,Multiset.map_zero,Multiset.sum_zero,A.property.2] at hd
      exact hR.ne hd
    obtain ⟨P,hP,hsmall⟩ := exists_min_image (factorSet A.val) natDegree hn
    obtain ⟨hp,hpm,hpa⟩ := (mem_factorSet hm.ne_zero).mp hP
    have hl : A ∈ layer R P.natDegree h := by
      refine mem_filter.mpr ⟨mem_univ _, ⟨hs,hc,he,?_⟩,⟨P,hpm,rfl⟩,?_⟩
      · exact fun Q hQ => hsmall Q (Multiset.mem_toFinset.mpr hQ)
      · exact mem_filter.mpr ⟨mem_univ _,hp,hpa⟩
    have he' := layer_le hl
    exact ⟨P.natDegree,mem_filter.mpr ⟨mem_range.mpr (by omega),
      hmin P (Multiset.mem_toFinset.mp hP),he'⟩,hl⟩
  · rintro ⟨z,hz,hl⟩
    obtain ⟨hs,hc,he,hmn⟩ := (mem_filter.mp hl).2.1
    have hr := (mem_filter.mp hz).2.1
    refine ⟨mem_filter.mpr ⟨mem_univ _,hs,?_,hc⟩,he,fun P hP =>
      hr.trans (by exact_mod_cast hmn P hP)⟩
    intro P hp hpa
    obtain ⟨hm',hi,hd⟩ := mem_smallPrimes.mp hp
    have hd' := (hmn P ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mpr
      ⟨hi,hm',hpa⟩)).trans hd
    exact (hy.trans_le hr).not_ge (by exact_mod_cast hd')

theorem sum_layers {r : ℝ} {n R y : ℕ} (hR : 0 < R) (hy : (y:ℝ) < r*n)
    (h : F[X]) (f : F[X] → ℂ) :
    (∑ A ∈ A0Good F R y h, evenWeight r n A.val * f A.val) =
      ∑ z ∈ levels r n R, ∑ A ∈ layer R z h, f A.val := by
  let S := fun A : M F R => A ∈ A0Good F R y h ∧ Even (normalizedFactors A.val).card ∧
    ∀ P ∈ normalizedFactors A.val, r*n ≤ (P.natDegree : ℝ)
  have he (A : M F R) :
      evenWeight r n A.val =
      if Even (normalizedFactors A.val).card ∧
          ∀ P ∈ normalizedFactors A.val, r*n ≤ (P.natDegree : ℝ) then 1 else 0 := by
    simp [evenWeight, parityCut, Multiset.mem_map]
    split <;> simp
  have hl :
      (∑ A ∈ A0Good F R y h, evenWeight r n A.val * f A.val) =
        ∑ A : M F R, if S A then f A.val else 0 := by
    rw [← sum_filter, show (univ.filter S) =
      (A0Good F R y h).filter (fun A => Even (normalizedFactors A.val).card ∧
        ∀ P ∈ normalizedFactors A.val, r*n ≤ (P.natDegree : ℝ)) by
          ext A; simp [S]]
    rw [sum_filter]
    exact sum_congr rfl fun A _ => by rw [he,ite_mul,one_mul,zero_mul]
  rw [hl]
  simp only [layer, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  have hiff : S A ↔ ∃ z ∈ levels r n R, A ∈ layer R z h := layer_exists hR hy
  by_cases hs : S A
  · obtain ⟨z,hz,hA⟩ := hiff.mp hs
    rw [ite_eq_left hs,sum_eq_single_of_mem z hz,ite_eq_left (mem_filter.mp hA).2]
    exact fun w _ hne => ite_eq_right fun hw =>
      hne (layer_unique (mem_filter.mpr ⟨mem_univ _,hw⟩) hA)
  · rw [ite_eq_right hs]
    exact (sum_eq_zero fun z hz => ite_eq_right fun hA =>
      hs (hiff.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,hA⟩⟩)).symm

theorem sum_tags (R z : ℕ) (h : F[X]) (f : F[X] → ℂ) :
    (∑ A ∈ layer R z h, f A.val) =
      ∑ P ∈ primes z h, ∑ A ∈ (univ : Finset (M F R)).filter
        (fun A => group z h A.val ∧ P.val ∣ A.val), ((tags z A.val).card:ℂ)⁻¹ * f A.val := by
  simp only [layer,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_filter]
  by_cases hg : group z h A.val
  · have eq : (primes z h).filter (fun P => group z h A.val ∧ P.val ∣ A.val) =
        tags z A.val := by
      ext P
      simp only [primes,tags,mem_filter,mem_univ,true_and,hg]
      constructor
      · exact fun hv => ⟨hv.1.1,hv.2⟩
      rintro ⟨hp,hd⟩
      obtain ⟨U,he⟩ := hd
      have hc := hg.2.1
      rw [he] at hc
      exact ⟨⟨hp,(IsCoprime.mul_left_iff.mp hc).1⟩,⟨U,he⟩⟩
    rw [eq, sum_const, nsmul_eq_mul]
    by_cases hn : (tags z A.val).Nonempty
    · have hn' : ((tags z A.val).card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne'
      rw [ite_eq_left ⟨hg,hn⟩,← mul_assoc,mul_inv_cancel₀ hn',one_mul]
    · rw [ite_eq_right (fun hh => hn hh.2),not_nonempty_iff_eq_empty.mp hn,card_empty,
        Nat.cast_zero,zero_mul]
  · simp [hg]

lemma sum_with_prime {R z : ℕ} (hz : z ≤ R) (h : F[X]) (f : F[X] → ℂ)
    (P : M F z) (hp : P ∈ primes z h) :
    (∑ A ∈ (univ : Finset (M F R)).filter
        (fun A => group z h A.val ∧ P.val ∣ A.val), ((tags z A.val).card:ℂ)⁻¹ * f A.val) =
      ∑ U ∈ (tails z (R-z) h).filter (fun U => ¬P.val ∣ U.val),
        multiplicity z U.val * f (P.val*U.val) := by
  obtain ⟨hir,hcop⟩ := (mem_filter.mp hp).2
  let mulP : M F (R-z) → M F R := fun U =>
    ⟨P.val*U.val,P.property.1.mul U.property.1,
      by rw [P.property.1.natDegree_mul U.property.1,P.property.2,U.property.2];omega⟩
  symm
  refine sum_bij (fun U _ => mulP U) ?_ ?_ ?_ ?_
  · intro U hU
    obtain ⟨hr,hnu⟩ := mem_filter.mp hU
    exact mem_filter.mpr ⟨mem_univ _,
      (group_mul P.property.1 hir P.property.2 U.property.1).mpr
        ⟨hcop,(mem_filter.mp hr).2,hnu⟩,dvd_mul_right _ _⟩
  · intro U _ V _ he
    exact Subtype.ext (mul_left_cancel₀ P.property.1.ne_zero (congrArg Subtype.val he))
  · intro A hA
    obtain ⟨hg,U,hu⟩ := (mem_filter.mp hA).2
    have hm : U.Monic := by
      have he := A.property.1.leadingCoeff
      rw [hu,leadingCoeff_mul,P.property.1.leadingCoeff,one_mul] at he
      exact he
    have hd := A.property.2
    rw [hu,P.property.1.natDegree_mul hm,P.property.2] at hd
    rw [hu] at hg
    obtain ⟨_,hr,hnu⟩ := (group_mul P.property.1 hir P.property.2 hm).mp hg
    refine ⟨⟨U,hm,by omega⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,hnu⟩,?_⟩
    exact Subtype.ext hu.symm
  · intro U hU
    exact congrArg (fun x : ℂ => x * f (P.val*U.val))
      (multiplicity_eq P hir U.property.1 (mem_filter.mp hU).2).symm

def slice (R z : ℕ) (h : F[X]) (f : F[X] → ℂ) : ℂ :=
  ∑ P ∈ primes z h, ∑ U ∈ (tails z (R-z) h).filter (fun U => ¬P.val ∣ U.val),
    multiplicity z U.val * f (P.val*U.val)

theorem split_by_prime {r : ℝ} {n R y : ℕ} (hR : 0 < R) (hy : (y:ℝ) < r*n)
    (h : F[X]) (f : F[X] → ℂ) :
    (∑ A ∈ A0Good F R y h, evenWeight r n A.val * f A.val) =
      ∑ z ∈ levels r n R, slice R z h f := by
  rw [sum_layers hR hy]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_tags]
  exact sum_congr rfl fun P hP =>
    sum_with_prime (by have := (mem_filter.mp hz).2.2; omega) h f P hP

end
end FruitG1Affine.Dispersion
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin
open Conjectures.Goldbach.DswProp26Analytic

noncomputable section
namespace FruitG1Affine.Dispersion

variable {F : Type} [Field F] [Fintype F]

lemma progression_count {m v : ℕ} (hv : m ≤ v) {Q h : F[X]}
    (hm : Q.Monic) (hd : Q.natDegree = m) (hh : IsCoprime h Q) (J : F[X]) :
    (∑ B : M F v, if Q ∣ B.val*J-h then (1:ℝ) else 0) ≤ (Fintype.card F:ℝ)^(v-m) := by
  by_cases hc : IsCoprime J Q
  · have hcard := card_M_congr_of_le hv (w := h) ⟨hm,hd⟩ hc
    simp_rw [mul_comm _ J]
    rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one,hcard,Nat.cast_pow]
  have hnone (B : M F v) : ¬ Q ∣ B.val*J-h := by
    rintro ⟨k,hk⟩
    obtain ⟨a,b,hab⟩ := hh
    apply hc
    exact ⟨a*B.val,b-a*k,by linear_combination hab + a*hk⟩
  simp only [hnone, ite_false,sum_const_zero]
  positivity

lemma column_l1 {H d v : ℕ} (hH : 0 < H) (hv : d+H ≤ v)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {Q h : F[X]}
    (hm : Q.Monic) (hd : Q.natDegree = d+H) (hh : IsCoprime h Q) :
    (∑ B : M F v, ‖column ψ H h Q B.val‖) ≤ 2 * (Fintype.card F:ℝ)^v := by
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let cnt := fun (B : M F v) (J : M F d) =>
    if Q ∣ B.val*J.val-h then (1:ℝ) else 0
  have hs (B : M F v) : ‖column ψ H h Q B.val‖ ≤ q^H * ∑ J, cnt B J + 1 := by
    have he := column_complete hH hψ hm hd hh B.val
    rw [← sub_eq_iff_eq_add'.mpr he]
    apply (norm_sub_le _ _).trans
    refine add_le_add ?_ ?_
    · rw [norm_mul,norm_pow,Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (pow_pos hq H).le
      refine (norm_sum_le _ _).trans (sum_le_sum fun J _ => ?_)
      unfold cnt
      split <;> simp
    · split <;> simp
  have hcnt : (∑ B : M F v, ∑ J, cnt B J) ≤ q^d * q^(v-(d+H)) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _J : M F d, q^(v-(d+H)) :=
        sum_le_sum fun J _ => progression_count hv hm hd hh J.val
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,card_M,Nat.cast_pow]
  apply (sum_le_sum (fun B _ => hs B)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,card_M,Nat.cast_pow,mul_one]
  change q^H * (∑ B : M F v, ∑ J, cnt B J) + q^v ≤ 2*q^v
  apply (add_le_add (mul_le_mul_of_nonneg_left hcnt (pow_pos hq H).le) le_rfl).trans
  rw [← mul_assoc,← pow_add,← pow_add,show H+d+(v-(d+H)) = v by omega]
  change q^v+q^v ≤ 2*q^v
  exact le_of_eq (two_mul _).symm

theorem column_l2 {H d v : ℕ} (hH : 0 < H) (hv : d+H ≤ v)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {Q h : F[X]}
    (hm : Q.Monic) (hd : Q.natDegree = d+H) (hh : IsCoprime h Q) :
    (∑ B : M F v, ‖column ψ H h Q B.val‖^2) ≤ 2 * (Fintype.card F:ℝ)^(v+H) := by
  rw [pow_add, ← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (column_l1 hH hv hψ hm hd hh) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun B _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (column_norm ψ H h Q B.val) (norm_nonneg _)

end FruitG1Affine.Dispersion
end
end

section
open scoped Classical Polynomial
open Polynomial Finset Filter OddTwin
open FruitG1Affine.Reduction FruitG1Affine.Average

noncomputable section
namespace FruitG1Affine.Dispersion

variable {F : Type} [Field F]

structure Cell (n z Y H c : ℕ) (W T h : F[X]) (u v η r : ℝ) : Prop where
  pos : 0 < n
  freq : 0 < H
  order : z ≤ Y
  low : r*n ≤ (z:ℝ)
  one : ((T.natDegree+c:ℕ):ℝ) = (1-u)*n
  two : ((z+Y:ℕ):ℝ) = (1-v)*n
  rel : z+Y+W.natDegree+(T.natDegree+c) = n+H
  width : (W.natDegree:ℝ) ≤ η*n
  height : (T.natDegree:ℝ) ≤ η*n
  shift : h ≠ 0
  degree : h.natDegree ≤ n
  left : W.Monic
  right : T.Monic
  square : Squarefree W
  unit : IsCoprime h W
  units : IsCoprime T W

namespace Cell
variable {n z Y H c : ℕ} {W T h : F[X]} {u v η r : ℝ}

lemma frequency (s : Cell n z Y H c W T h u v η r) :
    (H:ℝ) = (1-u-v)*n+W.natDegree := by
  have hd : (z:ℝ)+Y+W.natDegree+(T.natDegree+c:ℝ) = n+H := by exact_mod_cast s.rel
  have h1 := s.one
  have h2 := s.two
  push_cast at h1 h2
  linarith

lemma short (s : Cell n z Y H c W T h u v η r) {δ : ℝ}
    (hδ : 1-u-v+η+δ ≤ r) : (H:ℝ)+δ*n ≤ z := by
  rw [s.frequency]
  have h := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n (α := ℝ))
  linarith [s.low,s.width]

lemma complete (s : Cell n z Y H c W T h u v η r)
    (huv : u+η ≤ v) : z+Y+W.natDegree ≤ T.natDegree+c := by
  have h := mul_le_mul_of_nonneg_right huv (Nat.cast_nonneg n (α := ℝ))
  have h' : ((z+Y+W.natDegree:ℕ):ℝ) ≤ ((T.natDegree+c:ℕ):ℝ) := by
    rw [s.one,Nat.cast_add,s.two]
    linarith [s.width]
  exact_mod_cast h'

lemma shrink {η' : ℝ} (s : Cell n z Y H c W T h u v η r) (hη : η ≤ η') :
    Cell n z Y H c W T h u v η' r := by
  have hr := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg n (α := ℝ))
  exact {s with width := s.width.trans hr, height := s.height.trans hr}

end Cell

variable [Fintype F]

lemma from_marks {n i d c H z : ℕ} {s : Fˣ} {h W T : F[X]} {η r : ℝ}
    (hn : 0 < n) (hi : i ≤ n) (hh : Good n s h)
    (hz : 2*z ≤ n-i) (hl : r*n ≤ (z:ℝ))
    (hw : W.Monic) (ht : T.Monic) (hw' : (W.natDegree:ℝ) ≤ η*n)
    (ht' : (T.natDegree:ℝ) ≤ η*n) (hc : T.natDegree+d+c = n)
    (hH : 0 < H) (hm : n-i+W.natDegree = d+H)
    (hsq : Squarefree W) (hhw : IsCoprime h W) (htw : IsCoprime T W) :
    Cell n z (n-i-z) H c W T h ((d:ℝ)/n) ((i:ℝ)/n) η r := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc' : (T.natDegree:ℝ)+d+c = n := by exact_mod_cast hc
  refine ⟨hn,hH,by omega,hl,?_,?_,by omega,hw',ht',hh.1,hh.degree,hw,ht,hsq,hhw,htw⟩
  · rw [Nat.cast_add,sub_mul,div_mul_cancel₀ _ hpos.ne',one_mul]
    linarith
  · rw [show z+(n-i-z) = n-i by omega, Nat.cast_sub hi,sub_mul,
      div_mul_cancel₀ _ hpos.ne',one_mul]

end FruitG1Affine.Dispersion
end
end

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin
open OddTwin.Char3Prop26Final
open FruitG1Affine.Average

namespace FruitG1Affine.Dispersion
noncomputable section

variable {F : Type} [Field F] [Fintype F]

def broad (z Y : ℕ) (h : F[X]) (f : F[X] → ℂ) : ℂ :=
  ∑ P ∈ primes z h, ∑ U ∈ tails z Y h, multiplicity z U.val * f (P.val*U.val)

theorem remove_repeat {z Y : ℕ} (hz : z ≤ Y) (h : F[X]) (f : F[X] → ℂ)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ Q, ‖f Q‖ ≤ L) :
    ‖slice (z+Y) z h f - broad z Y h f‖ ≤ (Fintype.card F:ℝ)^Y * L := by
  rw [norm_sub_rev, slice,broad,Nat.add_sub_cancel_left,← sum_sub_distrib]
  rw [show (Fintype.card F:ℝ)^Y * L =
    (Fintype.card F:ℝ)^z * ((Fintype.card F:ℝ)^(Y-z) * L)
    by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hz]]
  refine sum_monic _ _ (by positivity) fun P _ => ?_
  have hadd := sum_filter_add_sum_filter_not (tails z Y h)
    (fun U => P.val ∣ U.val) (fun U => multiplicity z U.val * f (P.val*U.val))
  rw [← hadd,add_sub_cancel_right]
  refine sum_multiples hz P _ _ hL fun U _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_multiplicity _ _)).trans (hf _)

def response (ψ : AddChar F ℂ) (z H : ℕ) (W h U B : F[X]) : ℂ :=
  ∑ P ∈ primes z h, column ψ H h (P.val*U*W) B

def amplitude (ψ : AddChar F ℂ) (z Y H c : ℕ) (W T h : F[X]) : ℂ :=
  broad z Y h (fun A => wave ψ H c (A*W) T h)

lemma as_response (ψ : AddChar F ℂ) (z Y H c : ℕ) (W T h : F[X]) :
    amplitude ψ z Y H c W T h =
      ∑ p ∈ tails z Y h ×ˢ (univ : Finset (M F c)),
        (multiplicity z p.1.val * (OddTwin.moebius F p.2.val : ℂ)) *
          response ψ z H W h p.1.val (T*p.2.val) := by
  unfold amplitude broad wave response
  rw [sum_product,sum_comm]
  refine sum_congr rfl fun U _ => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun B _ => sum_congr rfl fun P _ => by simp only [mul_assoc]

def energy (ψ : AddChar F ℂ) (z Y H V₀ : ℕ) (W h : F[X]) : ℝ :=
  ∑ U ∈ (univ : Finset (M F Y)).filter (fun U => IsCoprime U.val (h*W)),
    ∑ B : M F V₀, ‖response ψ z H W h U.val B.val‖^2

lemma sum_monic_expand {c : ℕ} {T : F[X]} (hm : T.Monic)
    (f : F[X] → ℝ) (hp : ∀ p, 0 ≤ f p) :
    (∑ C : M F c, f (T*C.val)) ≤
      ∑ B : M F (T.natDegree+c), f B.val := by
  let embedding : M F c → M F (T.natDegree+c) := fun C =>
    ⟨T*C.val,hm.mul C.property.1,by rw [hm.natDegree_mul C.property.1,C.property.2]⟩
  have hinj : Function.Injective embedding := by
    intro x y he
    exact Subtype.ext (mul_left_cancel₀ hm.ne_zero (congrArg Subtype.val he))
  have h := sum_le_sum_of_subset_of_nonneg (f := fun B : M F (T.natDegree+c) => f B.val)
    (subset_univ (univ.image embedding)) (fun B _ _ => hp B.val)
  rw [sum_image hinj.injOn] at h
  exact h

lemma large_energy (ψ : AddChar F ℂ) (z Y H c : ℕ) {W T h : F[X]}
    (hm : T.Monic) (hc : ∀ U ∈ tails z Y h, IsCoprime U.val W) :
    (∑ p ∈ tails z Y h ×ˢ (univ : Finset (M F c)),
      ‖response ψ z H W h p.1.val (T*p.2.val)‖^2) ≤
      energy ψ z Y H (T.natDegree+c) W h := by
  have hs : tails z Y h ⊆ (univ : Finset (M F Y)).filter
      (fun U => IsCoprime U.val (h*W)) := by
    intro U hU
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hU).2.2.1.mul_right (hc U hU)⟩
  rw [energy, sum_product]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  exact sum_le_sum fun U _ => sum_monic_expand (c := c) hm
    (fun x => ‖response ψ z H W h U.val x‖^2) (fun _ => sq_nonneg _)

theorem square_bound (ψ : AddChar F ℂ) (z Y H c : ℕ) {W T h : F[X]}
    (hm : T.Monic) (hc : ∀ U ∈ tails z Y h, IsCoprime U.val W) :
    ‖amplitude ψ z Y H c W T h‖^2 ≤
      (Fintype.card F:ℝ)^(Y+c) * energy ψ z Y H (T.natDegree+c) W h := by
  have hweight (p : M F Y × M F c) (_ : p ∈ tails z Y h ×ˢ (univ : Finset (M F c))) :
      ‖multiplicity z p.1.val * (OddTwin.moebius F p.2.val : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_multiplicity _ _)).trans
      (norm_moebius_le_one _)
  rw [as_response]
  apply (weighted_cauchy _ _ _ hweight).trans
  refine mul_le_mul ?_ (large_energy ψ z Y H c hm hc) (by positivity) (by positivity)
  rw [card_product,card_univ,card_M,Nat.cast_mul,Nat.cast_pow,pow_add]
  have ht := card_le_univ (tails z Y h)
  rw [card_M] at ht
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

end
end FruitG1Affine.Dispersion
end

section
open scoped Classical Polynomial
open Polynomial Finset Filter OddTwin
open FruitG1Affine.Reduction FruitG1Affine.Average

noncomputable section
namespace FruitG1Affine.Dispersion

variable {F : Type} [Field F] [Fintype F]

def AmplitudeBound (ψ : AddChar F ℂ) (r a b l e : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
    ∀ u v : ℝ, a ≤ u+η → u < b → v ∈ Set.Ico l e →
      ∀ (z Y H c : ℕ) (W T h : F[X]), Cell n z Y H c W T h u v η r →
        ‖amplitude ψ z Y H c W T h‖ ≤
          (Fintype.card F:ℝ)^(-η*(n:ℝ)) * (Fintype.card F:ℝ)^(z+Y+c)

lemma slice_bound {n z Y H c : ℕ} {W T h : F[X]} {u v θ r : ℝ}
    (hs : Cell n z Y H c W T h u v θ r) (ψ : AddChar F ℂ)
    (hshort : 1-u-v+θ+2*θ ≤ r)
    (hb : ‖amplitude ψ z Y H c W T h‖ ≤
      (Fintype.card F:ℝ)^(-2*θ*(n:ℝ)) * (Fintype.card F:ℝ)^(z+Y+c)) :
    ‖slice (z+Y) z h (fun A => wave ψ H c (A*W) T h)‖ ≤
      2*((Fintype.card F:ℝ)^(-2*θ*(n:ℝ)) * (Fintype.card F:ℝ)^(z+Y+c)) := by
  let q : ℝ := Fintype.card F
  have hq : 1 ≤ q := by
    unfold q
    exact_mod_cast (show 1 ≤ Fintype.card F from Fintype.card_pos)
  have hp : 0 < q := zero_lt_one.trans_le hq
  have hd := remove_repeat hs.order h (fun A => wave ψ H c (A*W) T h)
    (L := q^(c+H)) (by positivity) (fun A => wave_norm ψ H c (A*W) T h)
  rw [two_mul]
  apply (norm_le_norm_sub_add _ (amplitude ψ z Y H c W T h)).trans
  refine add_le_add (hd.trans ?_) hb
  change q^Y * q^(c+H) ≤ q^(-2*θ*(n:ℝ)) * q^(z+Y+c)
  rw [← pow_add, ← Real.rpow_natCast q (Y+(c+H)),
    ← Real.rpow_natCast q (z+Y+c), ← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hq
  push_cast
  linarith [hs.short hshort]

lemma sum_small {ι : Type} (S : Finset ι) {n : ℕ} (hS : S.card ≤ n+1)
    (hn : 0 < n) {q θ L : ℝ} (hq : 1 < q) (hL : 0 ≤ L)
    (h0 : 4*(n:ℝ) ≤ q^(θ*(n:ℝ))) (f : ι → ℂ)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ 2*(q^(-2*θ*(n:ℝ))*L)) :
    ‖∑ i ∈ S, f i‖ ≤ q^(-θ*(n:ℝ))*L := by
  have hp := zero_lt_one.trans hq
  have hs' : (S.card:ℝ) ≤ n+1 := by exact_mod_cast hS
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : (S.card:ℝ)*2 ≤ q^(θ*(n:ℝ)) := by linarith
  apply (sum_tame S f _ hf).trans
  rw [← mul_assoc, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (Real.rpow_pos_of_pos hp _).le) hL).trans_eq
  rw [← Real.rpow_add hp]
  congr 2
  ring

theorem wave_ready {ψ : AddChar F ℂ} {r a b l e : ℝ}
    (hr : 0 < r) (he : e < 1) (hgap : 1-a-l < r)
    (hb : AmplitudeBound ψ r a b l e) : WaveReady ψ r a b l e := by
  obtain ⟨η,hη,hbound⟩ := hb
  let θ := min (η/2) (min (r/2) ((r+a+l-1)/4))
  have hθ : 0 < θ := lt_min (half_pos hη) (lt_min (half_pos hr) (by linarith))
  have hθη : 2*θ ≤ η := by linarith [show θ ≤ η/2 from min_le_left _ _]
  have hθr : θ < r := by
    have ht : θ ≤ r/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hθg : θ ≤ (r+a+l-1)/4 := (min_le_right _ _).trans (min_le_right _ _)
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by
    unfold q
    exact_mod_cast (show 1 < Fintype.card F from Fintype.one_lt_card)
  refine ⟨θ,hθ,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 1,eventually_linear hq hθ 4] with n hb hn hc
  intro s h hg i j hv hu y d c H hy hd hj W T hw ht hw' ht' hsum hH hm hsq hhw htw _
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi : i < n := by
    have ht := (div_lt_iff₀ hn0).mp (hv.2.trans he)
    rw [one_mul] at ht
    exact_mod_cast ht
  have hya : (y:ℝ) < r*n := hy.trans_lt (mul_lt_mul_of_pos_right hθr hn0)
  have ha : a ≤ (d:ℝ)/n + θ := by
    have h1 := (le_div_iff₀ hn0).mp hu.1
    rw [← sub_le_iff_le_add,le_div_iff₀ hn0]
    linarith
  have hd' := div_le_div_of_nonneg_right (show (d:ℝ) ≤ j by exact_mod_cast hd) hn0.le
  have hue : (d:ℝ)/n < b := hd'.trans_lt hu.2
  rw [meanWave,split_by_prime (Nat.sub_pos_of_lt hi) hya h (fun A => wave ψ H c (A*W) T h)]
  have hcard : (levels r n (n-i)).card ≤ n+1 :=
    (card_filter_le _ _).trans (by rw [card_range]; omega)
  refine sum_small _ hcard hn hq (L := q^(n-i+c)) (by positivity) hc.le
    (fun z => slice (n-i) z h (fun A => wave ψ H c (A*W) T h)) fun z hz => ?_
  obtain ⟨hl,hz'⟩ := (mem_filter.mp hz).2
  have hcell := from_marks hn hi.le hg hz' hl hw ht hw' ht' hsum hH hm hsq hhw htw
  have hmain := hb ((d:ℝ)/n) ((i:ℝ)/n) (by linarith) hue hv _ _ _ _ _ _ _
    (hcell.shrink (by linarith))
  have hcut : 1-(d:ℝ)/n-(i:ℝ)/n+θ+2*θ ≤ r := by linarith [hv.1]
  have hampl : ‖amplitude ψ z (n-i-z) H c W T h‖ ≤
      q^(-2*θ*(n:ℝ))*q^(z+(n-i-z)+c) := by
    apply hmain.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hq.le
      (mul_le_mul_of_nonneg_right (by linarith) hn0.le)
  have hsl := slice_bound hcell ψ hcut hampl
  rw [show z+(n-i-z) = n-i by omega] at hsl
  exact hsl

end FruitG1Affine.Dispersion
end
end

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin

noncomputable section
namespace FruitG1Affine.Dispersion

lemma split_square {ι J : Type} (S : Finset ι) (T : Finset J) (f : ι → J → ℂ) :
    (∑ i ∈ S, ‖∑ j ∈ T, f i j‖^2) =
      (∑ j ∈ T, ∑ i ∈ S, ‖f i j‖^2) +
        (∑ j ∈ T, ∑ k ∈ T.erase j, ∑ i ∈ S, f i j * conj (f i k)).re := by
  have he (x : ℂ) : ‖x‖^2 = (x * conj x).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp_rw [he]
  simp only [map_sum,sum_mul]
  simp only [mul_sum,Complex.re_sum]
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  exact (add_sum_erase T _ hj).symm

variable {F : Type} [Field F] [Fintype F]

def allU (Y : ℕ) (h W : F[X]) : Finset (M F Y) :=
  univ.filter (fun U => IsCoprime U.val (h*W))

def off (ψ : AddChar F ℂ) (z Y H j : ℕ) (W h : F[X]) : ℂ :=
  ∑ P ∈ primes z h, ∑ R ∈ (primes z h).erase P,
    ∑ U ∈ allU Y h W, pairComplete ψ H j P.val R.val (U.val*W) h

def partEnergy (ψ : AddChar F ℂ) (z Y H v : ℕ) (W h : F[X]) : ℝ :=
  ∑ U ∈ allU Y h W, ∑ P ∈ primes z h,
    ∑ B : M F v, ‖column ψ H h (P.val * (U.val*W)) B.val‖^2

lemma same_bound {z Y H v d : ℕ} {W h : F[X]} (hw : W.Monic)
    (hhw : IsCoprime h W) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (hm : z+Y+W.natDegree = d+H) (hH : 0 < H) (hv : d+H ≤ v) :
    partEnergy ψ z Y H v W h ≤ 2 * (Fintype.card F:ℝ)^(z+Y+v+H) := by
  let q : ℝ := Fintype.card F
  have hp : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hbound (U : M F Y) (hU : U ∈ allU Y h W) (P : M F z) (hP : P ∈ primes z h) :
      (∑ B : M F v, ‖column ψ H h (P.val * (U.val*W)) B.val‖^2) ≤ 2*q^(v+H) := by
    have hhu := (IsCoprime.mul_right_iff.mp (mem_filter.mp hU).2).1.symm
    have hhp := (mem_filter.mp hP).2.2.symm
    refine column_l2 hH hv hψ (P.property.1.mul (U.property.1.mul hw)) ?_
      (hhp.mul_right (hhu.mul_right hhw))
    rw [P.property.1.natDegree_mul (U.property.1.mul hw),U.property.1.natDegree_mul hw,
      P.property.2,U.property.2,← Nat.add_assoc,hm]
  unfold partEnergy
  apply (sum_le_sum (fun U hU => sum_le_sum (hbound U hU))).trans
  have hc (b : ℕ) (S : Finset (M F b)) : (S.card:ℝ) ≤ q^b := by
    have hb := card_le_univ S
    rw [card_M] at hb
    unfold q
    exact_mod_cast hb
  simp only [sum_const, nsmul_eq_mul]
  calc
    _ ≤ q^Y * (q^z * (2*q^(v+H))) := by
      exact mul_le_mul (hc _ _) (mul_le_mul_of_nonneg_right (hc _ _) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by unfold q; simp only [pow_add]; ring

lemma energy_eq {z Y H v j : ℕ} {W h : F[X]} (hw : W.Monic)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (hv : v < z+Y+W.natDegree+z) (hj : z+Y+W.natDegree+z-v = j) :
    energy ψ z Y H v W h =
      partEnergy ψ z Y H v W h +
        (((Fintype.card F:ℂ)^j)⁻¹ * off ψ z Y H j W h).re := by
  change (∑ U ∈ allU Y h W, ∑ B : M F v,
    ‖∑ P ∈ primes z h, column ψ H h (P.val*U.val*W) B.val‖^2) = _
  have hpair (U : M F Y) (P R : M F z) :
      (∑ B : M F v, column ψ H h (P.val*(U.val*W)) B.val *
         conj (column ψ H h (R.val*(U.val*W)) B.val)) =
        ((Fintype.card F:ℂ)^j)⁻¹ * pairComplete ψ H j P.val R.val (U.val*W) h := by
    have he : (P.val*R.val*(U.val*W)).natDegree = z+Y+W.natDegree+z := by
      rw [(P.property.1.mul R.property.1).natDegree_mul (U.property.1.mul hw),
        P.property.1.natDegree_mul R.property.1,U.property.1.natDegree_mul hw,
        P.property.2,R.property.2,U.property.2]
      omega
    exact pair_monic hψ P.property.1 R.property.1 (U.property.1.mul hw)
      (by rwa [he]) (by rwa [he]) H h
  have hx (U : M F Y) := split_square (univ : Finset (M F v)) (primes z h)
    (fun B P => column ψ H h (P.val*(U.val*W)) B.val)
  simp_rw [mul_assoc _ _ W,hx,hpair]
  rw [sum_add_distrib,partEnergy,off]
  congr 1
  rw [← Complex.re_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm]
  congr!

lemma energy_bound {z Y H v d j : ℕ} {W h : F[X]} (hw : W.Monic)
    (hhw : IsCoprime h W) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (hm : z+Y+W.natDegree = d+H) (hH : 0 < H) (hvd : d+H ≤ v)
    (hv : v < z+Y+W.natDegree+z) (hj : z+Y+W.natDegree+z-v = j) :
    energy ψ z Y H v W h ≤
      2 * (Fintype.card F:ℝ)^(z+Y+v+H) +
        ((Fintype.card F:ℝ)^j)⁻¹ * ‖off ψ z Y H j W h‖ := by
  rw [energy_eq hw hψ hv hj]
  apply add_le_add (same_bound hw hhw hψ hm hH hvd)
  exact (Complex.re_le_norm _).trans_eq (by
    rw [norm_mul,norm_inv,norm_pow,Complex.norm_natCast])

end FruitG1Affine.Dispersion
end
end
