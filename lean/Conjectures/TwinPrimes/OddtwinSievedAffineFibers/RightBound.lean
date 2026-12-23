import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.CuspBase
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Selberg
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.CompositeWeil
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Horizontal
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Final03
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.High
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Dispersion
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Collapse

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine CGU
open FruitG1Affine.Cusp

noncomputable section
namespace FruitG1Affine.RightBound

variable {F : Type} [Field F] [Fintype F]

abbrev Mat (F : Type) [Field F] := Matrix (Fin 2) (Fin 2) F[X]

abbrev Count (F : Type) [Field F] := Mat F → F → F → ℕ

def head (g : ℕ) (a c : F[X]) (s : RatFunc F) (z : F) : Prop :=
  qsm ((algebraMap F[X] (RatFunc F) X)^(g+1) *
    ((algebraMap F[X] (RatFunc F) a - s) / algebraMap F[X] (RatFunc F) c) -
    algebraMap F[X] (RatFunc F) (C z))

def valid (h L : F[X]) (M : Mat F) : Prop := M.det = h^2 ∧ L ∣ M 1 0

def term (ψ : AddChar F ℂ) (N : Count F) (M : Mat F) : ℂ :=
  ∑ z : F, ∑ z' : F, (N M z z' : ℂ) * ψ z * ψ (-z')

structure Expansion (ψ : AddChar F ℂ) (L h : F[X]) (g k : ℕ)
    (N : Count F) (S : Finset (Mat F)) : Prop where
  mem : ∀ M ∈ S, valid h L M
  cover : ∀ M, valid h L M → ∀ z z', N M z z' ≠ 0 → M ∈ S
  gram : rightGram ψ L h g k =
    ∑ M ∈ S, ∑ D ∈ monicDivisors h,
      if ∀ i j, D ∣ M i j then (Fintype.card F : ℂ)^D.natDegree * term ψ N M else 0
  bottom : ∀ M ∈ S, ∀ z z', N M z z' ≠ 0 → (M 1 0).natDegree < h.natDegree + k + (g+1)
  zero : ∀ M ∈ S, M 1 0 = 0 → ∀ z z', N M z z' ≠ 0 →
    (M 0 1).natDegree ≤ h.natDegree ∧ N M z z' ≤ (Fintype.card F)^k
  pieces : ∀ (c : F[X]) (i : ℕ), c ≠ 0 → L ∣ c → 0 < i →
    i + c.natDegree = h.natDegree + k + (g+1) →
    ∃ A B : (Fin (i-k) → F) → RatFunc F,
    ∀ M, valid h L M → M 1 0 = c → ∀ z z',
      N M z z' = (Fintype.card F)^(min i k) *
        ((Finset.univ : Finset (Fin (i-k) → F)).filter (fun t =>
          head g (M 0 0) c (A t) z ∧ head g (M 1 1) c (B t) (-z'))).card

end FruitG1Affine.RightBound
end
end

section
open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin CGU OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Selberg

noncomputable section
namespace FruitG1Affine.RightBound

variable {F : Type} [Field F]

/- The head condition is taken relative to one solution. Translation by a
   complete residue then determines both the lift and its last digit.
   The rational-function degree argument follows CGU.ed_sm_iff. -/

section Heads

private lemma small_fraction {M : F[X]} (hm : M ≠ 0) (a : F[X]) :
    qsm (algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) M) ↔
      a ∈ degreeLT F M.natDegree := by
  rw [mem_degreeLT]
  by_cases ha : a = 0
  · simp [ha, qsm]
  have h₁ := ed_rat_ne a ha
  have h₂ := ed_rat_ne M hm
  rw [qsm, RatFunc.intDegree_div h₁ h₂, RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial, degree_eq_natDegree ha, or_iff_right (div_ne_zero h₁ h₂),
    sub_neg]
  exact_mod_cast Iff.rfl

private lemma top_bit {M : F[X]} (hm : M.Monic) (hn : 0 < M.natDegree)
    (a : F[X]) (z : F) :
    X*a - C z*M ∈ degreeLT F M.natDegree ↔
      a ∈ degreeLT F M.natDegree ∧ z = residueCoeff F M a := by
  have eq : (X*a - C z*M).coeff M.natDegree = a.coeff (M.natDegree-1) - z := by
    rw [coeff_sub, coeff_C_mul, hm.coeff_natDegree, mul_one]
    congr 1
    exact (show (X*a).coeff M.natDegree = a.coeff (M.natDegree-1) by
      simpa only [Nat.sub_add_cancel hn] using coeff_X_mul a (M.natDegree-1))
  have high (i : ℕ) (hi : M.natDegree ≤ i) :
      (X*a-C z*M).coeff (i+1) = a.coeff i := by
    rw [coeff_sub, coeff_X_mul, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
      (show M.natDegree < i+1 by omega), mul_zero, sub_zero]
  have res (ha : a ∈ degreeLT F M.natDegree) :
      residueCoeff F M a = a.coeff (M.natDegree-1) := by
    rw [residueCoeff, (modByMonic_eq_self_iff hm).mpr (by
      rw [degree_eq_natDegree hm.ne_zero]
      exact mem_degreeLT.mp ha)]
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  constructor
  · intro h
    have ha : a ∈ degreeLT F M.natDegree := by
      rw [mem_degreeLT, degree_lt_iff_coeff_zero]
      exact fun i hi => (high i hi).symm.trans (h _ (by omega))
    exact ⟨ha, (sub_eq_zero.mp (eq.symm.trans (h _ le_rfl))).symm.trans (res ha).symm⟩
  · rintro ⟨ha,hz⟩ i hi
    rcases hi.eq_or_lt with rfl | h
    · rw [eq, hz, res ha, sub_self]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rw [high _ (by omega)]
      rw [mem_degreeLT, degree_lt_iff_coeff_zero] at ha
      exact ha j (by omega)

private lemma shift_window {M : F[X]} {g : ℕ} (hg : g ≤ M.natDegree) (a : F[X]) :
    X^g * a ∈ degreeLT F M.natDegree ↔ a ∈ degreeLT F (M.natDegree-g) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [mem_degreeLT, mem_degreeLT, mul_comm, ← natDegree_lt_iff_degree_lt
    (mul_ne_zero ha (pow_ne_zero g X_ne_zero)), ← natDegree_lt_iff_degree_lt ha,
    natDegree_mul_X_pow _ ha]
  omega

set_option maxHeartbeats 800000 in
lemma relative_head {E M : F[X]} {g : ℕ} (he : E ≠ 0) (hm : M.Monic)
    (hg : g < M.natDegree) {s : RatFunc F} {a₀ : F[X]} {z₀ : F}
    (h₀ : head g (E*a₀) (E*M) s z₀) (a : F[X]) (z : F) :
    head g (E*a) (E*M) s z ↔
      a-a₀ ∈ degreeLT F (M.natDegree-g) ∧
        z-z₀ = residueCoeff F M (X^g * (a-a₀)) := by
  let ι := algebraMap F[X] (RatFunc F)
  let f := fun (p : F[X]) (u : F) =>
    (ι X)^(g+1) * ((ι (E*p) - s) / ι (E*M)) - ι (C u)
  have ht : qsm (f a₀ z₀) := h₀
  have diff : f a z - f a₀ z₀ =
      ι (X*(X^g*(a-a₀))-C (z-z₀)*M) / ι M := by
    have hE : ι E ≠ 0 := ed_rat_ne _ he
    have hM : ι M ≠ 0 := ed_rat_ne _ hm.ne_zero
    simp only [f, map_mul, map_pow, map_sub, pow_succ]
    field_simp
    ring
  change qsm (f a z) ↔ _
  rw [show qsm (f a z) ↔ qsm (f a z - f a₀ z₀) from
    ⟨fun h => qsm_sub h ht, fun h => by simpa using qsm_add h ht⟩,
    diff, small_fraction hm.ne_zero, top_bit hm (by omega), shift_window hg.le]

end Heads

/- For a fixed nonzero lower-left entry, the first g digits are imposed by
   complete orthogonality. The two monic frequency masses absorb the two
   common divisors even when the determinant is not a unit. -/

section Fourier

open OddTwin.Char3Prop26Final
variable [Fintype F] {ψ : AddChar F ℂ} {m : F[X]} {g : ℕ}

def digitWeight (ψ : AddChar F ℂ) (m : F[X]) (g : ℕ) (x : F[X]) : ℂ :=
  if x ∈ V F (m.natDegree-g) then residueChar F ψ m (X^g*x) else 0

def window (ψ : AddChar F ℂ) (m H : F[X]) (g : ℕ) (r s : F[X]) : ℂ :=
  ∑ y : V F m.natDegree, ∑ x : V F m.natDegree,
    if m ∣ x.val*y.val-H then
      digitWeight ψ m g (x.val-r) * digitWeight ψ m g (y.val-s)
    else 0

lemma digit_fourier (hψ : ψ ≠ 1) (hm : m.Monic) (hg : g ≤ m.natDegree)
    {x : F[X]} (hx : x ∈ V F m.natDegree) :
    (Fintype.card F : ℂ)^g * digitWeight ψ m g x =
      ∑ A : M F g, residueChar F ψ m (A.val*x) := by
  rw [← Equiv.sum_comp (show (V F g) ≃ (M F g) from (monicEquivDegreeLT g).symm)]
  change _ = ∑ u : V F g, residueChar F ψ m ((X^g+u.val)*x)
  have he (u : V F g) : residueChar F ψ m ((X^g+u.val)*x) =
      residueChar F ψ m (x*u.val) * residueChar F ψ m (X^g*x) := by
    rw [← residueChar_add]
    congr 1
    ring
  simp_rw [he]
  rw [← sum_mul, sum_V_residueChar_mul_eq_ite hg hψ hm rfl,
    (modByMonic_eq_self_iff hm).mpr (by rw [degree_eq_natDegree hm.ne_zero]
                                        exact mem_degreeLT.mp hx), digitWeight]
  split <;> simp

lemma window_fourier (hψ : ψ ≠ 1) (hm : m.Monic) (hg : g ≤ m.natDegree)
    (H : F[X]) (r s : V F m.natDegree) :
    ((Fintype.card F : ℂ)^g)^2 * window ψ m H g r.val s.val =
      ∑ B : M F g, ∑ A : M F g, residueChar F ψ m (-(A.val*r.val+B.val*s.val)) *
        determinant ψ m H A.val B.val := by
  unfold window determinant
  simp only [mul_sum]
  conv_rhs =>
    enter [2, B]
    rw [sum_comm]
  rw [sum_comm (f := fun B : M F g => fun y : V F m.natDegree =>
    ∑ A : M F g, ∑ x : V F m.natDegree, residueChar F ψ m (-(A.val*r.val+B.val*s.val)) *
      if m ∣ x.val*y.val-H then residueChar F ψ m (A.val*x.val+B.val*y.val) else 0)]
  refine sum_congr rfl fun y _ => ?_
  conv_rhs =>
    enter [2, B]
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset (M F g))) (t := (univ : Finset (V F m.natDegree)))]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : m ∣ x.val*y.val-H
  · simp only [ite_eq_left h]
    rw [sq, mul_mul_mul_comm, digit_fourier hψ hm hg ((V F _).sub_mem x.property r.property),
      digit_fourier hψ hm hg ((V F _).sub_mem y.property s.property), mul_sum]
    refine sum_congr rfl fun B _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun A _ => ?_
    rw [← residueChar_add, ← residueChar_add]
    congr 1
    ring
  · simp [h]

private def mass (m a : F[X]) : ℝ := (Fintype.card F : ℝ)^(content a m).natDegree

private lemma mass_le {p a : F[X]} (ha : a.Monic) (hd : p ∣ a) (he : p ∣ m) :
    (Fintype.card F : ℝ)^p.natDegree ≤ mass m a := by
  obtain ⟨hm,_,u,v,eq⟩ := content_spec ha m
  have hc := ((mem_monicDivisors_iff ha.ne_zero).mp hm).1
  have hp : p ∣ content a m := eq.symm ▸
    (dvd_add (dvd_mul_of_dvd_right he u) (dvd_mul_of_dvd_right hd v))
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr Fintype.card_pos)
    (natDegree_le_of_dvd hp hc.ne_zero)

private lemma norm_det (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (hm : m.Monic) {T : ℝ} (ht : ∀ d : F[X], d ∣ m → ((monicDivisors d).card:ℝ) ≤ T)
    (H : F[X]) (A B : M F g) :
    ‖determinant ψ m H A.val B.val‖ ≤
      T^2 * Real.sqrt ((Fintype.card F:ℝ)^m.natDegree) * (mass m A.val * mass m B.val) := by
  let q : ℝ := Fintype.card F
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have ht₀ : 0 ≤ T := le_trans (by positivity) (ht m dvd_rfl)
  have hA : 0 ≤ mass m A.val := by unfold mass; positivity
  have hB : 0 ≤ mass m B.val := by unfold mass; positivity
  let S := (monicDivisors m).filter (fun D => D ∣ H ∧ D ∣ A.val)
  have hs : (S.card:ℝ) ≤ T :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (ht m dvd_rfl)
  rw [determinant_expand hm hψ]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _D ∈ S,
      mass m A.val * (T * Real.sqrt (q^m.natDegree) * mass m B.val)) ?_ ?_)
  · refine sum_le_sum fun D hd => ?_
    obtain ⟨hd',_,hda⟩ := mem_filter.mp hd
    obtain ⟨hr,heq,_⟩ := div_monic_of_mem_monicDivisors hm hd'
    have hdv := ((mem_monicDivisors_iff hm.ne_zero).mp hd').2
    have hrm : m/D ∣ m := ⟨D,by rw [mul_comm]; exact heq.symm⟩
    let G := EuclideanDomain.gcd (m/D) (EuclideanDomain.gcd B.val (A.val/D*(H/D)))
    have hgb : G ∣ B.val :=
      (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
    have hgm : G ∣ m := (EuclideanDomain.gcd_dvd_left _ _).trans hrm
    have hg : Real.sqrt (q^G.natDegree) ≤ mass m B.val :=
      (Real.sqrt_le_self_iff.mpr (.inr (one_le_pow₀ hq))).trans (mass_le B.property.1 hgb hgm)
    have hf : (2:ℝ)^(AsymmetricRough.factorSet (m/D)).card ≤ T := by
      refine le_trans ?_ (ht (m/D) hrm)
      exact_mod_cast two_pow_card_factorSet_le_card_monicDivisors hr.ne_zero
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul (mass_le A.property.1 hda hdv)
      ((CompositeWeil.bound ho hr hψ _ _).trans ?_) (norm_nonneg _) hA
    exact mul_le_mul (mul_le_mul hf
      (Real.sqrt_le_sqrt (pow_le_pow_right₀ hq (natDegree_le_of_dvd hrm hm.ne_zero)))
      (Real.sqrt_nonneg _) ht₀) hg (Real.sqrt_nonneg _) (by positivity)
  · rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by dsimp [q]; ring)

theorem norm_window (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (hm : m.Monic)
    (hg : g ≤ m.natDegree) {T : ℝ}
    (ht : ∀ d : F[X], d ∣ m → ((monicDivisors d).card:ℝ) ≤ T)
    (H : F[X]) (r s : V F m.natDegree) :
    ‖window ψ m H g r.val s.val‖ ≤ T^4 * Real.sqrt ((Fintype.card F:ℝ)^m.natDegree) := by
  have hT : 0 ≤ T := le_trans (by positivity) (ht m dvd_rfl)
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hm₁ : (∑ A : M F g, mass m A.val) ≤ T*q^g :=
    (Horizontal.content_mass_le hm.ne_zero g).trans
      (mul_le_mul_of_nonneg_right (ht m dvd_rfl) (by positivity))
  have hm₂ : 0 ≤ ∑ A : M F g, mass m A.val :=
    sum_nonneg fun _ _ => by unfold mass; positivity
  apply le_of_mul_le_mul_left _ (show 0 < (q^g)^2 by positivity)
  rw [show (q^g)^2 = ‖((Fintype.card F:ℂ)^g)^2‖ by
        rw [norm_pow,norm_pow,Complex.norm_natCast], ← norm_mul, window_fourier hψ hm hg]
  refine (norm_sum_le _ _).trans (le_trans (b :=
    ∑ B : M F g, ∑ A : M F g, T^2 * Real.sqrt (q^m.natDegree) *
      (mass m A.val * mass m B.val)) ?_ ?_)
  · refine sum_le_sum fun B _ => (norm_sum_le _ _).trans (sum_le_sum fun A _ => ?_)
    rw [norm_mul, show ‖residueChar F ψ m (-(A.val*r.val+B.val*s.val))‖ = 1 from
      norm_addChar_eq_one _ _, one_mul]
    exact norm_det ho hψ hm ht H A B
  · simp_rw [← mul_sum, ← sum_mul]
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_self_le_mul_self hm₂ hm₁)
      (show 0 ≤ T^2 * Real.sqrt (q^m.natDegree) by positivity)).trans_eq ?_
    rw [norm_pow, norm_pow, Complex.norm_natCast]
    dsimp [q]
    ring

end Fourier

/- The zero lower-left entry is counted by a divisor, its leading
   coefficient, and a short polynomial. Other entries are grouped by degree. -/

section Counts

lemma recover_leading {a : F[X]} (ha : a ≠ 0) : C a.leadingCoeff * normalize a = a := by
  rw [AffineHighRatio.normalized ha, AffineHighRatio.leadUnit, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr ha), map_one, one_mul]

lemma short_quot {a D : F[X]} {d : ℕ} (hd : D ≠ 0) (ha : D ∣ a) (hle : a.natDegree ≤ d) :
    a / D ∈ V F (d-D.natDegree+1) := by
  by_cases h : a/D = 0
  · simp [h]
  have ht := natDegree_mul hd h
  rw [EuclideanDomain.mul_div_cancel' hd ha] at ht
  rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt h]
  omega

lemma div_code {a b D : F[X]} {d : ℕ} (hd : D ≠ 0)
    (ha : D ∣ a) (hb : D ∣ b) (h₁ : a.natDegree ≤ d) (h₂ : b.natDegree ≤ d)
    (he : toV (d-D.natDegree+1) (a/D) = toV (d-D.natDegree+1) (b/D)) : a = b := by
  have h : a/D = b/D :=
    (mkV_toV _ _ (short_quot hd ha h₁)).symm.trans
      ((congrArg (mkV _) he).trans (mkV_toV _ _ (short_quot hd hb h₂)))
  exact (EuclideanDomain.mul_div_cancel' hd ha).symm.trans
    ((congrArg (D*·) h).trans (EuclideanDomain.mul_div_cancel' hd hb))

variable [Fintype F]

lemma multiples_count {P : F[X]} {l : ℕ} (hp : P ≠ 0)
    (S : Finset F[X]) (hs : ∀ c ∈ S, P ∣ c ∧ c.natDegree ≤ l) :
    S.card ≤ (Fintype.card F)^(l-P.natDegree+1) := by
  have h : S.card ≤ (univ : Finset (Fin (l-P.natDegree+1) → F)).card := by
    refine card_le_card_of_injOn (fun c => toV (l-P.natDegree+1) (c/P))
      (fun _ _ => mem_univ _) ?_
    exact fun a ha b hb he =>
      div_code hp (hs _ ha).1 (hs _ hb).1 (hs _ ha).2 (hs _ hb).2 he
  rwa [card_univ, Fintype.card_fun, Fintype.card_fin] at h

lemma triangular_count {h D : F[X]} (hh : h ≠ 0) (hd : D ≠ 0)
    (S : Finset (Mat F)) (hs : ∀ K ∈ S,
      K.det = h^2 ∧ K 1 0 = 0 ∧ D ∣ K 0 1 ∧ (K 0 1).natDegree ≤ h.natDegree) :
    S.card ≤ (monicDivisors (h^2)).card * (Fintype.card F * (Fintype.card F)^
      (h.natDegree-D.natDegree+1)) := by
  let d := h.natDegree-D.natDegree+1
  have hdet (K : Mat F) (hk : K ∈ S) : K 0 0 * K 1 1 = h^2 := by
    have ht := (hs K hk).1
    rwa [Matrix.det_fin_two,(hs K hk).2.1,mul_zero, sub_zero] at ht
  have hn (K : Mat F) (hk : K ∈ S) : K 0 0 ≠ 0 := by
    intro hz
    exact (pow_ne_zero 2 hh) ((hdet K hk).symm.trans (by rw [hz,zero_mul]))
  let T := monicDivisors (h^2) ×ˢ ((univ : Finset F) ×ˢ (univ : Finset (Fin d → F)))
  have hc : S.card ≤ T.card := by
    refine card_le_card_of_injOn (fun K =>
      (normalize (K 0 0), (K 0 0).leadingCoeff, toV d (K 0 1 / D))) ?_ ?_
    · intro K hk
      refine mem_product.mpr ⟨(mem_monicDivisors_iff (pow_ne_zero 2 hh)).mpr
        ⟨monic_normalize (hn K hk),?_⟩,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
      exact (normalize_associated _).dvd.trans ⟨K 1 1,(hdet K hk).symm⟩
    · intro K hk J hj he
      obtain ⟨h₀,h'⟩ := Prod.mk.inj he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h'
      have ha : K 0 0 = J 0 0 := by
        calc
          _ = C (K 0 0).leadingCoeff * normalize (K 0 0) := (recover_leading (hn K hk)).symm
          _ = _ := by rw [h₁,h₀,recover_leading (hn J hj)]
      have hb := div_code hd (hs K hk).2.2.1 (hs J hj).2.2.1
        (hs K hk).2.2.2 (hs J hj).2.2.2 h₂
      have heq : K 1 1 = J 1 1 := by
        apply mul_left_cancel₀ (hn K hk)
        exact (hdet K hk).trans (by rw [ha,hdet J hj])
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j
      · exact ha
      · exact hb
      · exact (hs K hk).2.1.trans (hs J hj).2.1.symm
      · exact heq
  simpa only [T,d,card_product,card_univ,Fintype.card_fun,Fintype.card_fin] using hc

def stratum (S : Finset (Mat F)) (N : Count F) (D : F[X]) : Finset (Mat F) :=
  S.filter fun K => (∀ i j, D ∣ K i j) ∧ ∃ z z', N K z z' ≠ 0

def lower (S : Finset (Mat F)) (c : F[X]) : Finset (Mat F) :=
  S.filter fun K => K 1 0 = c

variable {ψ : AddChar F ℂ} {L h : F[X]} {g k : ℕ} {N : Count F} {S : Finset (Mat F)}

lemma expand (ex : Expansion ψ L h g k N S) :
    Cusp.rightGram ψ L h g k =
      ∑ D ∈ monicDivisors h, (Fintype.card F:ℂ)^D.natDegree *
        ∑ K ∈ stratum S N D, term ψ N K := by
  rw [ex.gram,sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [stratum,sum_filter,mul_sum]
  refine sum_congr rfl fun K _ => ?_
  by_cases hx : ∃ z z', N K z z' ≠ 0
  · by_cases hd : ∀ i j, D ∣ K i j <;> simp [hd,hx]
  · push Not at hx
    simp [term,hx]

lemma zero_count (ex : Expansion ψ L h g k N S) (hh : h ≠ 0)
    {D : F[X]} (hd : D ≠ 0) :
    ‖∑ K ∈ lower (stratum S N D) 0, term ψ N K‖ ≤
      (((monicDivisors (h^2)).card:ℝ) * ((Fintype.card F:ℝ) * (Fintype.card F:ℝ)^
        (h.natDegree-D.natDegree+1))) *
      ((Fintype.card F:ℝ)*((Fintype.card F:ℝ)*(Fintype.card F:ℝ)^k)) := by
  let T := lower (stratum S N D) 0
  have hc := triangular_count hh hd T (by
    intro K hk
    obtain ⟨hs,hk₀⟩ := mem_filter.mp hk
    obtain ⟨hS,hD,z,z',hz⟩ := mem_filter.mp hs
    exact ⟨(ex.mem K hS).1,hk₀,hD 0 1,(ex.zero K hS hk₀ z z' hz).1⟩)
  refine (Dispersion.sum_tame T (term ψ N) _ ?_).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  intro K hk
  obtain ⟨hs,hk₀⟩ := mem_filter.mp hk
  have hS := (mem_filter.mp hs).1
  unfold term
  have hsum (f : F → ℂ) (R : ℝ) (hR : ∀ z, ‖f z‖ ≤ R) :
      ‖∑ z, f z‖ ≤ (Fintype.card F:ℝ)*R := by
    simpa only [card_univ] using Dispersion.sum_tame univ f R (fun z _ => hR z)
  refine hsum _ _ fun z => hsum _ _ fun z' => ?_
  rw [norm_mul,norm_mul,norm_addChar_eq_one,norm_addChar_eq_one,mul_one,mul_one,
    Complex.norm_natCast]
  by_cases hn : N K z z' = 0
  · rw [hn, Nat.cast_zero]
    positivity
  · exact_mod_cast (ex.zero K hS hk₀ z z' hn).2

end Counts

/- A representative already counted in the cell supplies the origin for
   each digit window. Relative to these two origins the determinant
   condition is the full congruence, including nonunits. -/

section Residues

variable {m E H : F[X]} {g : ℕ}

private def shift {l : ℕ} (a : F[X]) (r x : V F l) := a+(x.val-r.val)

private lemma shift_mod (hm : m.Monic) (a : F[X]) (x : V F m.natDegree) :
    m ∣ shift a (rep hm a) x - x.val := by
  unfold shift
  rw [show a + (x.val - (rep hm a).val) - x.val = a - (rep hm a).val by ring]
  exact dvd_sub_comm.mp (rep_mod hm a)

private lemma shift_unique (he : E ≠ 0) (hm : m.Monic) (hg : g < m.natDegree)
    {s : RatFunc F} {a a₀ : F[X]} {z z₀ : F}
    (h₀ : head g (E*a₀) (E*m) s z₀) (ha : head g (E*a) (E*m) s z) :
    let x := rep hm a
    let r := rep hm a₀
    x.val-r.val ∈ V F (m.natDegree-g) ∧
    a = shift a₀ r x ∧ z = z₀ + residueCoeff F m (X^g*(x.val-r.val)) := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := (relative_head he hm hg h₀ a z).mp ha
  have hv : a-a₀ ∈ degreeLT F m.natDegree :=
    LT_mono (Nat.sub_le _ _) h₁
  have eq : (rep hm a).val - (rep hm a₀).val = a-a₀ := by
    let x : V F m.natDegree := ⟨_,(V F _).sub_mem (rep hm a).property (rep hm a₀).property⟩
    have h : x = (⟨a-a₀,hv⟩ : V F m.natDegree) := by
      apply eq_of_mod hm
      change m ∣ (rep hm a).val - (rep hm a₀).val - (a-a₀)
      rw [sub_sub_sub_comm]
      exact dvd_sub (rep_mod hm _) (rep_mod hm _)
    exact congrArg Subtype.val h
  unfold shift
  rw [eq]
  exact ⟨h₁,by ring, by linear_combination h₂⟩

private lemma det_iff (he : E ≠ 0) (a b d : F[X]) :
    (!![E*a,E*b; E*m,E*d] : Mat F).det = (E*H)^2 ↔ a*d-H^2 = m*b := by
  rw [Matrix.det_fin_two_of, show E*a*(E*d) - E*b*(E*m) = E^2*(a*d-m*b) by ring,
    mul_pow, mul_right_inj' (pow_ne_zero 2 he)]
  constructor <;> intro h <;> linear_combination h

private lemma det_mod {a d x y : F[X]} (ha : m ∣ a-x) (hd : m ∣ d-y) :
    m ∣ a*d-H^2 ↔ m ∣ x*y-H^2 := by
  have h : m ∣ a*d-H^2-(x*y-H^2) := by
    rw [show a*d-H^2-(x*y-H^2) = (a-x)*d+x*(d-y) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hd _)
  exact ⟨fun h₁ => (dvd_sub_right h₁).mp h,fun h₁ => (dvd_sub_left h₁).mp h⟩

def matchHeads (g : ℕ) (c : F[X]) (A B : RatFunc F) (t : Mat F × F × F) : Prop :=
  head g (t.1 0 0) c A t.2.1 ∧ head g (t.1 1 1) c B (-t.2.2)

def fiberCond (E m H : F[X]) (g : ℕ) (A B : RatFunc F) (t : Mat F × F × F) : Prop :=
  t.1.det = (E*H)^2 ∧ t.1 1 0 = E*m ∧ (∀ i j, E ∣ t.1 i j) ∧ matchHeads g (E*m) A B t

private lemma unpack {A B : RatFunc F} {t : Mat F × F × F}
    (he : E ≠ 0) (h : fiberCond E m H g A B t) :
    ∃ a b d : F[X], t.1 = !![E*a,E*b; E*m,E*d] ∧ a*d-H^2 = m*b ∧
      head g (E*a) (E*m) A t.2.1 ∧ head g (E*d) (E*m) B (-t.2.2) := by
  obtain ⟨ht,hc,hd,ha,hb⟩ := h
  obtain ⟨a,ea⟩ := hd 0 0
  obtain ⟨b,eb⟩ := hd 0 1
  obtain ⟨d,ed⟩ := hd 1 1
  have eq : t.1 = !![E*a,E*b; E*m,E*d] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact ea
    · exact eb
    · exact hc
    · exact ed
  exact ⟨a,b,d,eq,(det_iff (m := m) (H := H) he a b d).mp (eq ▸ ht),ea ▸ ha,ed ▸ hb⟩

private def entry (E m H a d : F[X]) : Mat F :=
  !![E*a,E*((a*d-H^2)/m); E*m,E*d]

private lemma entry_mem (he : E ≠ 0) (hm : m.Monic)
    {a d : F[X]} {A B : RatFunc F} {z w : F}
    (hd : m ∣ a*d-H^2) (ha : head g (E*a) (E*m) A z)
    (hb : head g (E*d) (E*m) B w) :
    fiberCond E m H g A B (entry E m H a d,z,-w) := by
  refine ⟨(det_iff (m := m) (H := H) he a _ d).mpr
    (EuclideanDomain.mul_div_cancel' hm.ne_zero hd).symm,
    rfl,?_,ha,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> exact dvd_mul_right _ _
  · change head g (E*d) (E*m) B (- -w)
    rwa [neg_neg]

private lemma entry_inj (he : E ≠ 0) {a b c d : F[X]}
    (h : entry E m H a b = entry E m H c d) : a = c ∧ b = d := by
  exact ⟨mul_left_cancel₀ he (congrArg (fun t : Mat F => t 0 0) h),
    mul_left_cancel₀ he (congrArg (fun t : Mat F => t 1 1) h)⟩

variable [Fintype F]

set_option maxHeartbeats 1600000 in
private lemma fiber_sum (ψ : AddChar F ℂ) (he : E ≠ 0) (hm : m.Monic)
    (hg : g < m.natDegree) (A B : RatFunc F)
    (S : Finset (Mat F × F × F)) (hs : ∀ t, t ∈ S ↔ fiberCond E m H g A B t)
    {a₀ d₀ : F[X]} {z₀ w₀ : F}
    (ha : head g (E*a₀) (E*m) A z₀) (hd : head g (E*d₀) (E*m) B w₀) :
    ψ z₀ * ψ w₀ * window ψ m (H^2) g (rep hm a₀).val (rep hm d₀).val =
      ∑ t ∈ S, ψ t.2.1 * ψ (-t.2.2) := by
  let r := rep hm a₀
  let s := rep hm d₀
  let a := shift a₀ r
  let d := shift d₀ s
  let z := fun x : V F m.natDegree => z₀ + residueCoeff F m (X^g*(x.val-r.val))
  let w := fun y : V F m.natDegree => w₀ + residueCoeff F m (X^g*(y.val-s.val))
  let good := fun p : V F m.natDegree × V F m.natDegree =>
    m ∣ p.2.val*p.1.val-H^2 ∧ p.2.val-r.val ∈ V F (m.natDegree-g) ∧
      p.1.val-s.val ∈ V F (m.natDegree-g)
  let T := (univ : Finset (V F m.natDegree × V F m.natDegree)).filter good
  have hsum : window ψ m (H^2) g r.val s.val =
      ∑ p ∈ T, residueChar F ψ m (X^g*(p.2.val-r.val)) *
        residueChar F ψ m (X^g*(p.1.val-s.val)) := by
    unfold T
    rw [sum_filter, Fintype.sum_prod_type]
    unfold window
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    dsimp only [good]
    by_cases h : m ∣ x.val*y.val-H^2 <;>
      by_cases hx : x.val-r.val ∈ V F (m.natDegree-g) <;>
      by_cases hy : y.val-s.val ∈ V F (m.natDegree-g) <;>
      simp [digitWeight,h,hx,hy]
  rw [hsum, mul_sum]
  let mapPair := fun p : V F m.natDegree × V F m.natDegree =>
    (entry E m H (a p.2) (d p.1), z p.2, -w p.1)
  refine sum_bij (fun p _ => mapPair p) ?_ ?_ ?_ ?_
  · rintro ⟨y,x⟩ h
    obtain ⟨hxy,hx,hy⟩ := (mem_filter.mp h).2
    apply (hs _).mpr
    refine entry_mem he hm ((det_mod (shift_mod hm a₀ x) (shift_mod hm d₀ y)).mpr hxy) ?_ ?_
    · apply (relative_head he hm hg ha _ _).mpr
      simpa [a,shift,z,r] using hx
    · apply (relative_head he hm hg hd _ _).mpr
      simpa [d,shift,w,s] using hy
  · rintro ⟨y,x⟩ _ ⟨y',x'⟩ _ h
    have hj : entry E m H (a x) (d y) = entry E m H (a x') (d y') := congrArg Prod.fst h
    obtain ⟨ha',hd'⟩ := entry_inj he hj
    dsimp only [a,d,shift] at ha' hd'
    apply Prod.ext
    · exact Subtype.ext (sub_left_inj.mp (add_left_cancel hd'))
    · exact Subtype.ext (sub_left_inj.mp (add_left_cancel ha'))
  · rintro ⟨K,z₁,w₁⟩ hK
    obtain ⟨a₁,b₁,d₁,hmat,heq,ha₁,hd₁⟩ := unpack he ((hs _).mp hK)
    obtain ⟨hx,ex,ez⟩ := shift_unique he hm hg ha ha₁
    obtain ⟨hy,ey,ew⟩ := shift_unique he hm hg hd hd₁
    refine ⟨(rep hm d₁,rep hm a₁),mem_filter.mpr ⟨mem_univ _,?_,hx,hy⟩,?_⟩
    · exact (det_mod (H := H) (rep_mod hm a₁) (rep_mod hm d₁)).mpr ⟨b₁,heq⟩
    · change (entry E m H (shift a₀ r (rep hm a₁)) (shift d₀ s (rep hm d₁)),
          z (rep hm a₁), -w (rep hm d₁)) = (K,z₁,w₁)
      change K = _ at hmat
      change z₁ = z (rep hm a₁) at ez
      change -w₁ = w (rep hm d₁) at ew
      rw [← ex,← ey,←ez,←ew,neg_neg,hmat,entry,heq,mul_div_cancel_left₀ _ hm.ne_zero]
  · rintro ⟨y,x⟩ _
    change _ = ψ (z x) * ψ (- -w y)
    rw [neg_neg]
    simp only [z,w,ψ.map_add_eq_mul,residueChar]
    ring

lemma norm_fiber (ho : Odd (Fintype.card F)) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (he : E ≠ 0) (hm : m.Monic) (hg : g < m.natDegree)
    {T : ℝ} (ht : ∀ d : F[X], d ∣ m → ((monicDivisors d).card:ℝ) ≤ T)
    (H : F[X]) (A B : RatFunc F) (S : Finset (Mat F × F × F))
    (hs : ∀ t, t ∈ S ↔ fiberCond E m H g A B t) :
    ‖∑ t ∈ S, ψ t.2.1 * ψ (-t.2.2)‖ ≤ T^4 * Real.sqrt ((Fintype.card F:ℝ)^m.natDegree) := by
  rcases S.eq_empty_or_nonempty with h|⟨t,h⟩
  · rw [h,sum_empty,norm_zero]
    positivity
  obtain ⟨a,b,d,_,_,ha,hb⟩ := unpack he ((hs _).mp h)
  rw [← fiber_sum ψ he hm hg A B S hs ha hb, norm_mul,norm_mul,
    norm_addChar_eq_one,norm_addChar_eq_one,one_mul,one_mul]
  exact norm_window ho hψ hm hg.le ht _ _ _

end Residues

/- The content divisor is combined with the leading unit of the reduced
   lower-left entry before passing to the monic modulus. -/

section Cells

variable [Fintype F] {L h c D : F[X]} {ψ : AddChar F ℂ} {g k : ℕ}
    {N : Count F} {S : Finset (Mat F)}

private def cellSet (T : Finset (Mat F)) (g : ℕ) (c : F[X]) (A B : RatFunc F) :
    Finset (Mat F × F × F) :=
  (T ×ˢ (univ : Finset (F × F))).filter (matchHeads g c A B)

private lemma term_split {i : ℕ} (A B : (Fin (i-k) → F) → RatFunc F)
    (T : Finset (Mat F))
    (ht : ∀ K ∈ T, ∀ z z',
      N K z z' = (Fintype.card F)^(min i k) *
        ((univ : Finset (Fin (i-k) → F)).filter (fun t =>
          head g (K 0 0) c (A t) z ∧ head g (K 1 1) c (B t) (-z'))).card) :
    ∑ K ∈ T, term ψ N K =
      (Fintype.card F:ℂ)^(min i k) *
        ∑ t : Fin (i-k) → F, ∑ p ∈ cellSet T g c (A t) (B t), ψ p.2.1 * ψ (-p.2.2) := by
  simp only [cellSet, sum_filter, sum_product, Fintype.sum_prod_type]
  rw [sum_comm (s := (univ : Finset (Fin (i-k) → F))),mul_sum]
  refine sum_congr rfl fun K hk => ?_
  rw [sum_comm,mul_sum,term]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun z' _ => ?_
  calc
    _ = (Fintype.card F:ℂ)^(min i k) *
        (∑ _t ∈ (univ : Finset (Fin (i-k) → F)).filter (fun t =>
          head g (K 0 0) c (A t) z ∧ head g (K 1 1) c (B t) (-z')), ψ z * ψ (-z')) := by
      rw [sum_const,nsmul_eq_mul,ht K hk,Nat.cast_mul,Nat.cast_pow]
      ring
    _ = _ := by
      rewrite [sum_filter]
      apply congrArg ((Fintype.card F:ℂ)^(min i k) * ·)
      refine sum_congr rfl fun t _ => ?_
      by_cases ha : head g (K 0 0) c (A t) z <;>
        by_cases hb : head g (K 1 1) c (B t) (-z') <;> simp [matchHeads,ha,hb]

omit [Fintype F] in
private lemma normalize_lower (hc : c ≠ 0) (hd : D ∣ c) :
    ∃ E m : F[X], c = E*m ∧ Associated E D ∧ E ≠ 0 ∧ m.Monic ∧
      D.natDegree + m.natDegree = c.natDegree := by
  obtain ⟨u,hu⟩ := hd
  have hu₀ : u ≠ 0 := fun hz => hc (hu.trans (by rw [hz,mul_zero]))
  have hD : D ≠ 0 := fun hz => hc (hu.trans (by rw [hz,zero_mul]))
  have hunit : IsUnit (C u.leadingCoeff) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hu₀))
  refine ⟨D*C u.leadingCoeff,normalize u,?_,?_,mul_ne_zero hD hunit.ne_zero,
    monic_normalize hu₀,?_⟩
  · rw [mul_assoc,recover_leading hu₀,hu]
  · exact (show Associated D (D*C u.leadingCoeff) from ⟨hunit.unit,rfl⟩).symm
  · rw [natDegree_normalize,hu,natDegree_mul hD hu₀]

private lemma live {i : ℕ} {A B : (Fin (i-k) → F) → RatFunc F}
    (ex : Expansion ψ L h g k N S)
    (hs : ∀ K, valid h L K → K 1 0 = c → ∀ z z',
      N K z z' = (Fintype.card F)^(min i k) *
        ((univ : Finset (Fin (i-k) → F)).filter (fun t =>
          head g (K 0 0) c (A t) z ∧ head g (K 1 1) c (B t) (-z'))).card)
    (hl : L ∣ c) {E m H : F[X]} (he : Associated E D) (hc : c = E*m) (hh : h = E*H)
    (t : Fin (i-k) → F) (p : Mat F × F × F) :
    p ∈ cellSet (lower (stratum S N D) c) g c (A t) (B t) ↔
      fiberCond E m H g (A t) (B t) p := by
  rw [cellSet,mem_filter,mem_product,lower,mem_filter,stratum,mem_filter,
    fiberCond,← hh,← hc]
  constructor
  · rintro ⟨⟨⟨⟨hm,hd,_⟩,hc'⟩,_⟩,hp⟩
    exact ⟨(ex.mem _ hm).1,hc',fun u v => he.dvd_iff_dvd_left.mpr (hd u v),hp⟩
  · rintro ⟨hdet,hc',hd,hp⟩
    have hv : valid h L p.1 := ⟨hdet,by rw [hc']; exact hl⟩
    have hn : N p.1 p.2.1 p.2.2 ≠ 0 := by
      rw [hs _ hv hc']
      exact mul_ne_zero (pow_ne_zero _ Fintype.card_ne_zero)
        (card_ne_zero.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hp⟩⟩)
    exact ⟨⟨⟨⟨ex.cover _ hv _ _ hn,fun u v => he.dvd_iff_dvd_left.mp (hd u v),
      p.2.1,p.2.2,hn⟩,hc'⟩,mem_univ _⟩,hp⟩

lemma norm_lower (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (ex : Expansion ψ L h g k N S) (hl : IsCoprime L h)
    (hg : g < L.natDegree) (hd : D ∣ h) (hc : c ≠ 0) (hlc : L ∣ c)
    (hdc : D ∣ c) {i : ℕ} (hi : 0 < i) (heq : i+c.natDegree = h.natDegree+k+(g+1))
    {T : ℝ} (ht : ∀ d : F[X], d ≠ 0 → d.natDegree ≤ c.natDegree →
      ((monicDivisors d).card:ℝ) ≤ T) :
    ‖∑ K ∈ lower (stratum S N D) c, term ψ N K‖ ≤
      (Fintype.card F:ℝ)^i * (T^4 * Real.sqrt ((Fintype.card F:ℝ)^(c.natDegree-D.natDegree))) := by
  obtain ⟨E,m,hc',he,hE,hm,hdeg⟩ := normalize_lower hc hdc
  have heh := he.dvd_iff_dvd_left.mpr hd
  have hlm : L ∣ m := (hl.of_isCoprime_of_dvd_right heh).dvd_of_dvd_mul_left
    (hc' ▸ hlc)
  obtain ⟨H,hH⟩ := heh
  have hgm := lt_of_lt_of_le hg (natDegree_le_of_dvd hlm hm.ne_zero)
  obtain ⟨A,B,hAB⟩ := ex.pieces c i hc hlc hi heq
  have hsum := term_split (ψ := ψ) (N := N) (g := g) (c := c) (i := i) (k := k)
    A B (lower (stratum S N D) c) (fun K hK =>
      hAB K (ex.mem K (mem_filter.mp (mem_filter.mp hK).1).1) (mem_filter.mp hK).2)
  have hbound (d : F[X]) (hdm : d ∣ m) : ((monicDivisors d).card:ℝ) ≤ T := by
    have hn : d ≠ 0 := fun hz => hm.ne_zero (zero_dvd_iff.mp (hz ▸ hdm))
    exact ht _ hn ((natDegree_le_of_dvd hdm hm.ne_zero).trans (by omega))
  rw [hsum,norm_mul,norm_pow,Complex.norm_natCast,
    show c.natDegree-D.natDegree = m.natDegree by omega]
  have hcard : (univ : Finset (Fin (i-k) → F)).card = (Fintype.card F)^(i-k) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (Dispersion.sum_tame _ _ _ (fun t _ =>
    norm_fiber ho hψ hE hm hgm hbound H (A t) (B t) _
      (live (i := i) (A := A) (B := B) ex hAB hlc he hc' hH t))) (by positivity)).trans_eq ?_
  rw [hcard,Nat.cast_pow,← mul_assoc,← pow_add,show min i k + (i-k) = i by omega]

end Cells

/- Sum (15) over a degree layer, the degrees, and the Hermite divisors.
   All exponent comparisons use real powers, with explicit finite losses. -/

section Degrees

open Collapse Filter

private lemma degree_power {q e : ℝ} (hq : 1 < q) (he : 1 ≤ e)
    {l d n g i r : ℕ} (hr : r+d ≤ l) (hi : i+l = n+g+1) (hp : 0 < i) :
    q^(l-(r+d)+1) * (q^d * (q^i * ((q^e)^4 * Real.sqrt (q^(l-d))))) ≤
      q^((n:ℝ)+max 0 (((n:ℝ)+3*g)/2-r)+6*e) := by
  have hq₀ := zero_lt_one.trans hq
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast q (l-d), ← Real.rpow_mul hq₀.le,
    ← Real.rpow_mul_natCast hq₀.le, ← Real.rpow_natCast q i, ← Real.rpow_natCast q d,
    ← Real.rpow_natCast q (l-(r+d)+1), ← Real.rpow_add hq₀, ← Real.rpow_add hq₀,
    ← Real.rpow_add hq₀, ← Real.rpow_add hq₀]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  rw [Nat.cast_add,Nat.cast_sub hr,Nat.cast_sub (show d ≤ l by omega)]
  push_cast
  have hh : (i:ℝ) + l = n + (g:ℝ) + 1 := by exact_mod_cast hi
  linarith only [hh,he,Nat.cast_nonneg (α := ℝ) d,(show 1 ≤ (i:ℝ) by exact_mod_cast (show 1 ≤ i from hp)),
    le_max_right (0:ℝ) (((n:ℝ)+3*g)/2-r)]

private lemma triangle_power {q e t u : ℝ} (hq : 1 < q) (he : 1 ≤ e)
    (hu : u ≤ q^e) (ht : 0 ≤ t) {d m k : ℕ} (hd : d ≤ m) :
    q^d * (u*(q*q^(m-d+1)) * (q*(q*q^k))) ≤ q^((((m+k:ℕ):ℝ))+t+8*e) := by
  have hq₀ := zero_lt_one.trans hq
  apply le_trans (b := q^d * (q^e*(q*q^(m-d+1)) * (q*(q*q^k))))
  · gcongr
  rw [show q*(q*q^k) = q^(k+2) by ring,show q*q^(m-d+1) = q^((m-d+1)+1) by ring,
    ← Real.rpow_natCast q (k+2),← Real.rpow_natCast q (m-d+1+1),← Real.rpow_natCast q d,
    ← Real.rpow_add hq₀,← Real.rpow_add hq₀,← Real.rpow_add hq₀]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  simp only [Nat.cast_add,Nat.cast_sub hd,Nat.cast_one,Nat.cast_ofNat]
  linarith

variable [Fintype F] {ψ : AddChar F ℂ} {S : Finset (Mat F)} {N : Count F}
    {L h D : F[X]} {n g k B : ℕ} {e : ℝ}

private lemma tau (b : Budget F n e B) {a : F[X]} (ha : a ≠ 0) (hle : a.natDegree ≤ 20*n) :
    ((monicDivisors a).card:ℝ) ≤ (Fintype.card F:ℝ)^e :=
  (Nat.cast_le.mpr (b.loss a ha hle)).trans b.bound

private def entries (S : Finset (Mat F)) : Finset F[X] :=
  (S.image (fun K => K 1 0)).erase 0

private lemma members (c : F[X]) (hc : c ∈ entries (stratum S N D))
    (ex : Expansion ψ L h g k N S) (hcop : IsCoprime L h) (hd : D ∣ h) :
    c ≠ 0 ∧ L*D ∣ c ∧ c.natDegree ≤ h.natDegree+k+g := by
  obtain ⟨hc₀,hm⟩ := mem_erase.mp hc
  obtain ⟨K,hK,rfl⟩ := mem_image.mp hm
  obtain ⟨hKS,hD,z,z',hz⟩ := mem_filter.mp hK
  have hb := ex.bottom K hKS z z' hz
  exact ⟨hc₀,(hcop.of_isCoprime_of_dvd_right hd).mul_dvd (ex.mem K hKS).2 (hD 1 0),by omega⟩

private lemma split_lower (ψ : AddChar F ℂ) (N : Count F) (S : Finset (Mat F)) :
    ∑ K ∈ S, term ψ N K =
      (∑ K ∈ lower S 0, term ψ N K) +
      ∑ c ∈ entries S, ∑ K ∈ lower S c, term ψ N K := by
  have hm : ∀ K ∈ S, K 1 0 ∈ insert 0 (entries S) := by
    intro K hk
    by_cases h : K 1 0 = 0
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨h,mem_image_of_mem _ hk⟩))
  unfold lower
  rw [← sum_fiberwise_of_maps_to (g := fun K : Mat F => K 1 0) hm,
    sum_insert (show (0 : F[X]) ∉ entries S from notMem_erase _ _)]

private lemma degree_sum (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (ex : Expansion ψ L h g k N S) (hl : L.Monic) (hcop : IsCoprime L h)
    (hn : h.natDegree+k=n) (hg : g ≤ n) (hr : g < L.natDegree)
    (hd : D.Monic) (hdh : D ∣ h) (b : Budget F n e B) (l : ℕ) :
    ‖∑ c ∈ (entries (stratum S N D)).filter (fun c => c.natDegree = l),
      (Fintype.card F:ℂ)^D.natDegree * ∑ K ∈ lower (stratum S N D) c, term ψ N K‖ ≤
      (Fintype.card F:ℝ)^((n:ℝ)+max 0 (((n:ℝ)+3*g)/2-L.natDegree)+6*e) := by
  let T := (entries (stratum S N D)).filter (fun c => c.natDegree = l)
  let i := n+g+1-l
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq₀ := zero_lt_one.trans hq
  have hs (c : F[X]) (hc : c ∈ T) :
      c ≠ 0 ∧ L*D ∣ c ∧ c.natDegree = l ∧ l ≤ n+g := by
    obtain ⟨ht,hl'⟩ := mem_filter.mp hc
    obtain ⟨hc',hld,hb⟩ := members c ht ex hcop hdh
    exact ⟨hc',hld,hl',by omega⟩
  rcases T.eq_empty_or_nonempty with ht|⟨c₀,hc₀⟩
  · rw [show (entries (stratum S N D)).filter (fun c => c.natDegree = l) = ∅ from ht,
      sum_empty,norm_zero]
    positivity
  obtain ⟨h₀,hd₀,he₀,hl₀⟩ := hs _ hc₀
  have hld : L.natDegree+D.natDegree ≤ l := by
    rw [← hl.natDegree_mul hd,← he₀]
    exact natDegree_le_of_dvd hd₀ h₀
  have hcard := multiples_count (l := l) (hl.mul hd).ne_zero T
    (fun c hc => ⟨(hs _ hc).2.1,(hs _ hc).2.2.1.le⟩)
  rw [hl.natDegree_mul hd] at hcard
  have hi : 0 < i := by unfold i; omega
  refine (Dispersion.sum_tame T _ (q^D.natDegree *
    (q^i * ((q^e)^4 * Real.sqrt (q^(l-D.natDegree))))) ?_).trans ?_
  · intro c hc
    obtain ⟨hc',hdc,hcl,_⟩ := hs c hc
    rw [norm_mul,norm_pow,Complex.norm_natCast,← hcl]
    refine mul_le_mul_of_nonneg_left (norm_lower ho hψ ex hcop hr hdh hc'
      ((dvd_mul_right L D).trans hdc) ((dvd_mul_left D L).trans hdc) hi
      (by unfold i; omega) (T := q^e) (fun a ha hdeg => tau b ha (by omega))) (by positivity)
  · have ch : (T.card:ℝ) ≤ q^(l-(L.natDegree+D.natDegree)+1) := by
      dsimp [q]
      exact_mod_cast hcard
    exact (mul_le_mul_of_nonneg_right ch (by positivity)).trans
      (degree_power hq b.unit hld (by unfold i; omega) hi)

set_option maxHeartbeats 1000000 in
private lemma layer_sum (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (ex : Expansion ψ L h g k N S) (hl : L.Monic) (hh : h ≠ 0) (hcop : IsCoprime L h)
    (hn : h.natDegree+k=n) (hg : g ≤ n) (hr : g < L.natDegree)
    (hd : D.Monic) (hdh : D ∣ h) (b : Budget F n e B) :
    ‖(Fintype.card F:ℂ)^D.natDegree * ∑ K ∈ stratum S N D, term ψ N K‖ ≤
      (Fintype.card F:ℝ)^((n:ℝ)+max 0 (((n:ℝ)+3*g)/2-L.natDegree)+9*e) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hp := zero_lt_one.trans hq
  let t := max 0 (((n:ℝ)+3*g)/2-L.natDegree)
  rw [split_lower,mul_add]
  have hz :
      ‖(Fintype.card F:ℂ)^D.natDegree * ∑ K ∈ lower (stratum S N D) 0, term ψ N K‖ ≤
        q^((n:ℝ)+t+8*e) := by
    rw [norm_mul,norm_pow,Complex.norm_natCast]
    have hdg := natDegree_le_of_dvd hdh hh
    have hdeg : (h^2).natDegree ≤ 20*n := by rw [natDegree_pow]; omega
    refine (mul_le_mul_of_nonneg_left (zero_count ex hh hd.ne_zero) (by positivity)).trans ?_
    simpa only [hn] using triangle_power hq b.unit (tau b (pow_ne_zero 2 hh) hdeg)
      (show 0 ≤ t from le_max_left _ _) (k := k) hdg
  have hpos :
      ‖(Fintype.card F:ℂ)^D.natDegree *
        ∑ c ∈ entries (stratum S N D), ∑ K ∈ lower (stratum S N D) c, term ψ N K‖ ≤
        q^((n:ℝ)+t+8*e) := by
    have hmap : ∀ c ∈ entries (stratum S N D), c.natDegree ∈ range (n+g+1) := by
      intro c hc
      have := (members c hc ex hcop hdh).2.2
      exact mem_range.mpr (by omega)
    rw [mul_sum, ← sum_fiberwise_of_maps_to (g := fun c : F[X] => c.natDegree) hmap]
    have hc : ((range (n+g+1)).card:ℝ) ≤ q^e*q^e := by
      rw [card_range]
      have hl : (↑(n+g+1) : ℝ) ≤ 3*q^e := by
        rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
        have hg' : (g:ℝ) ≤ n := by exact_mod_cast hg
        change (n:ℝ) + g + 1 ≤ 3*(Fintype.card F:ℝ)^e
        linarith only [hg',b.count,b.constant]
      exact hl.trans (mul_le_mul_of_nonneg_right b.constant (by positivity))
    refine (Dispersion.sum_tame _ _ _ (fun l _ => degree_sum ho hψ ex hl hcop hn hg hr hd hdh b l)).trans
      ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
    change q^e * q^e * q^((n:ℝ)+t+6*e) = _
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    congr 1
    ring
  refine (norm_add_le _ _).trans ((add_le_add hz hpos).trans ?_)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right ((show (2:ℝ) ≤ 3 by norm_num).trans b.constant)
    (by positivity)).trans_eq ?_
  change q^e * q^((n:ℝ)+t+8*e) = q^((n:ℝ)+t+9*e)
  rw [← Real.rpow_add hp]
  congr 1
  ring

theorem estimate (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ (L h : F[X]) (g k : ℕ), L.Monic → h ≠ 0 →
      IsCoprime L h → h.natDegree + k = n → g ≤ n → 2*g+1 ≤ L.natDegree →
      ∀ (N : Count F) (S : Finset (Mat F)), Expansion ψ L h g k N S →
      ‖Cusp.rightGram ψ L h g k‖ ≤ (Fintype.card F : ℝ) ^
        ((n:ℝ) + max 0 (((n:ℝ) + 3*g)/2 - L.natDegree) + e*n) := by
  filter_upwards [eventually_budget F (by positivity : 0 < e/10)] with n hb
  obtain ⟨B,b⟩ := hb
  intro L h g k hl hh hc hn hg hr N S ex
  have hp : 0 < (Fintype.card F:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [expand ex]
  refine (Dispersion.sum_tame (monicDivisors h) _
    ((Fintype.card F:ℝ)^((n:ℝ)+max 0 (((n:ℝ)+3*g)/2-L.natDegree)+9*(e/10*n)))
    (fun D hd => ?_)).trans
    ((mul_le_mul_of_nonneg_right (tau b hh (by omega)) (by positivity)).trans_eq ?_)
  · obtain ⟨hd',hdh⟩ := (mem_monicDivisors_iff hh).mp hd
    exact layer_sum ho hψ ex hl hh hc hn hg (by omega) hd' hdh b
  · rw [← Real.rpow_add hp]
    congr 1
    ring

end Degrees
end FruitG1Affine.RightBound
end
end
