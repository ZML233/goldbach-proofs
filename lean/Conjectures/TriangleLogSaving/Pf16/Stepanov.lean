import Conjectures.TriangleLogSaving.Pf16.Differences

-- STBase
noncomputable section
namespace PF.ST
open Polynomial
open scoped Classical
abbrev Idx (h d Cn : ℕ) := Fin h × Fin d × Fin (Cn+1)
variable {p : ℕ} [Fact p.Prime]
def R (F : (ZMod p)[X]) (a m : ℕ) : ℕ → (ZMod p)[X]
  | 0 => X^a
  | j+1 => F * derivative (R F a m j) +
     (Polynomial.C ((m:ZMod p)-j)) * derivative F * R F a m j
def term (F : (ZMod p)[X]) (h a b c : ℕ) : (ZMod p)[X] :=
  X^a * (X^p)^b * F^(h*c)
def aux {h d Cn : ℕ} (F : (ZMod p)[X]) (v : Idx h d Cn → ZMod p) :=
  ∑ i : Idx h d Cn, Polynomial.C (v i) * term F h i.1 i.2.1 i.2.2
def condPoly {h d Cn : ℕ} (F : (ZMod p)[X]) (e : ZMod p)
    (v : Idx h d Cn → ZMod p) (j : ℕ) :=
  ∑ i : Idx h d Cn, Polynomial.C (v i * e^(i.2.2:ℕ)) * X^(i.2.1:ℕ) *
    R F i.1 (h*(i.2.2:ℕ)) j
def PlusBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (d : ℕ) (F : (ZMod p)[X]) (A : Finset (ZMod p)),
   0 < d → A.card = d → F.natDegree = d → (∀ x ∈ A, F.eval x = 0) →
   ∀ e : ZMod p, e ≠ 0 →
     ((Finset.univ.filter (fun x => (F.eval x)^(p/2) = e)).card : ℝ) ≤
        (p:ℝ)/2 + 6*d*Real.sqrt p
end PF.ST
end

-- STRec
noncomputable section
namespace PF.ST
open Polynomial
variable {p h d Cn T : ℕ} [Fact p.Prime]

private theorem degree_R_le (F : (ZMod p)[X]) (hf : F.natDegree ≤ d) (a m j : ℕ) :
    (R F a m j).natDegree ≤ a + j*d := by
  induction j with
  | zero => simp [R]
  | succ j ih =>
    rw [R, Nat.succ_mul]
    have hR := natDegree_derivative_le (R F a m j)
    have hF := natDegree_derivative_le F
    apply natDegree_add_le_of_degree_le
    · refine natDegree_mul_le.trans ?_
      omega
    · refine natDegree_mul_le.trans ((add_le_add (natDegree_C_mul_le _ _) le_rfl).trans ?_)
      omega

theorem cond_coeff (F : (ZMod p)[X]) (e : ZMod p) (v : Idx h d Cn → ZMod p)
    (hf : F.natDegree ≤ d) {j k : ℕ} (hj : j < T) (hk : h+d+T*d ≤ k) :
    (condPoly F e v j).coeff k = 0 := by
  rw [condPoly, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => coeff_eq_zero_of_natDegree_lt ?_
  refine natDegree_mul_le.trans_lt ((add_le_add (natDegree_C_mul_le _ _)
    (degree_R_le F hf _ _ j)).trans_lt ?_)
  rw [natDegree_X_pow]
  have ha := i.1.isLt
  have hb := i.2.1.isLt
  have ht := Nat.mul_le_mul_right d hj.le
  omega

end PF.ST
end

-- STLinear
noncomputable section
namespace PF.ST
open Polynomial
open scoped Classical
variable {p h d Cn T : ℕ} [Fact p.Prime]

private lemma st_cond_add (F : (ZMod p)[X]) (e : ZMod p)
    (u v : Idx h d Cn → ZMod p) (j : ℕ) :
    condPoly F e (u + v) j = condPoly F e u j + condPoly F e v j := by
  simp only [condPoly, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib]

private lemma st_cond_smul (F : (ZMod p)[X]) (e c : ZMod p)
    (v : Idx h d Cn → ZMod p) (j : ℕ) :
    condPoly F e (c • v) j = C c * condPoly F e v j := by
  simp only [condPoly, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

private def st_constraints (h d Cn T : ℕ) (F : (ZMod p)[X]) (e : ZMod p) :
    (Idx h d Cn → ZMod p) →ₗ[ZMod p] (Fin T × Fin (h+d+T*d) → ZMod p) where
  toFun v i := (condPoly F e v i.1).coeff i.2
  map_add' u v := by
    funext i
    rw [st_cond_add, coeff_add]
    rfl
  map_smul' c v := by
    funext i
    rw [st_cond_smul, coeff_C_mul]
    rfl

private lemma st_kernel (F : (ZMod p)[X]) (e : ZMod p)
    (hcount : T*(h+d+T*d) < h*(d*(Cn+1))) :
    ∃ v : Idx h d Cn → ZMod p, v ≠ 0 ∧
      ∀ j < T, ∀ k < h+d+T*d, (condPoly F e v j).coeff k = 0 := by
  have hn : LinearMap.ker (st_constraints h d Cn T F e) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Module.finrank_pi, Idx, Fintype.card_prod, Fintype.card_fin] using hcount
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨v,hv',?_⟩
  intro j hj k hk
  exact congrFun (LinearMap.mem_ker.mp hv) (⟨j,hj⟩,⟨k,hk⟩)

theorem aux_exists (F : (ZMod p)[X]) (e : ZMod p) (hf : F.natDegree ≤ d)
    (hcount : T*(h+d+T*d) < h*(d*(Cn+1))) :
    ∃ v : Idx h d Cn → ZMod p, v ≠ 0 ∧ ∀ j < T, condPoly F e v j = 0 := by
  obtain ⟨v,hv,hlow⟩ := st_kernel F e hcount
  refine ⟨v,hv,?_⟩
  intro j hj
  ext k
  rw [coeff_zero]
  rcases lt_or_ge k (h+d+T*d) with hk | hk
  · exact hlow j hj k hk
  · exact cond_coeff F e v hf hj hk

end PF.ST
end

-- STSlice
noncomputable section
namespace PF.ST
open Polynomial
open scoped Classical
variable {p h d : ℕ} [Fact p.Prime]

private def rowPoly {n : ℕ} (v : Fin n → ZMod p) : (ZMod p)[X] :=
  ∑ i : Fin n, C (v i) * X^(i:ℕ)

private lemma rowPoly_degree {n : ℕ} (v : Fin n → ZMod p) (hn : 0 < n) :
    (rowPoly v).natDegree < n := by
  apply lt_of_le_of_lt _ (show n - 1 < n by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le ..).trans (show (i:ℕ) ≤ n - 1 by omega)

private lemma rowPoly_coeff {n : ℕ} (v : Fin n → ZMod p) (i : Fin n) :
    (rowPoly v).coeff i.val = v i := by
  rw [rowPoly, finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ hji
  rw [coeff_C_mul_X_pow, ite_eq_right (fun h => hji (Fin.ext h.symm))]

private lemma frobenius_mod (hh : h < p) (x : ZMod p) (b : ℕ) :
    (X - C x)^h ∣ (X^p)^b - C (x^b) := by
  rw [C_pow]
  apply dvd_trans _ (sub_dvd_pow_sub_pow (X^p) (C x) b)
  have hpow : (X - C x)^p = X^p - C x := by
    rw [sub_pow_char, ← C_pow, ZMod.pow_card]
  rw [← hpow]
  exact pow_dvd_pow _ hh.le

private lemma row_mod (hh : h < p) (x : ZMod p) (w : Fin h → Fin d → ZMod p) :
    (X - C x)^h ∣
      (∑ a : Fin h, ∑ b : Fin d, C (w a b) * X^(a:ℕ) * (X^p)^(b:ℕ)) -
      rowPoly (fun a => (rowPoly (w a)).eval x) := by
  unfold rowPoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun a _ => ?_
  dsimp only
  rw [eval_finsetSum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun b _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, mul_right_comm (C (w a b)) (C (x ^ (b:ℕ))),
      ← mul_sub]
  exact dvd_mul_of_dvd_right (frobenius_mod hh x _) _

/-- At a root x, the Frobenius column X^p is constant modulo (X-C x)^h.
The remaining polynomial has degree below h and hence vanishes identically. -/
theorem slice_coeff_zero {F : (ZMod p)[X]} {A : Finset (ZMod p)} (hh : h < p) (ha : A.card = d)
    (hr : ∀ x ∈ A, F.eval x = 0) (w : Fin h → Fin d → ZMod p)
    (hd : F^h ∣ ∑ a : Fin h, ∑ b : Fin d, C (w a b) * X^(a:ℕ) * (X^p)^(b:ℕ)) : w = 0 := by
  funext a b
  have hrow : rowPoly (w a) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A ?_ ?_
    · intro x hx
      have hf : X - C x ∣ F := dvd_iff_isRoot.mpr (hr x hx)
      have hdiv := (dvd_sub_right ((pow_dvd_pow_of_dvd hf h).trans hd)).mp (row_mod hh x w)
      let v := fun j => (rowPoly (w j)).eval x
      have hz : rowPoly v = 0 := by
        by_contra hne
        have hdeg := natDegree_le_of_dvd hdiv hne
        rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
        exact (rowPoly_degree v (Nat.zero_le a.val |>.trans_lt a.isLt)).not_ge hdeg
      change v a = 0
      rw [← rowPoly_coeff v a, hz, Polynomial.coeff_zero]
    · rw [ha]
      exact rowPoly_degree _ (Nat.zero_le b.val |>.trans_lt b.isLt)
  change w a b = 0
  rw [← rowPoly_coeff (w a) b, hrow, Polynomial.coeff_zero]

end PF.ST
end

-- STIndependent
noncomputable section
namespace PF.ST
open Polynomial
open scoped Classical

/-- Cancel the lowest common power in a vanishing sum. -/
private theorem first_dvd {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (f : Fin n → K) {g : K} (hg : g ≠ 0) (c : Fin n) (hc : ∀ j < c, f j = 0)
    (hz : (∑ j, f j * g^(j:ℕ)) = 0) : g ∣ f c := by
  have hd : g^(c.val+1) ∣ ∑ j ∈ Finset.univ.erase c, f j * g^j.val := by
    refine Finset.dvd_sum fun j hj => ?_
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h | h
    · rw [hc j h, zero_mul]
      exact dvd_zero _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow g (show c.val+1 ≤ j.val from h)) _
  have ht : g^(c.val+1) ∣ f c * g^c.val := by
    apply (dvd_add_left hd).mp
    rw [Finset.add_sum_erase _ (fun j => f j * g^j.val) (Finset.mem_univ c), hz]
    exact dvd_zero _
  rw [pow_succ'] at ht
  exact (mul_dvd_mul_iff_right (pow_ne_zero _ hg)).mp ht

variable {p h d Cn : ℕ} [Fact p.Prime]

private def layer (w : Fin h → Fin d → ZMod p) : (ZMod p)[X] :=
  ∑ a : Fin h, ∑ b : Fin d, Polynomial.C (w a b) * X^(a:ℕ) * (X^p)^(b:ℕ)

private theorem aux_layers (F : (ZMod p)[X]) (v : Idx h d Cn → ZMod p) :
    aux F v = ∑ c : Fin (Cn+1), layer (fun a b => v (a,b,c)) * (F^h)^(c:ℕ) := by
  simp only [aux, Idx, Fintype.sum_prod_type, term]
  conv =>
    lhs
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [layer, Finset.sum_mul, pow_mul, mul_assoc]

/-- The first nonzero coefficient array must give a multiple of F^h. -/
private theorem aux_first {F : (ZMod p)[X]} (hf : F ≠ 0)
    {v : Idx h d Cn → ZMod p} (hv : v ≠ 0) (hz : aux F v = 0) :
    ∃ w : Fin h → Fin d → ZMod p, w ≠ 0 ∧ F^h ∣ layer w := by
  let w (c : Fin (Cn+1)) (a : Fin h) (b : Fin d) := v (a,b,c)
  let s := Finset.univ.filter fun c => w c ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨⟨a,b,c⟩, hn⟩ := Function.ne_iff.mp hv
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => hn ?_⟩⟩
    exact congrFun (congrFun he a) b
  let c := s.min' hs
  refine ⟨w c, (Finset.mem_filter.mp (s.min'_mem hs)).2, ?_⟩
  rw [aux_layers] at hz
  refine first_dvd (fun j => layer (w j)) (pow_ne_zero _ hf) c ?_ hz
  intro j hj
  have hw : w j = 0 := by
    by_contra hn
    exact hj.not_ge (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  simp [hw, layer]

/-- A nonzero coefficient array gives a nonzero Stepanov auxiliary polynomial. -/
theorem aux_ne {F : (ZMod p)[X]} {A : Finset (ZMod p)}
    (hh : h < p) (ha : A.card = d) (hf : F ≠ 0) (hr : ∀ x ∈ A, F.eval x = 0)
    {v : Idx h d Cn → ZMod p} (hv : v ≠ 0) : aux F v ≠ 0 := by
  intro hz
  obtain ⟨w, hw, hd⟩ := aux_first hf hv hz
  exact hw (PF.ST.slice_coeff_zero hh ha hr w hd)

end PF.ST
end

-- STCount
noncomputable section
namespace PF.ST

theorem count_lower (p d : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hd : 0 < d) :
    let h := p/2
    let T := Nat.sqrt p
    let Cn := T/d+4
    T*(h+d+T*d) < h*(d*(Cn+1)) := by
  intro h T Cn
  have hh : 0 < h := Nat.div_pos hp.two_le (by decide)
  have hT : 2 ≤ T := Nat.le_sqrt.mpr (by omega)
  have hsq : T*T ≤ p := Nat.sqrt_le p
  have h2 : 2*T ≤ p := (Nat.mul_le_mul_right T hT).trans hsq
  have hsum : T+T*T ≤ 4*h := by omega
  have hq : T < d*(T/d+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (T/d))
  calc
    _ = h*T + d*(T+T*T) := by ring
    _ < h*(d*(T/d+1)) + d*(4*h) :=
      Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hq hh)
        (Nat.mul_le_mul_left d hsum)
    _ = _ := by unfold Cn; ring

private lemma count_nat_bound (p d T N : ℕ) (hd : 0 < d)
    (hc : T * N ≤ p/2-1+p*(d-1)+p/2*d*(T/d+4)) :
    2*T*N ≤ p*T+6*p*d := by
  have h₀ : p/2-1+p*(d-1) ≤ p*d := by
    rw [Nat.mul_sub, Nat.mul_one]
    have hpd := Nat.mul_le_mul_left p hd
    omega
  have h₁ : 2*(p/2) ≤ p := by omega
  have h₂ : d*(T/d) ≤ T := Nat.mul_div_le T d
  calc
    _ = 2*(T*N) := by ring
    _ ≤ 2*(p*d+p/2*d*(T/d+4)) :=
      Nat.mul_le_mul_left 2 (hc.trans (Nat.add_le_add_right h₀ _))
    _ = 2*(p*d) + (2*(p/2))*(d*(T/d)+4*d) := by ring
    _ ≤ 2*(p*d) + p*(T+4*d) := by gcongr
    _ = _ := by ring

theorem count_upper (p d N : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hd : 0 < d)
    (hc : Nat.sqrt p * N ≤ p/2-1+p*(d-1)+p/2*d*(Nat.sqrt p/d+4)) :
    (N:ℝ) ≤ (p:ℝ)/2 + 6*d*Real.sqrt p := by
  let T := Nat.sqrt p
  have ht : 0 < T := Nat.sqrt_pos.mpr hp.pos
  have hs : Real.sqrt p ≤ 2*(T:ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have ht2 : 2 ≤ T := Nat.le_sqrt.mpr (by omega)
    have hb : p ≤ (2*T)^2 :=
      (Nat.lt_succ_sqrt' p).le.trans (Nat.pow_le_pow_left (by omega) 2)
    exact_mod_cast hb
  have hsp : (p:ℝ) ≤ 2*(T:ℝ)*Real.sqrt p := by
    simpa only [Real.mul_self_sqrt (Nat.cast_nonneg p)] using
      mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (p:ℝ))
  have hnat : 2*(T:ℝ)*N ≤ (p:ℝ)*T+6*p*d := by
    exact_mod_cast count_nat_bound p d T N hd hc
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(T:ℝ))
  linarith only [hnat, mul_le_mul_of_nonneg_right hsp (Nat.cast_nonneg (α := ℝ) d)]

end PF.ST
end

-- STDeriv
noncomputable section
namespace PF.ST
open Polynomial
variable {p h d Cn : ℕ} [Fact p.Prime]

/-- Cleared product rule, including exponent zero. -/
private theorem st_product (F G : (ZMod p)[X]) (n : ℕ) :
    F * derivative (F^n * G) = C (n:ZMod p) * derivative F * (F^n * G) +
      F^(n+1) * derivative G := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_mul, derivative_pow_succ, Nat.cast_succ, pow_succ, pow_succ]
    ring

private theorem st_term (F : (ZMod p)[X]) (a b m j : ℕ) :
    F^j * ((derivative^[j]) (X^a * (X^p)^b * F^m)) =
      F^m * ((X^p)^b * R F a m j) := by
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply, R, pow_zero]
    ring
  | succ j ih =>
    have hd : derivative ((X^p)^b : (ZMod p)[X]) = 0 := by
      rw [derivative_pow, derivative_X_pow, ZMod.natCast_self, map_zero, zero_mul, mul_zero]
    have hw := congrArg (fun G => F * derivative G) ih
    rw [st_product, st_product, ih, derivative_mul, hd, zero_mul, zero_add] at hw
    rw [Function.iterate_succ_apply', R, map_sub]
    rw [← eq_sub_iff_add_eq', pow_succ F m] at hw
    rw [hw]
    ring

theorem aux_deriv (F : (ZMod p)[X]) (e x : ZMod p) (v : Idx h d Cn → ZMod p)
    (j : ℕ) (he : (F.eval x)^h = e) :
    (F.eval x)^j * ((derivative^[j]) (aux F v)).eval x = (condPoly F e v j).eval x := by
  rw [aux, condPoly, iterate_derivative_sum, eval_finsetSum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C, mul_left_comm, term,
    ← eval_pow, ← eval_mul, st_term]
  simp only [eval_mul, eval_C, eval_pow, eval_X, ZMod.pow_card, pow_mul, he]
  ring

end PF.ST
end

-- STRootCount
namespace PF.ST
open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- Ordinary derivatives detect multiplicity below the characteristic.
Count the resulting roots with multiplicity in the full multiset of roots. -/
theorem root_bound {T : ℕ} {G : (ZMod p)[X]} {B : Finset (ZMod p)}
    (ht : T < p) (hg : G ≠ 0)
    (he : ∀ x ∈ B, ∀ j < T, ((derivative^[j]) G).eval x = 0) :
    T*B.card ≤ G.natDegree := by
  have hmul (x : ZMod p) (hx : x ∈ B) : T ≤ G.roots.count x := by
    rw [count_roots]
    cases T with
    | zero => exact Nat.zero_le _
    | succ n =>
      change n < G.rootMultiplicity x
      refine lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hg
        (fun j hj => he x hx j (Nat.lt_succ_of_le hj)) ?_
      intro j hj hj0
      apply mem_nonZeroDivisors_of_ne_zero
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) (by omega)
  calc
    T*B.card = ∑ _x ∈ B, T := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ B, G.roots.count x := Finset.sum_le_sum hmul
    _ ≤ ∑ x : ZMod p, G.roots.count x :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = G.roots.card := Multiset.sum_count_eq_card fun x _ => Finset.mem_univ x
    _ ≤ G.natDegree := G.card_roots'

end PF.ST

-- STFinish
namespace PF.ST
open Polynomial

/-- The rectangular index ranges put a uniform ceiling on every summand.
Zero coefficients and cancellation can only lower the degree. -/
theorem aux_degree {p h d Cn : ℕ} [Fact p.Prime] {F : (ZMod p)[X]}
    (hf : F.natDegree = d) (v : Idx h d Cn → ZMod p) :
    (aux F v).natDegree ≤ h-1 + p*(d-1) + h*d*Cn := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  apply (natDegree_C_mul_le _ _).trans
  unfold term
  refine natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)) ?_)
  · rw [natDegree_X_pow]
    exact Nat.le_sub_one_of_lt i.1.isLt
  · refine natDegree_pow_le.trans ?_
    rw [natDegree_X_pow, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt i.2.1.isLt)
  · refine natDegree_pow_le.trans ?_
    rw [hf, Nat.mul_right_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.2.2.isLt)

/-- Stepanov's auxiliary polynomial bounds every nonzero fibre of the
quadratic-character power of a polynomial with distinct, split roots. -/
theorem plus_bound : PlusBound := by
  intro p hp hp5 d F A hd ha hf hr e he
  let B := Finset.univ.filter (fun x => (F.eval x)^(p/2) = e)
  have hp' : p.Prime := hp.out
  have hn : F ≠ 0 := ne_zero_of_natDegree_gt (hf.symm ▸ hd)
  obtain ⟨v,hv,hvan⟩ := aux_exists F e hf.le (count_lower p d hp' hp5 hd)
  have haux : aux F v ≠ 0 := aux_ne (by omega) ha hn hr hv
  have hmul (x : ZMod p) (hx : x ∈ B) (j : ℕ) (hj : j < Nat.sqrt p) :
      ((derivative^[j]) (aux F v)).eval x = 0 := by
    have heq : (F.eval x)^(p/2) = e := (Finset.mem_filter.mp hx).2
    have hne : F.eval x ≠ 0 := by
      intro hz
      rw [hz, zero_pow (show p/2 ≠ 0 by omega)] at heq
      exact he heq.symm
    have hh := aux_deriv F e x v j heq
    rw [hvan j hj, eval_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero j hne)
  apply count_upper p d B.card hp' hp5 hd
  exact (root_bound (Nat.sqrt_lt_self hp'.one_lt) haux hmul).trans (aux_degree hf v)

end PF.ST

-- STChar
noncomputable section
namespace PF.ST
open Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private def charPoly (A : Finset (ZMod p)) : (ZMod p)[X] :=
  ∏ z ∈ A, (C z - X)

private theorem char_deg (A : Finset (ZMod p)) : (charPoly A).natDegree = A.card := by
  have h (z : ZMod p) : (C z - X).natDegree = 1 := by
    rw [← natDegree_neg, neg_sub, natDegree_X_sub_C]
  have hn (z : ZMod p) : C z - X ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [h]; norm_num)
  rw [charPoly, natDegree_prod _ _ (fun z _ => hn z)]
  simp [h]

private theorem char_root (A : Finset (ZMod p)) (x : ZMod p) (hx : x ∈ A) :
    (charPoly A).eval x = 0 := by
  rw [charPoly, eval_prod]
  exact Finset.prod_eq_zero hx (by simp)

private theorem char_lift (A : Finset (ZMod p)) {x : ZMod p} (hx : x ∉ A)
    (s : ℤ) (hs : loc p A x.val = (s : ℝ)) :
    (charPoly A).eval x ^ (p/2) = (s : ZMod p) := by
  let j := ∏ z ∈ A, legendreSym p ((z-x).val : ℤ)
  have hr : (j:ℝ) = loc p A x.val := by
    unfold j loc
    rw [Int.cast_prod, ZMod.natCast_zmod_val]
    refine Finset.prod_congr rfl fun z hz => ?_
    have hn : (((z-x).val:ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      exact sub_ne_zero.mpr (fun h => hx (h ▸ hz))
    rw [signP, ← jacobiSym.legendreSym.to_jacobiSym]
    rcases legendreSym.eq_one_or_neg_one p hn with h | h <;> rw [h] <;> norm_num
  have hj : j = s := by exact_mod_cast hr.trans hs
  rw [← hj, charPoly, eval_prod, ← Finset.prod_pow]
  unfold j
  rw [Int.cast_prod]
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [legendreSym.eq_pow, Int.cast_natCast, ZMod.natCast_zmod_val,
    eval_sub, eval_C, eval_X]

private theorem char_sum (A : Finset (ZMod p)) :
    (∑ x ∈ Finset.range p, loc p A x) = ∑ x : ZMod p, loc p A x.val := by
  symm
  refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun x _ => Finset.mem_range.mpr (ZMod.val_lt x)
  · exact fun _ _ _ _ h => ZMod.val_injective p h
  · intro x hx
    exact ⟨(x:ZMod p),Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]⟩

private theorem char_signed (hb : PlusBound) (hp : 5 ≤ p) (A : Finset (ZMod p))
    (ha : A.Nonempty) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (s : ℝ) * (∑ x : ZMod p, loc p A x.val) ≤ 14 * A.card * Real.sqrt p := by
  let S := Finset.univ.filter (fun x : ZMod p => loc p A x.val = (s:ℝ))
  let T := Finset.univ.filter (fun x : ZMod p => (charPoly A).eval x ^ (p/2) = (s:ZMod p))
  have sub : S ⊆ T ∪ A := by
    intro x hx
    by_cases h : x ∈ A
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, char_lift A h s (Finset.mem_filter.mp hx).2⟩)
  have hcard : (S.card:ℝ) ≤ (T.card:ℝ) + A.card := by
    exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hs0 : (s : ZMod p) ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have ht : (T.card:ℝ) ≤ (p:ℝ)/2 + 6*A.card*Real.sqrt p :=
    hb p hp A.card (charPoly A) A (Finset.card_pos.mpr ha) rfl (char_deg A)
      (char_root A) s hs0
  have he (x : ZMod p) :
      (s:ℝ) * loc p A x.val + 1 = 2 * (if loc p A x.val = (s:ℝ) then 1 else 0) := by
    have h := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (loc_abs p x.val A)
    rcases hs with rfl | rfl <;> rcases h with h | h <;> norm_num [h]
  have heq := Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod p)) = Finset.univ) (fun x _ => he x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, ZMod.card, mul_one, ← Finset.mul_sum, Finset.sum_boole] at heq
  change (s:ℝ) * (∑ x : ZMod p, loc p A x.val) + p = 2 * S.card at heq
  have hsqrt : 1 ≤ Real.sqrt p :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
  linarith only [heq, ht, hcard, mul_le_mul_of_nonneg_left hsqrt
    (Nat.cast_nonneg A.card : (0:ℝ) ≤ A.card)]

theorem local_of_plus (hb : PlusBound) : PF.LocalBound := by
  intro p hp hp2 A ha
  by_cases h : 5 ≤ p
  · let _ : Fact p.Prime := ⟨hp⟩
    rw [char_sum, abs_le]
    have hpos := char_signed hb h A ha 1 (Or.inl rfl)
    have hneg := char_signed hb h A ha (-1) (Or.inr rfl)
    push_cast at hpos hneg
    constructor <;> linarith only [hpos, hneg]
  · have hcard : 1 ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
    have hsqrt : 1 ≤ Real.sqrt p :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [loc_abs, Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_one]
    have hsmall : (p:ℝ) ≤ 4 := by exact_mod_cast (show p ≤ 4 by omega)
    nlinarith [mul_le_mul hcard hsqrt (by norm_num) (by positivity)]

end PF.ST
end
