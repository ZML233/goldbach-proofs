import Mathlib
import Conjectures.BenGreen.GowersFixed.Analysis
import Conjectures.BenGreen.U4Quadratic

-- SPDX-License-Identifier: Apache-2.0

/-!
Dimension-free inverse statements and the quadratic base case. The quadratic
normalization and statement are adapted from GowersFixedBase.lean supplied
with this task. The higher-order induction is based on
Polynomial inverse theorems for the Gowers norms over prime fields of high
characteristic, Hexagon 2612.01742v1, sections 1 and 6.
-/

noncomputable section

open scoped BigOperators Classical

namespace BGFixed

/-- Exact Gowers derivative operator matching the frozen `L-ben-green-gowers-fixed` statement. -/
def gowersDeriv {p n s : ℕ} (f : (Fin n → ZMod p) → ℂ)
    (h : Fin (s + 1) → (Fin n → ZMod p)) : (Fin n → ZMod p) → ℂ :=
  (List.ofFn h).foldr (fun u g x => g x * star (g (x + u))) f

/-- Exact `(s, p)`-slice of the frozen `L-ben-green-gowers-fixed` statement (`U^(s+1)` inverse). -/
def GowersFixedAt (s p : ℕ) [Fact p.Prime] : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      δ ^ (2 ^ (s + 1)) ≤
        ((((p : ℂ) ^ n) ^ (s + 2))⁻¹ *
          ∑ x : (Fin n → ZMod p), ∑ h : Fin (s + 1) → (Fin n → ZMod p),
            gowersDeriv f h x).re →
      ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ s ∧
        c * δ ^ C ≤
          ‖(1 / (p ^ n : ℂ)) *
            ∑ x : (Fin n → ZMod p), f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖

/-- Every prime `p > s` with `s ≥ 3` satisfies `p ≥ 5`. -/
lemma prime_ge_five_of_gt {s p : ℕ} [hp : Fact p.Prime] (hs : 3 ≤ s) (hsp : s < p) : 5 ≤ p := by
  have hp_prime : Nat.Prime p := hp.out
  have hp4 : p ≠ 4 := fun h => by rw [h] at hp_prime; norm_num at hp_prime
  omega

/-- Verified `GGMT` base case (`GowersFixedAt 2 p`) for all primes `p ≥ 5`,
extracted directly from `Conjectures.BenGreen.U4Quadratic`. -/
theorem u3_poly_inverse :
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → GowersFixedAt 2 p := by
  obtain ⟨K, hK, hU3⟩ := Conjectures.BenGreen.U4Quadratic
  intro p instP hp5
  set A : ℝ := max 1 (K * Real.log (p : ℝ))
  set c : ℝ := (2 : ℝ) ^ (-A)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hA_ge : K * Real.log (p : ℝ) ≤ A := le_max_right _ _
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) (-A)
  refine ⟨c, A, hc_pos, hApos, ?_⟩
  intro n f hf δ hδ hδ1 hU
  obtain ⟨ψ, hdeg, hcorr⟩ := hU3 p hp5 n f hf δ hδ hδ1 hU
  refine ⟨ψ, hdeg, ?_⟩
  have hhalf_pos : 0 < δ / 2 := by linarith
  have hhalf_le1 : δ / 2 ≤ 1 := by linarith
  have hmon : (δ / 2) ^ A ≤ (δ / 2) ^ (K * Real.log (p : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hhalf_pos hhalf_le1 hA_ge
  have hsplit : c * δ ^ A = (δ / 2) ^ A := by
    rw [div_eq_mul_inv, Real.mul_rpow hδ.le (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hsplit]
  simpa only [one_div] using hmon.trans hcorr

theorem assemble
    (hstep : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ s : ℕ, 2 ≤ s → s + 1 < p → GowersFixedAt s p → GowersFixedAt (s + 1) p)
    (s : ℕ) (hs : 3 ≤ s) (p : ℕ) [Fact p.Prime] (hsp : s < p) :
    GowersFixedAt s p := by
  have hp := prime_ge_five_of_gt hs hsp
  have hd : 2 ≤ s := by omega
  clear hs
  induction s, hd using Nat.le_induction with
  | base => exact u3_poly_inverse p hp
  | succ s hs ih => exact hstep p hp s hs hsp (ih (by omega))

end BGFixed

end

/-! Integer powers at thresholds up to one half. -/
noncomputable section
namespace BGFixed
open Finset PFRLogM.Inverse MvPolynomial
open scoped BigOperators Classical

variable {p n d : ℕ} [Fact p.Prime]

def Bound (d p k : ℕ) [Fact p.Prime] : Prop :=
  ∀ {n : ℕ} {f : Vec p n → ℂ}, bd f → ∀ {t : ℝ}, 0 < t → t ≤ 1/2 →
    t ≤ energy (d+1) f → ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ d ∧
      t ^ k ≤ ‖𝔼 x, rotate f (fun x => eval x q) x‖

lemma corr_eq (f : Vec p n → ℂ) (q : MvPolynomial (Fin n) (ZMod p)) :
    (𝔼 x, rotate f (fun x => eval x q) x) =
      (1 / (p ^ n : ℂ)) * ∑ x, f x * ZMod.stdAddChar (-(eval x q)) := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, one_div]
  simp only [rotate, expc, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]

lemma absorb_real {C c : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ k : ℕ, 0 < k ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1/2 → t^k ≤ c * t^C := by
  obtain ⟨a,ha⟩ := exists_nat_gt C
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1:ℝ)/2 < 1)
  have hap : 0 < a := by exact_mod_cast (hC.trans ha)
  refine ⟨b+a, by omega, ?_⟩
  intro t ht ht'
  rw [pow_add]
  refine mul_le_mul ((pow_le_pow_left₀ ht.le ht' b).trans hb.le) ?_ (by positivity) hc.le
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge ht (by linarith) ha.le

lemma bound_of_fixed (h : GowersFixedAt d p) :
    ∃ k : ℕ, 0 < k ∧ Bound d p k := by
  obtain ⟨c,C,hc,hC,h⟩ := h
  obtain ⟨k,hk,hpow⟩ := absorb_real hc hC
  refine ⟨k, hk, ?_⟩
  intro n f hf t ht ht' he
  have ht1 : t ≤ 1 := by linarith
  have hle := (pow_le_of_le_one ht.le ht1 (by positivity : (2:ℕ)^(d+1) ≠ 0)).trans he
  rw [energy_eq] at hle
  obtain ⟨q,hq,hcorr⟩ := h n f hf t ht ht1 hle
  refine ⟨q,hq,?_⟩
  rw [corr_eq]
  exact (hpow ht ht').trans hcorr

lemma fixed_of_bound {k : ℕ} (hk : 0 < k) (h : Bound d p k) : GowersFixedAt d p := by
  refine ⟨(1/2:ℝ)^k, (((2:ℕ)^(d+1) * k : ℕ) : ℝ), by positivity, by positivity, ?_⟩
  intro n f hf δ hδ hδ1 he
  have hl : δ ^ (2^(d+1) : ℕ) ≤ energy (d+1) f := by
    rw [energy_eq]
    exact he
  have hu : δ ^ (2^(d+1) : ℕ) ≤ 1 := pow_le_one₀ hδ.le hδ1
  have ht : 0 < 1/2 * δ ^ (2^(d+1) : ℕ) := by positivity
  obtain ⟨q,hq,hc⟩ := h (f := f) hf ht (by linarith) (by linarith)
  rw [mul_pow, corr_eq] at hc
  refine ⟨q,hq,?_⟩
  rw [Real.rpow_natCast, pow_mul]
  exact hc

lemma half_power {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) {k : ℕ} (hk : 0 < k) :
    t ^ k ≤ 1/2 := (pow_le_of_le_one ht.le (by linarith) hk.ne').trans ht'

def density {G : Type} [Fintype G] (H : Finset G) : ℝ :=
  𝔼 h : G, if h ∈ H then (1:ℝ) else 0

lemma select_dense {G : Type} [Fintype G] [Nonempty G]
    {a : G → ℝ} (ha : ∀ h, a h ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (he : t ≤ 𝔼 h, a h) :
    ∃ H : Finset G, t^2 ≤ density H ∧ ∀ h ∈ H, t^2 ≤ a h := by
  let H := univ.filter fun h => t^2 ≤ a h
  have hu : (𝔼 h, a h) ≤ density H + t^2 := by
    unfold density
    conv_rhs => rhs; rw [← Fintype.expect_const (ι := G) (t^2)]
    rw [← expect_add_distrib]
    exact avg_le fun h => by
      split
      · linarith [ha h, sq_nonneg t]
      next hn =>
        have := (not_le.mp (fun hv => hn (mem_filter.mpr ⟨mem_univ h, hv⟩)))
        linarith
  exact ⟨H, by nlinarith, fun h hh => (mem_filter.mp hh).2⟩

end BGFixed

end

/-! The two-direction symmetry test, using the verified bilinear estimate. -/
noncomputable section
namespace BGFixed
open Finset PFRLogM.Inverse
open scoped BigOperators ComplexConjugate

variable {p n d : ℕ} [Fact p.Prime]

lemma bilinear_repr (J : Vec p n → Vec p n → ZMod p)
    (hl : ∀ a b y, J (a+b) y = J a y + J b y)
    (hr : ∀ x a b, J x (a+b) = J x a + J x b) :
    ∃ M : MatrixMap p n, ∀ x y, dot (M x) y = J x y := by
  let B := Pi.basisFun (ZMod p) (Fin n)
  let M : Vec p n →+ Vec p n :=
    { toFun := fun x i => J x (B i)
      map_zero' := by
        funext i
        simpa using (hl 0 0 (B i)).symm
      map_add' := fun a b => funext fun i => hl a b (B i) }
  refine ⟨M.toZModLinearMap p, fun x y => ?_⟩
  let L : Vec p n →+ ZMod p :=
    { toFun := J x
      map_zero' := by simpa using (hr x 0 0).symm
      map_add' := hr x }
  have h := congrArg L (B.sum_repr y)
  rw [map_sum] at h
  simp only [ZMod.map_smul, smul_eq_mul] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma bilinear_symm {f : Vec p n → ℂ} (hf : bd f)
    (J : Vec p n → Vec p n → ZMod p)
    (hl : ∀ a b y, J (a+b) y = J a y + J b y)
    (hr : ∀ x a b, J x (a+b) = J x a + J x b) :
    ‖𝔼 h, 𝔼 k, (𝔼 x, step h (step k f) x) * expc (J h k)‖ ^ 2 ≤
      (𝔼 h, 𝔼 k, expc (J h k - J k h)).re := by
  obtain ⟨M, hM⟩ := bilinear_repr J hl hr
  have he : (𝔼 h, 𝔼 k, (𝔼 x, step h (step k f) x) * expc (J h k)) =
      (linearMean f M 0 : ℂ) := by
    rw [linearMean, cast_avg]
    refine avg_ext fun h => ?_
    rw [bias, ft_sq, add_zero]
    refine avg_ext fun k => ?_
    rw [← hM h k, χ]
    congr 1
    refine avg_ext fun x => ?_
    simp only [step, PFRLogM.Inverse.deriv, map_mul, starRingEnd_self_apply, add_assoc, add_comm h k]
    ring
  have he' : (𝔼 h, 𝔼 k, expc (J h k - J k h)) = ((𝔼 k, rad M k : ℝ) : ℂ) := by
    rw [expect_comm, cast_avg]
    refine avg_ext fun k => ?_
    rw [← skew_avg]
    simp only [skew, hM]
  rw [he, he', Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact symmetry hf M 0

lemma swap_cons {G : Type} (a b : G) (z : Tup d G) :
    (Fin.cons a (Fin.cons b z) : Tup (d+2) G) ∘
      Equiv.swap (0 : Fin (d+2)) 1 = Fin.cons b (Fin.cons a z) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have hn : i.succ.succ ≠ (1 : Fin (d+2)) := by
        change i.succ.succ ≠ (0 : Fin (d+1)).succ
        exact fun h => i.succ_ne_zero (Fin.succ_injective _ h)
      simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hn]

lemma avg_two {G U : Type} [Fintype G] [AddCommMonoid U] [Module ℚ≥0 U]
    (F : Tup (d+2) G → U) :
    𝔼 z, F z = 𝔼 z : Tup d G, 𝔼 a, 𝔼 b, F (Fin.cons a (Fin.cons b z)) := by
  rw [avg_cons, expect_comm univ univ
    (fun z : Tup d G => fun a => 𝔼 b, F (Fin.cons a (Fin.cons b z)))]
  refine avg_ext fun a => ?_
  rw [avg_cons, expect_comm]

lemma mass_swap_first {f : Vec p n → ℂ} (hf : bd f)
    {T : Tup (d+2) (Vec p n) → ZMod p} (hT : Multi T) :
    mass f T ^ 2 ≤ biasF (fun z => T z - T (z ∘ Equiv.swap 0 1)) := by
  unfold mass test biasF
  rw [avg_two, avg_two (fun z => expc (T z - T (z ∘ Equiv.swap 0 1)))]
  refine (avg_sq _).trans (le_trans ?_ (Complex.re_le_norm _))
  rw [Complex.re_expect]
  refine avg_le fun z => ?_
  simp only [box_cons, swap_cons]
  exact bilinear_symm (hf.box z) (fun a b => T (Fin.cons a (Fin.cons b z)))
    (fun a b y => hT.head (Fin.cons y z) a b) (fun x => (hT.slice x).head z)

lemma move_pair {α : Type} [DecidableEq α] {a b i j : α} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm α, σ a = i ∧ σ b = j := by
  let τ := Equiv.swap a i
  have hτ : τ a = i := Equiv.swap_apply_left _ _
  have hn : a ≠ τ.symm j := fun h => hij (hτ.symm.trans ((congrArg τ h).trans
    (τ.apply_symm_apply _)))
  exact ⟨τ * Equiv.swap b (τ.symm j), by rw [Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne hab hn, hτ], by simp⟩

lemma mass_swap {f : Vec p n → ℂ} (hf : bd f) (hd : 2 ≤ d)
    {T : Tup d (Vec p n) → ZMod p} (hT : Multi T) (i j : Fin d) (hij : i ≠ j) :
    mass f T ^ 2 ≤ biasF (fun z => T z - T (z ∘ Equiv.swap i j)) := by
  obtain ⟨d,rfl⟩ : ∃ m, d = m+2 := ⟨d-2, by omega⟩
  obtain ⟨σ,ha,hb⟩ := move_pair hij (zero_ne_one : (0 : Fin (d+2)) ≠ 1)
  have h := mass_swap_first hf (hT.perm σ)
  rw [mass_perm] at h
  rw [← biasF_perm _ σ]
  have he : ∀ z : Tup (d+2) (Vec p n),
      (z ∘ Equiv.swap 0 1) ∘ σ = (z ∘ σ) ∘ Equiv.swap i j := by
    intro z
    funext r
    simp only [Function.comp_apply, ← ha, ← hb]
    exact congrArg z (σ.injective.swap_apply i j r)
  simp only [he] at h
  exact h

end BGFixed

end

/-! Quantitative symmetrization in characteristic greater than the order. -/
noncomputable section
namespace BGFixed
open Finset
open scoped BigOperators

variable {p n d : ℕ} [Fact p.Prime]

lemma perm_power (p : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (σ : Equiv.Perm (Fin d)) :
    ∃ k : ℕ, ∀ {n : ℕ} {f : Vec p n → ℂ}, bd f →
      ∀ {T : Tup d (Vec p n) → ZMod p}, Multi T →
      mass f T ^ k ≤ biasF (fun z => T z - T (z ∘ σ)) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    refine ⟨0, fun {_} {_} _ {_} _ => ?_⟩
    simp [biasF]
  | swap_mul σ i j hij ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨2+k, ?_⟩
    intro n f hf T hT
    let τ := Equiv.swap i j
    have ht := mass_swap hf hd hT i j hij
    have hi := hk hf hT
    rw [← biasF_perm _ τ] at hi
    rw [pow_add]
    refine (mul_le_mul ht hi (pow_nonneg (norm_nonneg _) _) (biasF_nn _)).trans ?_
    refine (biasF_add (hT.sub (hT.perm τ)) ((hT.sub (hT.perm σ)).perm τ)).trans_eq ?_
    congr 1
    funext z
    change T z - T (z ∘ τ) + (T (z ∘ τ) - T ((z ∘ τ) ∘ σ)) =
      T z - T ((z ∘ τ) ∘ σ)
    abel

lemma perm_sum_power (p : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (s : Finset (Equiv.Perm (Fin d))) :
    ∃ k : ℕ, ∀ {n : ℕ} {f : Vec p n → ℂ}, bd f →
      ∀ {T : Tup d (Vec p n) → ZMod p}, Multi T →
      mass f T ^ k ≤ biasF (fun z => ∑ σ ∈ s, (T z - T (z ∘ σ))) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun {_} {_} _ {_} _ => ?_⟩
    simp [biasF]
  | @insert a s ha ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := perm_power p hd a
    refine ⟨l+k, ?_⟩
    intro n f hf T hT
    simp only [pow_add, sum_insert ha]
    exact (mul_le_mul (hl hf hT) (hk hf hT) (pow_nonneg (norm_nonneg _) _) (biasF_nn _)).trans
      (biasF_add (hT.sub (hT.perm a)) (Multi.sum s (f := fun (σ : Equiv.Perm (Fin d)) z => T z - T (z ∘ σ))
        (fun σ _ => hT.sub (hT.perm σ))))

def symmT {G : Type} (T : Tup d G → ZMod p) (z : Tup d G) :=
  (d.factorial : ZMod p)⁻¹ * ∑ σ : Equiv.Perm (Fin d), T (z ∘ σ)

lemma symmT_symm {G : Type} (T : Tup d G → ZMod p) : Symmetric (symmT T) := by
  intro τ z
  unfold symmT
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)

lemma symmT_multi {G : Type} [AddCommGroup G] {T : Tup d G → ZMod p} (hT : Multi T) :
    Multi (symmT T) := by
  have ht := Multi.sum univ (f := fun (σ : Equiv.Perm (Fin d)) z => T (z ∘ σ))
    (fun σ _ => hT.perm σ)
  intro z i a b
  unfold symmT
  rw [← mul_add]
  exact congrArg ((d.factorial : ZMod p)⁻¹ * ·) (ht z i a b)

lemma symmT_error {G : Type} (hp : d < p) (T : Tup d G → ZMod p) (z : Tup d G) :
    T z - symmT T z =
      (d.factorial : ZMod p)⁻¹ * ∑ σ : Equiv.Perm (Fin d), (T z - T (z ∘ σ)) := by
  rw [symmT, sum_sub_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ (fact_unit hp)]

/-- Any multilinear twist with a large cube average can be integrated with
a loss in the exponent depending only on the order and the prime. -/
theorem poly_of_mass (p : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (hp : d < p) :
    ∃ k : ℕ, 0 < k ∧ ∀ {n : ℕ} {f : Vec p n → ℂ}, bd f →
      ∀ {T : Tup d (Vec p n) → ZMod p}, Multi T →
      ∃ q : MvPolynomial (Fin n) (ZMod p), q.totalDegree ≤ d ∧
        mass f T ^ k ≤ energy d (rotate f (fun x => MvPolynomial.eval x q)) := by
  obtain ⟨k,hk⟩ := perm_sum_power p hd univ
  refine ⟨(1+k) * 2^d, by positivity, ?_⟩
  intro n f hf T hT
  have hd' : 0 < d := by omega
  obtain ⟨q,hq,he⟩ := integrate hd' hp (symmT_multi hT) (symmT_symm T) f
  refine ⟨q, hq, ?_⟩
  rw [← he, pow_mul, pow_add, pow_one]
  refine le_trans ?_ (transfer hf hT (symmT_multi hT) hd')
  refine pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) _
  simp only [symmT_error hp]
  exact (hk hf hT).trans (biasF_mul _ (Multi.sum univ
    (f := fun (σ : Equiv.Perm (Fin d)) z => T z - T (z ∘ σ))
    (fun σ _ => hT.sub (hT.perm σ))))

end BGFixed

end

/-!
Scalar induction for the high-characteristic inverse theorem.
The only tensor input is the averaged affine approximation statement Fits.
-/
noncomputable section
namespace BGFixed
open Finset MvPolynomial Conjectures.BenGreen.U4Lower
open scoped BigOperators Classical

variable {p d n k : ℕ} [Fact p.Prime]

lemma good_rows (hd : 0 < d) (hinv : Bound d p k)
    {f : Vec p n → ℂ} (hf : bd f) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (he : t ≤ energy (d+2) f) :
    ∃ (H : Finset (Vec p n)) (T : Vec p n → Tup d (Vec p n) → ZMod p),
      (∀ h, Multi (T h)) ∧ t^2 ≤ density H ∧
      ∀ h ∈ H, t^(2*k*2^d) ≤ mass (step h f) (T h) := by
  rw [energy_step] at he
  obtain ⟨H,hdens,hH⟩ := select_dense (fun h => energy_le_one _ (hf.step h)) ht ht' he
  have hrows (h : Vec p n) : ∃ T : Tup d (Vec p n) → ZMod p, Multi T ∧
      (h ∈ H → t^(2*k*2^d) ≤ mass (step h f) T) := by
    by_cases hh : h ∈ H
    · obtain ⟨q,hq,hc⟩ := hinv (hf.step h) (pow_pos ht 2) (half_power ht ht' (by decide)) (hH h hh)
      obtain ⟨T,hT,hT'⟩ := extract_polar hd (step h f)
        (isPolyDeg_mono hq (isPolyDeg_mvPolynomial_eval q))
      refine ⟨T,hT,fun _ => ?_⟩
      rw [pow_mul, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hc _).trans hT'
    · exact ⟨_, Multi.zero, fun h' => (hh h').elim⟩
  choose T hT hw using hrows
  exact ⟨H,T,hT,hdens,hw⟩

lemma large_mass (hd : 0 < d) (hk : 0 < k) (hinv : Bound d p k)
    (hfit : Fits d p) :
    ∃ m : ℕ, 0 < m ∧ ∀ {n : ℕ} {f : Vec p n → ℂ}, bd f →
      ∀ {t : ℝ}, 0 < t → t ≤ 1/2 → t ≤ energy (d+2) f →
      ∃ M : Tup (d+1) (Vec p n) → ZMod p, Multi M ∧ t ^ m ≤ mass f M := by
  obtain ⟨b,hb,hfit⟩ := hfit
  let r := 2*k*2^d
  let u := (2+r)*4
  have hupos : 0 < u := by unfold u; positivity
  refine ⟨(r+u*b)*2^d, by positivity, ?_⟩
  intro n f hf t ht ht' he
  obtain ⟨H,T,hT,hh,hr⟩ := good_rows hd hinv hf ht ht' he
  have hv : t^(2+r) ≤ rows f H T := by
    rw [pow_add]
    refine (mul_le_mul_of_nonneg_right hh (pow_nonneg ht.le _)).trans ?_
    rw [density, expect_mul, rows]
    refine avg_le fun h => ?_
    by_cases hh' : h ∈ H
    · rw [ite_eq_left hh', one_mul, ite_eq_left hh']
      exact hr h hh'
    · simp [hh']
  have hu : t ^ u ≤ quad H T := by
    rw [show u = (2+r)*4 from rfl, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hv _).trans (rows_to_quad hd hf H hT)
  obtain ⟨A,M,hA,hM,hsc⟩ := hfit n H T hT _ (pow_pos ht u) (half_power ht ht' hupos) hu
  refine ⟨M,hM,?_⟩
  rw [pow_mul, pow_add, pow_mul t u b]
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsc (pow_nonneg ht.le r))
    _).trans (score_to_mass hd hf H hT (pow_nonneg ht.le r) hr hA hM)

theorem step_of_fit (hd : 2 ≤ d) (hp : d+1 < p)
    (hfit : Fits d p) (h : GowersFixedAt d p) : GowersFixedAt (d+1) p := by
  obtain ⟨k,hk,hinv⟩ := bound_of_fixed h
  obtain ⟨m,hm,hM⟩ := large_mass (by omega) hk hinv hfit
  obtain ⟨l,hl,hpoly⟩ := poly_of_mass p (by omega : 2 ≤ d+1) hp
  refine fixed_of_bound (k := m*l*k) (by positivity) ?_
  intro n f hf t ht ht' he
  obtain ⟨M,hMt,hM'⟩ := hM hf ht ht' he
  obtain ⟨q,hq,hq'⟩ := hpoly hf hMt
  have hq'' : t^(m*l) ≤ energy (d+1) (rotate f (fun x => eval x q)) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hM' _).trans hq'
  obtain ⟨u,hu,hu'⟩ := hinv (hf.rotate _) (pow_pos ht _) (half_power ht ht' (by positivity)) hq''
  refine ⟨q+u, (totalDegree_add q u).trans (max_le hq (by omega)), ?_⟩
  rw [pow_mul]
  simpa only [rotate, map_add, PFRLogM.Inverse.expc_add, mul_assoc] using hu'

end BGFixed

end
