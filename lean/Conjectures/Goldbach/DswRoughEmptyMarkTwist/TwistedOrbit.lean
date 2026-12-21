import Mathlib
import Conjectures.Goldbach.DswRoughEmptyMarkTwist.Bridge

section

open OddCarrier Polynomial Finset
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswRoughEmpty

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pattern.Unmarked

def AddCharOn (N : ℕ) (χ : Poly → ℂ) : Prop :=
  (∀ x ∈ vectors N, ‖χ x‖ = 1) ∧
    (∀ x ∈ vectors N, ∀ z ∈ vectors N, χ (x + z) = χ x * χ z)

def twistedSign (N : ℕ) (F : Poly) (χ : Poly → ℂ) (P : Poly) : ℂ :=
  if P - (X : Poly) ^ N ∈ vectors N then (Pattern.Unmarked.duoSign F P : ℂ) * χ (P - (X : Poly) ^ N) else 0

theorem twistedSign_of_monicAt {N : ℕ} {F P : Poly} {χ : Poly → ℂ} (hP : monicAt N P) :
    twistedSign N F χ P = (Pattern.Unmarked.duoSign F P : ℂ) * χ (P - (X : Poly) ^ N) :=
  ite_eq_left (mem_vectors.mpr (diff_degree hP (monicAt_x N)))

theorem twistedSign_norm_le {N : ℕ} {F : Poly} {χ : Poly → ℂ} (hχ : AddCharOn N χ) (P : Poly) :
    ‖twistedSign N F χ P‖ ≤ 1 := by
  unfold twistedSign
  split_ifs with hmem
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hχ.1 _ hmem, mul_one]
    exact duoSign_le F P
  · simp

theorem opposite_cancel_phase {D P H y I Q K z J R : Poly} {n a k b : ℕ}
    (h : PelletLine D P H y I n a k)
    (h' : PelletLine D Q K z J n a k) (ha : 0 < a) (hn : 2 * a + R.natDegree ≤ n)
    (hr : R ∈ FqtPellet.avoid H D) (hs : ¬ R ^ 2 ∣ H) (hl : ¬ R ∣ I)
    (hr' : R ∉ FqtPellet.avoid K D) (f : Frequency) (hb : b * 2 ^ (k + k + 2) ≤ R.natDegree) :
    ‖∑ x ∈ vectors n, phase f x * rowSign D P y I x * rowSign D Q z J x‖ ≤
      (𝓺 : ℝ) ^ n * (3 / (𝓺 : ℝ) ^ b) := by
  obtain ⟨hm, hi, _⟩ := avoid_info h.nonzero hr
  let : Fact (Irreducible R) := ⟨hi⟩
  let : Module.Finite (𝓚) (AdjoinRoot R) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot R) := Module.finite_of_finite (𝓚)
  let : Fintype (AdjoinRoot R) := Fintype.ofFinite _
  let : CharP (AdjoinRoot R) 𝓹 :=
    ((algebraMap (𝓚) (AdjoinRoot R)).charP_iff_charP 𝓹).mp inferInstance
  obtain ⟨w, G, hG, hg⟩ := h.first ha hn hr hs hl
  obtain ⟨V, hV, hv⟩ := h'.other ⟨hm, hi⟩ ha hn hr'
  have hc : ((Fintype.card (AdjoinRoot R)) : ℝ) = (𝓺 : ℝ) ^ R.natDegree := by
    rw [← Nat.card_eq_fintype_card, OddGoldbach.Crt.rc hm, Nat.cast_pow]
  have hφ := full_atPrime hm.ne_zero (show R.natDegree ≤ n by omega)
  have hq : ((𝓺 : ℝ) ^ b) ^ (2 ^ (k + k + 2) : ℕ) ≤ Fintype.card (AdjoinRoot R) := by
    rw [hc, ← pow_mul]
    exact pow_le_pow_right₀ order_gt_one_real.le hb
  have hu := (hG.mul hV).cancel_phase hφ (singleton_nonempty w) f
    (one_le_pow₀ order_gt_one_real.le) hq
  rw [card_singleton, Nat.cast_one, mul_one] at hu
  refine le_trans (le_of_eq (congrArg (fun w : ℂ => ‖w‖) ?_)) hu
  apply sum_congr rfl
  intro x hx
  rw [hg x hx, hv x hx]
  ring

theorem classBound_re {c L : ℕ} {G : Poly → ℂ} {B : ℝ}
    (h : ClassBound c L G B) :
    ClassBound c L (fun x => ((G x).re : ℂ)) B := by
  intro M hm hd z hz
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, ← Complex.re_sum]
  exact (Complex.abs_re_le_norm _).trans (h M hm hd z hz)

theorem classBound_im {c L : ℕ} {G : Poly → ℂ} {B : ℝ}
    (h : ClassBound c L G B) :
    ClassBound c L (fun x => ((G x).im : ℂ)) B := by
  intro M hm hd z hz
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, ← Complex.im_sum]
  exact (Complex.abs_im_le_norm _).trans (h M hm hd z hz)

theorem siftControl_signed_complex {t k b m : ℕ} {δ : ℝ} {F I : Poly}
    {w : Poly → Poly} {g : Poly → ℂ}
    (p : SiftControl t k b δ) (hi : Includes I 1) (hw : Local F I t w)
    (hm : OddGoldbach.budget t k ≤ m)
    (hg : ClassBound m (OddGoldbach.budget t k) g (3 / (𝓺 : ℝ) ^ b))
    (h1 : ∀ x, ‖g x‖ ≤ 1) :
    ‖∑ x ∈ live m t F w, g x‖ ≤ 6 * ((𝓺 : ℝ) ^ m * offMass t F I) * δ := by
  have hre := p.signed hi hw hm (classBound_re hg) (fun x => (Complex.abs_re_le_norm _).trans (h1 x))
  have him := p.signed hi hw hm (classBound_im hg) (fun x => (Complex.abs_im_le_norm _).trans (h1 x))
  have hnorm : ‖∑ x ∈ live m t F w, g x‖ ≤
      |(∑ x ∈ live m t F w, g x).re| + |(∑ x ∈ live m t F w, g x).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  rw [Complex.re_sum, Complex.im_sum] at hnorm
  linarith [hnorm, hre, him]

theorem mul_pow_char_mem_vectors {D U : Poly} {c N : ℕ}
    (hD : D ≠ 0) (hc : D.natDegree + 𝓹 * c ≤ N) (hU : U ∈ vectors c) :
    D * U ^ 𝓹 ∈ vectors N := by
  by_cases hU0 : U = 0
  · rw [hU0, zero_pow char_pos.ne', mul_zero]
    exact zero_mem_vectors N
  · have hUd : U.natDegree < c := short_degree hU hU0
    have hmul_ne : D * U ^ 𝓹 ≠ 0 := mul_ne_zero hD (pow_ne_zero 𝓹 hU0)
    rw [mem_vectors, degree_eq_natDegree hmul_ne, natDegree_mul hD (pow_ne_zero 𝓹 hU0), natDegree_pow]
    have hlt : D.natDegree + 𝓹 * U.natDegree < N := by
      have hp : 𝓹 * (U.natDegree + 1) ≤ 𝓹 * c := Nat.mul_le_mul_left 𝓹 (by omega)
      have hpos := char_pos
      rw [mul_add, mul_one] at hp
      omega
    exact_mod_cast hlt

theorem active_classes_twisted {N c m t a_s k_s U b : ℕ} {a : 𝓚} {h D P I : Poly} {χ : Poly → ℂ}
    (ha0 : a ≠ 0) (hh_top : h - C (1 - a) * (X : Poly) ^ N ∈ vectors N)
    (hact : Active (-(C a⁻¹ * h)) D P a_s k_s U)
    (hd : D.Monic) (hs : Squarefree D) (hp : monicAt N P)
    (hc : D.natDegree + 𝓹 * c ≤ N)
    (hi : I ≠ 0) (hm : I.natDegree + m ≤ c) (ht : I.natDegree + t < U)
    (h₁ : 0 < a_s) (h₂ : 3 * a_s + t ≤ m) (h₃ : b * 2 ^ (k_s + k_s + 2) ≤ U)
    (hχ : AddCharOn N χ) :
    ClassBound m t (fun z => twistedSign N (-(C a⁻¹ * h)) χ (P - D * (I * z) ^ 𝓹))
      (3 / (𝓺 : ℝ) ^ b) := by
  let F_t := -(C a⁻¹ * h)
  let Q := C a * P + h
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha0
  have hq : monicAt N Q := affine_monicAt hp hh_top
  obtain ⟨hP_reg, hF_reg, R, hR, hr_sq, hr_not, hRU⟩ := hact
  have hQ_wron : OddGoldbach.wronskian D Q =
      C (-a) * OddGoldbach.wronskian D (F_t - P) := by
    dsimp only [Q, F_t]
    rw [affine_eq_neg_scale ha0 h P, wronskian_C_mul]
  have hQ_reg : Regular D (OddGoldbach.wronskian D Q) a_s k_s := by
    rw [hQ_wron]
    exact (regular_C_mul hna).mpr hF_reg
  have hu := hP_reg.line hd hs hp.1 (show D.natDegree + 𝓹 * c ≤ P.natDegree + (𝓹 - 1) by
    rw [hp.2]; omega)
  have hv := hQ_reg.line hd hs hq.1 (show D.natDegree + 𝓹 * c ≤ Q.natDegree + (𝓹 - 1) by
    rw [hq.2]; omega)
  obtain ⟨α, hα⟩ := exists_pth_root a
  have hα0 : α ≠ 0 := by
    intro hz
    rw [hz, zero_pow char_pos.ne'] at hα
    exact ha0 hα.symm
  intro L hl hL z hz
  have hli : I * L ≠ 0 := mul_ne_zero hi hl
  have hlen : (I * L).natDegree + (m - L.natDegree) ≤ c := by
    rw [natDegree_mul hi hl]
    omega
  have hz' : I * z ∈ vectors c :=
    vector_raise ((vector_mul hi).mpr hz) (by omega : I.natDegree + L.natDegree ≤ c)
  have hu' := plain_line hu hz' hli hlen
  have hli_Q : C α * (I * L) ≠ 0 := mul_ne_zero (C_ne_zero.mpr hα0) hli
  have hlen_Q : (C α * (I * L)).natDegree + (m - L.natDegree) ≤ c := by
    rw [natDegree_C_mul hα0]
    exact hlen
  have hv' := plain_line hv (scale_mem_vectors α hz') hli_Q hlen_Q
  have hpn : ¬ R ∣ I * L := fun hdiv => by
    have hdeg := natDegree_le_of_dvd hdiv hli
    rw [natDegree_mul hi hl] at hdeg
    omega
  have hra : R.natDegree ≤ a_s := by
    obtain ⟨hmR, hiR, hfR⟩ := (mem_factors hP_reg.1).mp hR
    exact hP_reg.2.1.2 R hmR hiR hfR
  have hx : R ∉ FqtPellet.avoid (OddGoldbach.wronskian D Q) D := by
    rw [plain_factors hv, hQ_wron, factors_C_mul hna, mem_factors hF_reg.1]
    exact fun h0 => hr_not h0.2.2
  have hstep_mem : ∀ x ∈ vectors (m - L.natDegree), -(D * (I * L * x) ^ 𝓹) ∈ vectors N := by
    intro x hx_mem
    have hILx : I * L * x ∈ vectors c :=
      vector_raise ((vector_mul hli).mpr hx_mem) hlen
    exact vectors_neg (mul_pow_char_mem_vectors hd.ne_zero hc hILx)
  let ψ : Poly → ℂ := fun x => χ (-(D * (I * L * x) ^ 𝓹))
  have hψ1 : ∀ x ∈ vectors (m - L.natDegree), ‖ψ x‖ = 1 :=
    fun x hx_mem => hχ.1 _ (hstep_mem x hx_mem)
  have hψ2 : ∀ x₁ ∈ vectors (m - L.natDegree), ∀ x₂ ∈ vectors (m - L.natDegree),
      ψ (x₁ + x₂) = ψ x₁ * ψ x₂ := by
    intro x₁ hx₁ x₂ hx₂
    dsimp only [ψ]
    have hlin : -(D * (I * L * (x₁ + x₂)) ^ 𝓹) =
        -(D * (I * L * x₁) ^ 𝓹) + -(D * (I * L * x₂) ^ 𝓹) := by
      rw [mul_add, add_pow_char]
      ring
    rw [hlin]
    exact hχ.2 _ (hstep_mem x₁ hx₁) _ (hstep_mem x₂ hx₂)
  obtain ⟨f, hf⟩ := exists_frequency_of_addChar ψ hψ1 hψ2
  have hbase_mem : P - (X : Poly) ^ N - D * (I * z) ^ 𝓹 ∈ vectors N := by
    rw [sub_eq_add_neg]
    exact vectors_add (mem_vectors.mpr (diff_degree hp (monicAt_x N)))
      (vectors_neg (mul_pow_char_mem_vectors hd.ne_zero hc hz'))
  have he' := opposite_cancel_phase hu' hv' h₁ (by omega : 2 * a_s + R.natDegree ≤ m - L.natDegree)
    (by rwa [plain_factors hu]) hr_sq hpn hx f (h₃.trans hRU)
  have hfactor :
      ∑ x ∈ vectors (m - L.natDegree),
        twistedSign N F_t χ (P - D * (I * (z + L * x)) ^ 𝓹) =
      χ (P - (X : Poly) ^ N - D * (I * z) ^ 𝓹) *
        ∑ x ∈ vectors (m - L.natDegree),
          phase f x * rowSign D P (I * z) (I * L) x *
            rowSign D Q (C α * (I * z)) (C α * (I * L)) x := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx_mem => ?_
    have hsplit : P - D * (I * (z + L * x)) ^ 𝓹 - (X : Poly) ^ N =
        (P - (X : Poly) ^ N - D * (I * z) ^ 𝓹) + -(D * (I * L * x) ^ 𝓹) := by
      rw [mul_add, add_pow_char]
      ring
    have hmem_x : P - D * (I * (z + L * x)) ^ 𝓹 - (X : Poly) ^ N ∈ vectors N := by
      rw [hsplit]
      exact vectors_add hbase_mem (hstep_mem x hx_mem)
    have hχ_split : χ (P - D * (I * (z + L * x)) ^ 𝓹 - (X : Poly) ^ N) =
        χ (P - (X : Poly) ^ N - D * (I * z) ^ 𝓹) * phase f x := by
      rw [hsplit, hχ.2 _ hbase_mem _ (hstep_mem x hx_mem)]
      exact congrArg _ (hf x hx_mem)
    have hP_arg : P - D * (I * z + I * L * x) ^ 𝓹 = P - D * (I * (z + L * x)) ^ 𝓹 := by
      congr 2; ring
    have hQ_arg : Q - D * (C α * (I * z) + C α * (I * L) * x) ^ 𝓹 =
        C (-a) * (F_t - (P - D * (I * (z + L * x)) ^ 𝓹)) := by
      have hα_pow : (C α : Poly) ^ 𝓹 = C a := by rw [← C_pow, hα]
      have hpow : (C α * (I * z) + C α * (I * L) * x) ^ 𝓹 =
          C a * (I * (z + L * x)) ^ 𝓹 := by
        rw [show C α * (I * z) + C α * (I * L) * x = C α * (I * (z + L * x)) by ring,
          mul_pow, hα_pow]
      rw [hpow]
      dsimp only [Q, F_t]
      rw [← affine_eq_neg_scale ha0 h (P - D * (I * (z + L * x)) ^ 𝓹)]
      ring
    have hQ_sign : rowSign D Q (C α * (I * z)) (C α * (I * L)) x =
        ((OddGoldbach.μ (F_t - (P - D * (I * (z + L * x)) ^ 𝓹)) : ℝ) : ℂ) := by
      unfold rowSign
      rw [hQ_arg, mu_C_mul hna]
    rw [twistedSign, ite_eq_left hmem_x, Pattern.Unmarked.duoSign, hχ_split, Complex.ofReal_mul, hQ_sign]
    unfold rowSign
    rw [hP_arg]
    ring
  rw [hfactor, norm_mul, hχ.1 _ hbase_mem, one_mul]
  exact he'

structure TwistedOrbit (a : 𝓚) (h I A D : Poly) (N t s m c a_s r U k b : ℕ) (δ : ℝ) : Prop where
  control : SiftControl t k b δ
  unit_a : a ≠ 0
  top_h : h - C (1 - a) * (X : Poly) ^ N ∈ vectors N
  anchor : monicAt N A
  safe : Safe (-(C a⁻¹ * h)) I A
  fixed : I.Monic
  includes : Includes I 1
  direction : D ∈ primes s
  large : t < s
  size : I.natDegree + m ≤ N
  step : s + (𝓹 - 1) * I.natDegree + 𝓹 * c ≤ m
  single : I.natDegree + OddGoldbach.budget t k < U
  smooth : 0 < a_s
  line : 3 * a_s + OddGoldbach.budget t k ≤ c
  decay : b * 2 ^ (r + r + 2) ≤ U

namespace TwistedOrbit

variable {a : 𝓚} {h I A D : Poly} {N t s m c a_s r U k b : ℕ} {δ : ℝ}
variable (o : TwistedOrbit a h I A D N t s m c a_s r U k b δ)

abbrev targetF (_o : TwistedOrbit a h I A D N t s m c a_s r U k b δ) : Poly := -(C a⁻¹ * h)

include o in
theorem degree {x : Poly} (hx : x ∈ vectors m) : monicAt N (A + I * x) :=
  monicAt_add o.anchor (mem_vectors.mp (vector_raise ((vector_mul o.fixed.ne_zero).mpr hx) o.size))

include o in
theorem average_complex (w : Poly → ℂ) :
    (𝓺 : ℂ) ^ c *
        (∑ x ∈ sifted m t o.targetF A I,
          (flag o.targetF D (A + I * x) a_s r U : ℂ) * w (A + I * x)) =
      ∑ x ∈ vectors m, (flag o.targetF D (A + I * x) a_s r U : ℂ) *
        ∑ z ∈ live c t o.targetF (fun z => A + I * x - D * (I * z) ^ 𝓹),
          w (A + I * x - D * (I * z) ^ 𝓹) := by
  let f (x : Poly) : ℂ :=
    if rough t (A + I * x) ∧ rough t (o.targetF - (A + I * x))
    then (flag o.targetF D (A + I * x) a_s r U : ℂ) * w (A + I * x) else 0
  have hd : monicAt s D := ⟨(mem_primes.mp o.direction).1, (mem_primes.mp o.direction).2.2⟩
  rw [sifted, sum_filter]
  change (𝓺 : ℂ) ^ c * (∑ x ∈ vectors m, f x) = _
  rw [show (𝓺 : ℂ) ^ c = ((vectors c).card : ℂ) by rw [card_vectors]; norm_cast,
    ← nsmul_eq_mul, ← sum_const]
  calc
    _ = ∑ z ∈ vectors c, ∑ x ∈ vectors m, f (x + -(D * I ^ (𝓹 - 1) * z ^ 𝓹)) := by
      refine sum_congr rfl fun z hz => (sum_shift ?_ f).symm
      rw [mem_vectors, degree_neg]
      exact mem_vectors.mp (Pick.step_mem hd ⟨o.fixed, rfl⟩
        (o.step.trans (Nat.le_add_right _ _)) hz)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [Pattern.Unmarked.live, sum_filter, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      have h0 : flag o.targetF D (A + I * x - D * (I * z) ^ 𝓹) a_s r U =
          flag o.targetF D (A + I * x) a_s r U := by
        rw [show A + I * x - D * (I * z) ^ 𝓹 = A + I * x + D * (-(I * z)) ^ 𝓹 by
          rw [char_odd.neg_pow]; ring, flag_move]
      simp only [f, show A + I * (x + -(D * I ^ (𝓹 - 1) * z ^ 𝓹)) =
        A + I * x - D * (I * z) ^ 𝓹 by rw [mul_pow, ← pow_pred I]; ring, h0, mul_ite, mul_zero]

include o in
theorem average_real (w : Poly → ℝ) :
    (𝓺 : ℝ) ^ c *
        (∑ x ∈ sifted m t o.targetF A I,
          flag o.targetF D (A + I * x) a_s r U * w (A + I * x)) =
      ∑ x ∈ vectors m, flag o.targetF D (A + I * x) a_s r U *
        ∑ z ∈ live c t o.targetF (fun z => A + I * x - D * (I * z) ^ 𝓹),
          w (A + I * x - D * (I * z) ^ 𝓹) := by
  have hc := o.average_complex (fun P => (w P : ℂ))
  apply Complex.ofReal_injective
  push_cast
  exact hc

include o in
theorem selected_lower :
    offMass t o.targetF I * (∑ x ∈ vectors m, flag o.targetF D (A + I * x) a_s r U) ≤
      2 * (∑ x ∈ sifted m t o.targetF A I, flag o.targetF D (A + I * x) a_s r U) := by
  have hh := o.average_real (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (show 0 < (𝓺 : ℝ) ^ c by positivity)
  rw [mul_left_comm ((𝓺 : ℝ) ^ c) 2, hh, ← mul_assoc, mul_sum, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hx := o.control.lower o.includes
    (local_orbit ((safe_move o.targetF I A x).mpr o.safe) (Pick.prime_rough o.direction o.large))
    (show OddGoldbach.budget t k ≤ c by have := o.line; omega)
  rw [mul_left_comm 2, mul_comm _ (flag _ _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left hx (flag_range _ _ _ _ _ _).1

include o in
theorem selected_signed_complex {χ : Poly → ℂ} (hχ : AddCharOn N χ) :
    ‖∑ x ∈ sifted m t o.targetF A I,
        (flag o.targetF D (A + I * x) a_s r U : ℂ) * twistedSign N o.targetF χ (A + I * x)‖ ≤
      6 * ((𝓺 : ℝ) ^ m * offMass t o.targetF I) * δ := by
  apply le_of_mul_le_mul_left _ (show 0 < (𝓺 : ℝ) ^ c by positivity)
  have hqnorm : ‖(𝓺 : ℂ) ^ c‖ = (𝓺 : ℝ) ^ c := by
    rw [norm_pow, Complex.norm_natCast]
  conv_lhs => rw [← hqnorm, ← norm_mul, o.average_complex (twistedSign N o.targetF χ)]
  refine (norm_sum_le _ _).trans ?_
  let bound := 6 * ((𝓺 : ℝ) ^ c * offMass t o.targetF I) * δ
  calc
    _ ≤ ∑ _x ∈ vectors m, bound := by
      refine sum_le_sum fun x hx => ?_
      unfold Pattern.Unmarked.flag
      split
      next ha_act =>
        rw [Complex.ofReal_one, one_mul]
        obtain ⟨hd, he, hdeg⟩ := mem_primes.mp o.direction
        have hp := o.degree hx
        have hstep_deg : D.natDegree + 𝓹 * (I.natDegree + c) ≤ N := by
          rw [mul_add]
          have hh := congrArg (· * I.natDegree) char_pred
          rw [add_mul, one_mul] at hh
          have := o.size
          have := o.step
          omega
        have hclass := active_classes_twisted o.unit_a o.top_h ha_act hd he.squarefree hp
          hstep_deg o.fixed.ne_zero (le_refl (I.natDegree + c)) o.single o.smooth o.line o.decay hχ
        exact siftControl_signed_complex o.control o.includes
          (local_orbit ((safe_move o.targetF I A x).mpr o.safe)
            (Pick.prime_rough o.direction o.large))
          (by have := o.line; omega) hclass (fun z => twistedSign_norm_le hχ _)
      · rw [Complex.ofReal_zero, zero_mul, norm_zero]
        have := o.control.positive
        have := off_pos t o.targetF I
        unfold bound
        positivity
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_vectors, Nat.cast_pow]
      unfold bound
      ring

end TwistedOrbit

theorem by_class_complex {ι : Type*} [DecidableEq ι] {S : Finset Poly}
    {f : Poly → ℂ} {p : Poly → ℝ} {β : ℝ} (d : Poly → ι)
    (h : ∀ i ∈ S.image d,
      ‖∑ x ∈ S.filter (fun x => d x = i), f x‖ ≤ β * ((S.filter (fun x => d x = i)).card : ℝ))
    (hp : ∀ x ∈ S, 0 ≤ p x)
    (he : ∀ x ∈ S, ∀ y ∈ S, d x = d y → p x = p y) :
    ‖∑ x ∈ S, (p x : ℂ) * f x‖ ≤ β * ∑ x ∈ S, p x := by
  have hw : ∀ x ∈ S, d x ∈ S.image d := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hw, ← sum_fiberwise_of_maps_to hw p, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  have hs := h (d x) (hw x hx)
  have hp' (y : Poly) (hy : y ∈ S.filter fun y => d y = d x) : p y = p x :=
    he y (mem_filter.mp hy).1 x hx (mem_filter.mp hy).2
  rw [sum_congr rfl (fun y hy => congrArg (fun r : ℝ => (r : ℂ) * f y) (hp' y hy)), ← mul_sum,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp x hx),
    sum_congr rfl hp', sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hs (hp x hx)).trans_eq (by ring)

theorem l1_change_complex {S : Finset Poly} {f : Poly → ℂ} {g p : Poly → ℝ} {ε : ℝ}
    (hf : ∀ x ∈ S, ‖f x‖ ≤ 1)
    (he : (∑ x ∈ S, |g x - p x|) ≤ ε) :
    ‖∑ x ∈ S, ((g x - p x : ℝ) : ℂ) * f x‖ ≤ ε := by
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans he)
  intro x hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x hx)

set_option maxHeartbeats 500000 in
theorem sharpen_complex {X S : Finset Poly} {f : Poly → ℂ} {g p : Poly → ℝ} {β L V ε : ℝ}
    (hb : 0 ≤ β) (hb' : β ≤ 1) (hl : 0 ≤ L)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ 1)
    (h0 : V * (∑ x ∈ X, g x) ≤ 2 * ∑ x ∈ S, g x)
    (h1 : ‖∑ x ∈ S, (g x : ℂ) * f x‖ ≤ 6 * ε)
    (he : (∑ x ∈ S, |g x - p x|) ≤ ε)
    (hc : ‖∑ x ∈ S, ((L - p x : ℝ) : ℂ) * f x‖ ≤ β * ∑ x ∈ S, (L - p x)) :
    L * ‖∑ x ∈ S, f x‖ + β * V * (∑ x ∈ X, g x) / 2 ≤ β * L * S.card + 8 * ε := by
  have hq := l1_change_complex hf he
  have hu := (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans he)
  rw [sum_sub_distrib] at hu
  have hx := mul_le_mul_of_nonneg_left hu hb
  have hy := mul_le_mul_of_nonneg_left h0 hb
  have he₀ : 0 ≤ ε := le_trans (sum_nonneg fun _ _ => abs_nonneg _) he
  have he₁ := mul_le_of_le_one_left he₀ hb'
  have hv : L * ‖∑ x ∈ S, f x‖ ≤ β * (∑ x ∈ S, (L - p x)) + 6 * ε + ε := by
    have hLnorm : ‖(L : ℂ)‖ = L := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
    conv_lhs => rw [← hLnorm, ← norm_mul]
    have hsplit : (L : ℂ) * (∑ x ∈ S, f x) =
        (∑ x ∈ S, ((L - p x : ℝ) : ℂ) * f x) + (∑ x ∈ S, (g x : ℂ) * f x) -
          ∑ x ∈ S, ((g x - p x : ℝ) : ℂ) * f x := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      push_cast
      ring
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hc h1)) hq)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hv
  linarith

structure TwistedStage (a : 𝓚) (h I B : Poly) (N t s m c l a_s r U k b j n : ℕ) (δ : ℝ) : Prop where
  control : SiftControl t k b δ
  unit_a : a ≠ 0
  top_h : h - C (1 - a) * (X : Poly) ^ N ∈ vectors N
  base : monicAt s B
  fixed : I.Monic
  includes : Includes I 1
  density : OriginDensity I B l
  length : I.natDegree + l ≤ s
  size : I.natDegree + m ≤ N
  step : s + (𝓹 - 1) * I.natDegree + 𝓹 * c ≤ m
  single : I.natDegree + OddGoldbach.budget t k < U
  smooth : 0 < a_s
  line : 3 * a_s + OddGoldbach.budget t k ≤ c
  decay : b * 2 ^ (r + r + 2) ≤ U
  tail : OriginTail δ j
  sieve : t ≤ c
  depth : 3 + 8 * t ≤ l
  rank : j < c
  modulus : ((fixedMod j) ^ 𝓹).natDegree + 𝓹 ≤ l
  top : n + 𝓹 * (j + 1) ≤ l + 𝓹 * c + 𝓹 * I.natDegree

namespace TwistedStage

variable {a : 𝓚} {h I B A D : Poly} {N t s m c l a_s r U k b j n : ℕ} {δ β : ℝ}
variable (u₀ : TwistedStage a h I B N t s m c l a_s r U k b j n δ)

abbrev targetF (_u₀ : TwistedStage a h I B N t s m c l a_s r U k b j n δ) : Poly := -(C a⁻¹ * h)

include u₀ in
theorem orbit (ha : monicAt N A) (hs : Safe u₀.targetF I A) (hd : D ∈ primeDirections I B l) :
    TwistedOrbit a h I A (B + I * D) N t s m c a_s r U k b δ := by
  have hh := primeDirections_degree u₀.fixed.ne_zero u₀.base u₀.length hd
  have hp : B + I * D ∈ primes s := mem_primes.mpr ⟨hh.1, (mem_filter.mp hd).2, hh.2⟩
  have := u₀.length
  have := u₀.depth
  exact ⟨u₀.control, u₀.unit_a, u₀.top_h, ha, hs, u₀.fixed, u₀.includes, hp, by omega,
    u₀.size, u₀.step, u₀.single, u₀.smooth, u₀.line, u₀.decay⟩

include u₀ in
theorem selected (ha : monicAt N A) (hs : Safe u₀.targetF I A) :
    offMass t u₀.targetF I * (∑ x ∈ vectors m, hits u₀.targetF I B (A + I * x) l a_s r U) ≤
      2 * ∑ x ∈ sifted m t u₀.targetF A I, hits u₀.targetF I B (A + I * x) l a_s r U := by
  rw [show (∑ x ∈ vectors m, hits u₀.targetF I B (A + I * x) l a_s r U) =
    ∑ d ∈ primeDirections I B l, ∑ x ∈ vectors m, flag u₀.targetF (B + I * d) (A + I * x) a_s r U
    from sum_comm]
  conv_rhs => unfold hits; rw [sum_comm]
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun d hd => (u₀.orbit ha hs hd).selected_lower

include u₀ in
theorem signed_complex {χ : Poly → ℂ} (hχ : AddCharOn N χ)
    (ha : monicAt N A) (hs : Safe u₀.targetF I A) :
    ‖∑ x ∈ sifted m t u₀.targetF A I,
        (hits u₀.targetF I B (A + I * x) l a_s r U : ℂ) * twistedSign N u₀.targetF χ (A + I * x)‖ ≤
      6 * ((𝓺 : ℝ) ^ m * offMass t u₀.targetF I * (primeDirections I B l).card * δ) := by
  have heq : (∑ x ∈ sifted m t u₀.targetF A I,
      (hits u₀.targetF I B (A + I * x) l a_s r U : ℂ) * twistedSign N u₀.targetF χ (A + I * x)) =
      ∑ d ∈ primeDirections I B l, ∑ x ∈ sifted m t u₀.targetF A I,
        (flag u₀.targetF (B + I * d) (A + I * x) a_s r U : ℂ) *
          twistedSign N u₀.targetF χ (A + I * x) := by
    simp only [hits, Complex.ofReal_sum, sum_mul]
    exact sum_comm
  rw [heq]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ =>
    6 * ((𝓺 : ℝ) ^ m * offMass t u₀.targetF I) * δ)
    fun d hd => (u₀.orbit ha hs hd).selected_signed_complex hχ).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul]
  ring

include u₀ in
theorem variation (A : Poly) :
    (∑ x ∈ sifted m t u₀.targetF A I, |hits u₀.targetF I B (A + I * x) l a_s r U -
      originProject (advance I j) n (fun z => hits u₀.targetF I B (A + I * z) l a_s r U) x|) ≤
      (𝓺 : ℝ) ^ m * offMass t u₀.targetF I * (primeDirections I B l).card * δ := by
  refine u₀.tail (G := fun d x => flag u₀.targetF (B + I * d) (A + I * x) a_s r U)
    u₀.fixed.ne_zero u₀.base u₀.length u₀.step u₀.control.pos u₀.sieve u₀.depth
    u₀.rank u₀.modulus (dvd_refl _) u₀.top u₀.density ?_ ?_
  · intro d _ x _
    rw [abs_of_nonneg (flag_range _ _ _ _ _ _).1]
    exact (flag_range _ _ _ _ _ _).2
  intro d _ z _ x _
  rw [show A + I * (x + (B + I * d) * I ^ (𝓹 - 1) * z ^ 𝓹) =
    A + I * x + (B + I * d) * (I * z) ^ 𝓹 by rw [mul_pow, ← pow_pred I]; ring, flag_move]

include u₀ in
theorem improve_complex {χ : Poly → ℂ} (hχ : AddCharOn N χ)
    (ha : monicAt N A) (hs : Safe u₀.targetF I A) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hc : ∀ p : Poly → ℝ, (∀ x, 0 ≤ p x) →
      (∀ x y : Poly, x - y ∈ shifts (advance I j) n → p x = p y) →
      ‖∑ x ∈ sifted m t u₀.targetF A I, (p x : ℂ) * twistedSign N u₀.targetF χ (A + I * x)‖ ≤
        β * ∑ x ∈ sifted m t u₀.targetF A I, p x) :
    ‖∑ x ∈ sifted m t u₀.targetF A I, twistedSign N u₀.targetF χ (A + I * x)‖ +
      (β * offMass t u₀.targetF I / 2) *
        ((∑ x ∈ vectors m, hits u₀.targetF I B (A + I * x) l a_s r U) /
          (primeDirections I B l).card) ≤
      (β + 16 * δ) * (sifted m t u₀.targetF A I).card := by
  let L : ℝ := (primeDirections I B l).card
  have hl : 0 < L := Nat.cast_pos.mpr (card_pos.mpr u₀.density.nonempty)
  let g (x : Poly) := hits u₀.targetF I B (A + I * x) l a_s r U
  let p := originProject (advance I j) n g
  have hL (x : Poly) : g x ≤ L := by
    unfold g hits L
    exact (sum_le_sum fun d _ => (flag_range _ _ _ _ _ _).2).trans_eq
      (by rw [sum_const, nsmul_eq_mul, mul_one])
  have hp := hc (fun x => L - p x) (fun x => sub_nonneg.mpr (projected_le _ _ hL x))
    (fun _ _ h => congrArg (L - ·) (projected_same h g))
  have hh := sharpen_complex hb hb' hl.le (fun x _ => twistedSign_norm_le hχ _)
    (u₀.selected ha hs) (u₀.signed_complex hχ ha hs) (u₀.variation A) hp
  have h0 : (𝓺 : ℝ) ^ m * offMass t u₀.targetF I ≤ 2 * ((sifted m t u₀.targetF A I).card : ℝ) :=
    u₀.control.lower u₀.includes (local_affine hs (fun _ _ => Iff.rfl))
      (by have := u₀.step; have := u₀.line; have := Cost.scaled c; omega)
  have h1 := mul_le_mul_of_nonneg_right h0 (mul_nonneg hl.le u₀.control.positive.le)
  apply le_of_mul_le_mul_left _ hl
  rw [mul_add, mul_left_comm L (β * offMass t u₀.targetF I / 2), mul_div_cancel₀ _ hl.ne']
  unfold L at *
  linarith

end TwistedStage

def totalTwisted (N : ℕ) (F : Poly) (χ : Poly → ℂ) (t : ℕ) (S : Finset Poly) : ℂ :=
  ∑ P ∈ kept F t S, twistedSign N F χ P

def TwistedBoxBound (F : Poly) (χ : Poly → ℂ) (N t : ℕ) (I : Poly) (h : ℕ) (β : ℝ) : Prop :=
  ∀ A : Poly, monicAt N A →
    ‖totalTwisted N F χ t (rect N I h A)‖ ≤ β * (kept F t (rect N I h A)).card

def TwistedGain (N : ℕ) (F : Poly) (χ : Poly → ℂ) (t : ℕ) (S : Finset Poly) (β : ℝ)
    (g : Poly → ℝ) : Prop :=
  ‖totalTwisted N F χ t S‖ + ∑ P ∈ S, g P ≤ β * (kept F t S).card

theorem param_sum_complex {N m h : ℕ} {A I : Poly}
    (ha : monicAt N A) (hi : I.Monic) (hm : m + I.natDegree + h = N) (f : Poly → ℂ) :
    (∑ P ∈ rect N I h A, f P) = ∑ x ∈ vectors m, f (A + I * x) := by
  symm
  exact sum_bij (fun x _ => A + I * x)
    (fun x hx => (param ha hi hm).mpr ⟨x, hx, rfl⟩)
    (fun _ _ _ _ he => mul_left_cancel₀ hi.ne_zero (add_left_cancel he))
    (fun _ hp => by obtain ⟨x, hx, he⟩ := (param ha hi hm).mp hp; exact ⟨x, hx, he⟩) (fun _ _ => rfl)

theorem kept_sum_complex {N m h t : ℕ} {A I F : Poly}
    (ha : monicAt N A) (hi : I.Monic) (hm : m + I.natDegree + h = N) (f : Poly → ℂ) :
    (∑ P ∈ kept F t (rect N I h A), f P) = ∑ x ∈ sifted m t F A I, f (A + I * x) := by
  rw [kept, sum_filter, param_sum_complex ha hi hm, sifted, sum_filter]

theorem merge_complex {N h j t : ℕ} {A I J F : Poly} {χ : Poly → ℂ} {β : ℝ} {g : Poly → ℝ}
    (hi : I ∣ J) (hj : h ≤ j) (hn : j ≤ N)
    (hg : ∀ P ∈ rect N I h A, TwistedGain N F χ t (rect N J j P) β g) :
    TwistedGain N F χ t (rect N I h A) β g := by
  let S := rect N I h A
  have hw : ∀ P ∈ S, digits J j P ∈ S.image (digits J j) := fun _ hp => mem_image_of_mem _ hp
  have hh (T : Finset Poly) : TwistedGain N F χ t T β g ↔
      ‖∑ P ∈ T, if rough t P ∧ rough t (F - P) then twistedSign N F χ P else 0‖ +
      ∑ P ∈ T, g P ≤ β * ∑ P ∈ T, (if rough t P ∧ rough t (F - P) then 1 else (0 : ℝ)) := by
    rw [TwistedGain, totalTwisted, kept, sum_filter, sum_boole]
  rw [hh, ← sum_fiberwise_of_maps_to hw, ← sum_fiberwise_of_maps_to hw g,
    ← sum_fiberwise_of_maps_to hw (fun P => if rough t P ∧ rough t (F - P) then (1 : ℝ) else 0)]
  refine (add_le_add (norm_sum_le _ _) le_rfl).trans ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨P, hP, rfl⟩ := mem_image.mp hu
  unfold S at *
  rw [rect_fiber hi hj hn hP]
  exact (hh _).mp (hg P hP)

theorem TwistedBoxBound.weight {N h j t : ℕ} {A I J F : Poly} {χ : Poly → ℂ} {β : ℝ}
    (hc : TwistedBoxBound F χ N t J j β) (hi : I ∣ J) (hj : h ≤ j) (hn : j ≤ N)
    (p : Poly → ℝ) (hp : ∀ P, 0 ≤ p P)
    (he : ∀ x ∈ rect N I h A, ∀ y ∈ rect N I h A, digits J j x = digits J j y → p x = p y) :
    ‖∑ x ∈ kept F t (rect N I h A), (p x : ℂ) * twistedSign N F χ x‖ ≤
      β * ∑ x ∈ kept F t (rect N I h A), p x := by
  refine by_class_complex (digits J j) ?_ (fun x _ => hp x) (fun x hx y hy =>
    he x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
  intro u hu
  obtain ⟨P, hP, rfl⟩ := mem_image.mp hu
  have hx := (mem_filter.mp hP).1
  rw [kept, filter_comm, rect_fiber hi hj hn hx]
  exact hc P (mem_box.mp hx).1

theorem TwistedBoxBound.lift {N m h j n t : ℕ} {A I J F : Poly} {χ : Poly → ℂ} {β : ℝ}
    (hc : TwistedBoxBound F χ N t (I * J) j β)
    (ha : monicAt N A) (hi : I.Monic) (hm : m + I.natDegree + h = N)
    (hj : h ≤ j) (hn : n + I.natDegree + j = N)
    (p : Poly → ℝ) (hp : ∀ x, 0 ≤ p x)
    (he : ∀ x y : Poly, x - y ∈ shifts J n → p x = p y) :
    ‖∑ x ∈ sifted m t F A I, (p x : ℂ) * twistedSign N F χ (A + I * x)‖ ≤
      β * ∑ x ∈ sifted m t F A I, p x := by
  have hh := hc.weight (A := A) (dvd_mul_right I J) hj (by omega)
    (fun P => p ((P - A) / I)) (fun P => hp _) (by
      intro P hP Q hQ hd
      obtain ⟨x, hx, rfl⟩ := (param ha hi hm).mp hP
      obtain ⟨y, hy, rfl⟩ := (param ha hi hm).mp hQ
      rw [add_sub_cancel_left, add_sub_cancel_left, mul_div_cancel_left₀ _ hi.ne_zero,
        mul_div_cancel_left₀ _ hi.ne_zero]
      exact he x y (along hi hn (mem_box.mp hP).1 (mem_box.mp hQ).1 hd))
  rw [kept_sum_complex ha hi hm, kept_sum ha hi hm] at hh
  simpa only [add_sub_cancel_left, mul_div_cancel_left₀ _ hi.ne_zero] using hh

theorem TwistedStage.gain {a : 𝓚} {h_poly I B A : Poly} {N t s m c l a_s r U k b j n h_top e : ℕ}
    {δ β : ℝ} {χ : Poly → ℂ}
    (u₀ : TwistedStage a h_poly I B N t s m c l a_s r U k b j n δ)
    (hχ : AddCharOn N χ)
    (ha : monicAt N A) (hs : Safe u₀.targetF I A) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hm : m + I.natDegree + h_top = N) (he : h_top ≤ e) (hn : n + I.natDegree + e = N)
    (hc : TwistedBoxBound u₀.targetF χ N t (I * advance I j) e β) :
    TwistedGain N u₀.targetF χ t (rect N I h_top A) (β + 16 * δ)
      (credit u₀.targetF I B l a_s r U t β) := by
  rw [TwistedGain, totalTwisted, kept_sum_complex ha u₀.fixed hm, param_sum ha u₀.fixed hm,
    kept_card ha u₀.fixed hm]
  simp only [credit, ← mul_sum, ← sum_div]
  exact u₀.improve_complex hχ ha hs hb hb' (hc.lift ha u₀.fixed hm he hn)

theorem TwistedBoxBound.coarsen {N h j t : ℕ} {I J F : Poly} {χ : Poly → ℂ} {β : ℝ}
    (hb : TwistedBoxBound F χ N t J j β)
    (hi : I ∣ J) (hh : h ≤ j) (hn : j ≤ N) : TwistedBoxBound F χ N t I h β := by
  intro A _
  have hw := hb.weight (A := A) hi hh hn (fun _ => 1) (by simp) (by intros; rfl)
  simpa only [totalTwisted, Complex.ofReal_one, one_mul, sum_const, nsmul_eq_mul, mul_one] using hw

theorem TwistedBoxBound.enlarge {N h t : ℕ} {I F : Poly} {χ : Poly → ℂ} {β ε : ℝ}
    (hβ : TwistedBoxBound F χ N t I h β) (he : β ≤ ε) :
    TwistedBoxBound F χ N t I h ε := fun A ha =>
  (hβ A ha).trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

theorem trivial_twisted_box {N t : ℕ} {χ : Poly → ℂ} (hχ : AddCharOn N χ)
    (F : Poly) (I : Poly) (h : ℕ) : TwistedBoxBound F χ N t I h 1 := by
  intro A _
  exact (norm_sum_le _ _).trans
    ((sum_le_sum fun P _ => twistedSign_norm_le hχ P).trans_eq
      (by rw [sum_const, nsmul_eq_mul, mul_one, one_mul]))

theorem TwistedBoxBound.all {N t : ℕ} {M F : Poly} {χ : Poly → ℂ} {β : ℝ}
    (hb : TwistedBoxBound F χ N t M 0 β) :
    ‖totalTwisted N F χ t (monics N)‖ ≤ β * (kept F t (monics N)).card := by
  have hh := hb.coarsen (one_dvd M) le_rfl (Nat.zero_le N) _ (monicAt_x N)
  rwa [full_rect] at hh

end
end DswRoughEmpty

end
