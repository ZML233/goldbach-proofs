import Mathlib
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Base

noncomputable section
open MeasureTheory Finset V17
open scoped Classical

namespace Am16Twist

/-- The AM16 angle, in radians. -/
def angle {K : ℕ} (q : ℕ) (x : X K) (n : ℕ) : ℝ :=
  let v := fun n p : ℕ => n.factorization p
  let P := (Finset.range (q+1)).filter Nat.Prime
  let r := n / (∏ p ∈ P, p ^ v n p)
  let b := fun j : ℕ => x (Fin.ofNat (K+1) j)
  2 * Real.pi * ((∑ p ∈ P, (v n p : ℝ) * b p) +
    if r = 1 then 0 else b r)

/-- The AM16 cosine sum with unrestricted real phases. -/
def F16 (G : ℂ → ℂ) (K : ℕ) (a : ℕ → ℝ) (z : ℂ) :=
  rr K z + ∑ n ∈ Finset.Icc 1 K,
    2 * Complex.cos (theta G z + (a n : ℂ) - z * (Real.log n : ℂ)) /
      (Real.sqrt n : ℂ)

variable {K n : ℕ}

theorem idx_val (hn : n ≤ K) : (Fin.ofNat (K+1) n).val = n :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le hn)

theorem angle_eq (x : X K) (hn : 1 ≤ n) (hnK : n ≤ K) :
    angle K x n = 2 * Real.pi * arg K x n := by
  let P := (range (K+1)).filter Nat.Prime
  have hsub : n.primeFactors ⊆ P := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_mem_primeFactors hp).trans hnK)), Nat.prime_of_mem_primeFactors hp⟩
  have hp : (∏ p ∈ P, p ^ n.factorization p) = n := by
    refine (prod_subset hsub ?_).symm.trans
      (Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)).symm
    intro p _ h
    have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp h
    rw [h0, pow_zero]
  unfold angle
  dsimp only
  rw [hp, Nat.div_self hn, ite_eq_left rfl, add_zero]
  congr 1
  calc
    _ = ∑ p ∈ range (K+1), (n.factorization p : ℝ) * x (Fin.ofNat (K+1) p) := by
      apply sum_subset (filter_subset _ _)
      intro p hp' h
      have hnp : ¬ Nat.Prime p := fun hq => h (mem_filter.mpr ⟨hp', hq⟩)
      rw [Nat.factorization_eq_zero_of_not_prime n hnp, Nat.cast_zero, zero_mul]
    _ = arg K x n := by
      rw [← Fin.sum_univ_eq_sum_range]
      unfold arg
      refine sum_congr rfl fun i _ => ?_
      rw [Fin.ofNat_val_eq_self]

def radians (x : X K) (n : ℕ) := 2 * Real.pi * x (Fin.ofNat (K+1) n)

def turns (K : ℕ) (a : ℕ → ℝ) : X K := fun i => a i.val / (2 * Real.pi)

def twisted (x : X K) (g : ℕ → ℝ) : X K := fun i =>
  arg K x i.val + g i.val / (2 * Real.pi)

theorem F16_radians (G : ℂ → ℂ) (x : X K) :
    F16 G K (radians x) = V17.F G K x := rfl

theorem F16_eq (G : ℂ → ℂ) {a : ℕ → ℝ} {x : X K}
    (ha : ∀ n ∈ Icc 1 K, a n = radians x n) :
    F16 G K a = V17.F G K x := by
  rw [← F16_radians]
  funext z
  unfold F16
  refine congrArg (fun a : ℂ => rr K z + a) ?_
  exact sum_congr rfl fun n hn => by rw [ha n hn]

theorem F16_turns (G : ℂ → ℂ) (K : ℕ) (a : ℕ → ℝ) :
    F16 G K a = V17.F G K (turns K a) := by
  apply F16_eq
  intro n hn
  rw [radians, turns, idx_val (mem_Icc.mp hn).2, mul_div_cancel₀ _ (by positivity)]

theorem F16_iff (G : ℂ → ℂ) (K : ℕ) (Q : (ℂ → ℂ) → Prop) :
    (∀ a, Q (F16 G K a)) ↔ (∀ x, Q (V17.F G K x)) :=
  ⟨fun h x => h (radians x), fun h a => (F16_turns G K a).symm ▸ h (turns K a)⟩

theorem twisted_radians (x : X K) (g : ℕ → ℝ) (hn : n ∈ Icc 1 K) :
    (angle K x + g) n = radians (twisted x g) n := by
  obtain ⟨hn, hnK⟩ := mem_Icc.mp hn
  rw [Pi.add_apply, angle_eq x hn hnK, radians, twisted, idx_val hnK,
    mul_add, mul_div_cancel₀ _ (by positivity)]

theorem F16_twist (G : ℂ → ℂ) (x : X K) (g : ℕ → ℝ) :
    F16 G K (angle K x + g) = V17.F G K (twisted x g) :=
  F16_eq G (fun _ hn => twisted_radians x g hn)

theorem F16_zero (G : ℂ → ℂ) (x : X K) :
    F16 G K (angle K x + 0) = V17.F G K (fun i => arg K x i.val) := by
  apply F16_eq
  intro n hn
  rw [add_zero, angle_eq x (mem_Icc.mp hn).1 (mem_Icc.mp hn).2, radians, idx_val (mem_Icc.mp hn).2]

/-- The unit interval measure in each coordinate of μ. -/
abbrev unitInterval : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

theorem integral_rotate_one (b : ℝ) (f : ℝ → ℝ) :
    (∫ y, f (Int.fract (b + y)) ∂unitInterval) = ∫ y, f y ∂unitInterval := by
  let u := fun y : ℝ => f (Int.fract y)
  have hp : Function.Periodic u 1 := fun y => congrArg f (Int.fract_periodic ℝ y)
  calc
    _ = ∫ y in (0:ℝ)..1, u (b + y) := by
      rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
    _ = ∫ y in (0:ℝ)..1, u y := by
      rw [intervalIntegral.integral_comp_add_left, add_zero, hp.intervalIntegral_add_eq b 0,
        zero_add]
    _ = ∫ y, f y ∂unitInterval := by
      rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]
      unfold unitInterval
      rw [← restrict_Ico_eq_restrict_Icc]
      exact setIntegral_congr_fun measurableSet_Ico fun y hy => congrArg f (Int.fract_eq_self.mpr hy)

theorem rotate_one_mp (b : ℝ) :
    MeasurePreserving (fun y : ℝ => Int.fract (b + y)) unitInterval unitInterval := by
  have hm : Measurable (fun y : ℝ => Int.fract (b + y)) := Measurable.fract (by fun_prop)
  refine ⟨hm, ?_⟩
  ext s hs
  apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
  rw [← integral_indicator_one hs,
    ← integral_indicator_one hs, integral_map hm.aemeasurable
      ((measurable_one.indicator hs : Measurable (s.indicator (1 : ℝ → ℝ))).aestronglyMeasurable)]
  exact integral_rotate_one b _

def rotate (s : Finset ℕ) (b y : X K) : X K := fun i =>
  if i.val ∈ s then Int.fract (b i + y i) else y i

theorem rotate_mp (s : Finset ℕ) (b : X K) :
    MeasurePreserving (rotate s b) (μ K) (μ K) := by
  rw [μ_eq_pi]
  let f := fun (i : Fin (K+1)) (u : ℝ) =>
    if i.val ∈ s then Int.fract (b i + u) else u
  refine measurePreserving_pi (fun _ : Fin (K+1) => unitInterval)
    (fun _ => unitInterval) (f := f) ?_
  intro i
  by_cases hi : i.val ∈ s
  · simpa only [f, ite_eq_left hi] using rotate_one_mp (b i)
  · simp only [f, ite_eq_right hi]
    exact MeasurePreserving.id unitInterval

/-- Translate the fresh coordinates by a shift depending on the original sample. -/
def translate (s : Finset ℕ) (b : X K → X K) (w : Ω K) : Ω K :=
  (w.1, rotate s (b w.1) w.2)

theorem translate_mp (s : Finset ℕ) {b : X K → X K} (hb : Measurable b) :
    MeasurePreserving (translate s b) (law K) (law K) := by
  refine (MeasurePreserving.id (μ K)).skew_product (g := fun x => rotate s (b x)) ?_
    (Filter.Eventually.of_forall fun x => (rotate_mp s (b x)).map_eq)
  apply Measurable.of_eval
  intro i
  by_cases hi : i.val ∈ s
  · simp only [Function.uncurry, rotate, ite_eq_left hi]
    apply Measurable.fract
    fun_prop
  · simp only [Function.uncurry, rotate, ite_eq_right hi]
    fun_prop

def primeTurns (K : ℕ) (x : X K) : X K := fun i => arg K x i.val

theorem primeTurns_measurable (K : ℕ) : Measurable (primeTurns K) := by
  unfold primeTurns arg
  fun_prop

def shift (s : Finset ℕ) (w : Ω K) := translate s (primeTurns K) w

theorem shift_mp (K : ℕ) (s : Finset ℕ) :
    MeasurePreserving (shift (K := K) s) (law K) (law K) :=
  translate_mp s (primeTurns_measurable K)

/-- A twist in radians depending only on the auxiliary sample. -/
def noise (s : Finset ℕ) (y : X K) (n : ℕ) : ℝ :=
  if n ∈ s then radians y n else 0

/-- Uniform independent turns on s, multiplicative turns outside s. -/
def mixed (s : Finset ℕ) (w : Ω K) : X K := fun i =>
  if i.val ∈ s then w.2 i else arg K w.1 i.val

theorem mixed_measurable (K : ℕ) (s : Finset ℕ) :
    Measurable (mixed (K := K) s) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i.val ∈ s
  · simp only [mixed, ite_eq_left hi]
    fun_prop
  · simp only [mixed, ite_eq_right hi, arg]
    fun_prop

theorem cos_fract (u v : ℂ) (b : ℝ) :
    Complex.cos (u + ((2 * Real.pi * Int.fract b : ℝ) : ℂ) - v) =
    Complex.cos (u + ((2 * Real.pi * b : ℝ) : ℂ) - v) := by
  rw [show u + ((2 * Real.pi * Int.fract b : ℝ) : ℂ) - v =
    u + ((2 * Real.pi * b : ℝ) : ℂ) - v - (⌊b⌋ : ℂ) * (2 * Real.pi) by
      unfold Int.fract
      push_cast
      ring]
  exact Complex.cos_sub_int_mul_two_pi _ _

theorem F16_noise (G : ℂ → ℂ) (s : Finset ℕ) (w : Ω K) :
    F16 G K (angle K w.1 + noise s w.2) = V17.F G K (mixed s (shift s w)) := by
  rw [F16_twist]
  funext z
  unfold V17.F
  refine congrArg (fun a : ℂ => rr K z + a) ?_
  refine sum_congr rfl fun n hn => ?_
  have hi := idx_val (mem_Icc.mp hn).2
  by_cases hns : n ∈ s
  · simp only [twisted, noise, radians, mixed, shift, translate, rotate, primeTurns,
      hi, ite_eq_left hns, mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi ≠ 0), cos_fract]
  · simp only [twisted, noise, mixed, shift, translate, hi, ite_eq_right hns, zero_div, add_zero]

/-- The two narrow bands use precisely the independent coordinates in V17.block. -/
theorem mixed_block {s t : Finset ℕ} (ht : t ⊆ Icc 1 K) (hs : t ⊆ s)
    (c : ℝ) (w : Ω K) :
    block K t c (mixed s w) = block K t c w.2 := by
  unfold block
  refine sum_congr rfl fun n hn => ?_
  rw [mixed, idx_val (mem_Icc.mp (ht hn)).2, ite_eq_left (hs hn)]

theorem mixed_two_blocks (ε c : ℝ) (w : Ω K) :
    let y := mixed (low K ε ∪ side K ε) w
    block K (low K ε) c y = block K (low K ε) c w.2 ∧
    block K (side K ε) c y = block K (side K ε) c w.2 :=
  ⟨mixed_block (filter_subset _ _) subset_union_left c w,
   mixed_block (filter_subset _ _) subset_union_right c w⟩

/-- AM17's draw also comes from a twist chosen independently of x. -/
def drawNoise (ε : ℝ) (y : X K) (n : ℕ) : ℝ :=
  2 * Real.pi * (if n ∈ mid K ε then y (Fin.ofNat (K+1) n) / (h K)^2
    else y (Fin.ofNat (K+1) n))

def fresh (K : ℕ) (ε : ℝ) := Icc 1 K \ mid K ε

theorem F16_draw (G : ℂ → ℂ) (ε : ℝ) (w : Ω K) :
    F16 G K (angle K w.1 + drawNoise ε w.2) =
      V17.F G K (draw K ε (shift (fresh K ε) w)) := by
  rw [F16_twist]
  funext z
  unfold V17.F
  refine congrArg (fun a : ℂ => rr K z + a) ?_
  refine sum_congr rfl fun n hn => ?_
  have hi := idx_val (mem_Icc.mp hn).2
  have he : n ∈ fresh K ε ↔ n ∉ mid K ε := by simp only [fresh, mem_sdiff, hn, true_and]
  by_cases hm : n ∈ mid K ε
  · have hs : n ∉ fresh K ε := fun h => (he.mp h) hm
    simp only [twisted, drawNoise, draw, shift, translate, rotate, hi, ite_eq_left hm, ite_eq_right hs,
      mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi ≠ 0), cos_fract]
  · simp only [twisted, drawNoise, draw, shift, translate, rotate, primeTurns, hi, ite_eq_right hm,
      ite_eq_left (he.mpr hm), mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi ≠ 0), cos_fract]

section Averages
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_shift (s : Finset ℕ) {f : Ω K → E}
    (hf : AEStronglyMeasurable f (law K)) :
    (∫ w, f (shift s w) ∂law K) = ∫ w, f w ∂law K := by
  have hm := shift_mp K s
  have hf' : AEStronglyMeasurable f ((law K).map (shift s)) := hm.map_eq.symm ▸ hf
  rw [← integral_map hm.aemeasurable hf', hm.map_eq]

/-- Transfer any integrable statistic of the whole function. The outer sample y
selects one twist, held fixed throughout the inner x-integral. -/
theorem average_transfer (s : Finset ℕ) (G : ℂ → ℂ)
    (g : X K → ℕ → ℝ) (d : Ω K → X K) (Q : (ℂ → ℂ) → E)
    (he : ∀ w : Ω K, F16 G K (angle K w.1 + g w.2) = V17.F G K (d (shift s w)))
    (hi : Integrable (fun w => Q (V17.F G K (d w))) (law K)) :
    (∫ y, ∫ x, Q (F16 G K (angle K x + g y)) ∂μ K ∂μ K) =
      ∫ w, Q (V17.F G K (d w)) ∂law K := by
  let f := fun w => Q (V17.F G K (d w))
  have hcomp : (fun w : Ω K => Q (F16 G K (angle K w.1 + g w.2))) = f ∘ shift s :=
    funext fun w => congrArg Q (he w)
  have hI : Integrable (fun w : Ω K => Q (F16 G K (angle K w.1 + g w.2))) (law K) := by
    rw [hcomp]
    exact (shift_mp K s).integrable_comp_of_integrable hi
  exact (integral_prod_symm _ hI).symm.trans
    ((congrArg (fun u : Ω K → E => ∫ w, u w ∂law K) hcomp).trans
      (integral_shift s hi.aestronglyMeasurable))

theorem average_noise (s : Finset ℕ) (G : ℂ → ℂ) (Q : (ℂ → ℂ) → E)
    (hi : Integrable (fun w => Q (V17.F G K (mixed s w))) (law K)) :
    (∫ y, ∫ x, Q (F16 G K (angle K x + noise s y)) ∂μ K ∂μ K) =
      ∫ w, Q (V17.F G K (mixed s w)) ∂law K :=
  average_transfer s G (noise s) (mixed s) Q (F16_noise G s) hi

theorem average_draw (ε : ℝ) (G : ℂ → ℂ) (Q : (ℂ → ℂ) → E)
    (hi : Integrable (fun w => Q (V17.F G K (draw K ε w))) (law K)) :
    (∫ y, ∫ x, Q (F16 G K (angle K x + drawNoise ε y)) ∂μ K ∂μ K) =
      ∫ w, Q (V17.F G K (draw K ε w)) ∂law K :=
  average_transfer (fresh K ε) G (drawNoise ε) (draw K ε) Q (F16_draw G ε) hi

end Averages

/-- The same random phase change translates all the block centers at once. -/
def recenter (K : ℕ) (r : ℝ) : X K → X K :=
  rotate (Icc 1 K) (fun i => -(r * Real.log i.val) / (2 * Real.pi))

theorem recenter_mp (K : ℕ) (r : ℝ) :
    MeasurePreserving (recenter K r) (μ K) (μ K) :=
  rotate_mp _ _

theorem e_fract_sub (u v : ℝ) :
    e (2 * Real.pi * Int.fract u - v) = e (2 * Real.pi * u - v) := by
  unfold e
  rw [show Complex.I * ((2 * Real.pi * Int.fract u - v : ℝ) : ℂ) =
    Complex.I * ((2 * Real.pi * u - v : ℝ) : ℂ) - (⌊u⌋ : ℂ) * (2 * Real.pi * Complex.I) by
      unfold Int.fract
      push_cast
      ring, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

theorem block_recenter {s : Finset ℕ} (hs : s ⊆ Icc 1 K) (c r : ℝ) (y : X K) :
    block K s c (recenter K r y) = block K s (c + r) y := by
  unfold block
  refine sum_congr rfl fun n hn => ?_
  rw [recenter, rotate, idx_val (mem_Icc.mp (hs hn)).2, ite_eq_left (hs hn),
    e_fract_sub, mul_add, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
  rw [show -(r * Real.log n) + 2 * Real.pi * y (Fin.ofNat (K+1) n) - c * Real.log n =
    2 * Real.pi * y (Fin.ofNat (K+1) n) - (c + r) * Real.log n by ring]

theorem twoBand_translate (K : ℕ) (ε c r : ℝ) :
    μ K (twoBand K ε (c + r)) = μ K (twoBand K ε c) := by
  have hs : recenter K r ⁻¹' twoBand K ε c = twoBand K ε (c + r) := by
    ext y
    have hl : low K ε ⊆ Icc 1 K := filter_subset _ _
    have hd : side K ε ⊆ Icc 1 K := filter_subset _ _
    simp only [Set.mem_preimage, twoBand, Set.mem_ofPred_eq, block_recenter hl, block_recenter hd]
  have hm := recenter_mp K r
  calc
    _ = (μ K).map (recenter K r) (twoBand K ε c) := by
      rw [Measure.map_apply hm.measurable (twoBand_meas K ε c), hs]
    _ = _ := by rw [hm.map_eq]

end Am16Twist
end
