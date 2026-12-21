import Conjectures.Erdos.Oai14OrderTriple.TreeDigits
import Conjectures.Erdos.Oai14OrderTriple.TreeField

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676
OAI/NumberTheory/Beal/Width/Shape. Allow arbitrary point-count thresholds when repeating sphere blocks.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
section Project
open scoped Classical

section

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]

def miss (p : X → Y) (y : Y) : ℝ := @ite _ (y ∈ Set.range p) (Classical.propDecidable _) 0 1

def ker (x y : Y) : ℝ := (if x = y then (Fintype.card Y : ℝ) else 0) - 1

theorem expect_ker (x : Y) : 𝔼 y, ker x y = 0 := by
  have : Nonempty Y := ⟨x⟩
  rw [Fintype.expect_eq_sum_div_card]
  simp [ker, Finset.sum_sub_distrib]

theorem correlate_ker (x z : Y) : 𝔼 y, ker x y * ker z y = ker x z := by
  have : Nonempty Y := ⟨x⟩
  simp only [ker.eq_def z, mul_sub, mul_one, Finset.expect_sub_distrib, expect_ker, sub_zero,
    mul_ite, mul_zero]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
    mul_div_cancel_right₀ _ (by positivity)]

theorem miss_le (p : X → Y) :
    𝔼 y, miss p y ≤ 𝔼 x, 𝔼 z, ker (p x) (p z) := by
  calc
    _ ≤ 𝔼 y, (𝔼 x, ker (p x) y) ^ 2 := by
      refine Finset.expect_le_expect (fun y _ => ?_)
      unfold miss
      split
      · exact sq_nonneg _
      · rename_i h
        have hn (x) : p x ≠ y := fun he => h ⟨x, he⟩
        simp [ker, hn]
    _ = _ := by
      simp_rw [pow_two, Finset.expect_mul, Finset.mul_expect]
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl (fun x _ => ?_)
      rw [Finset.expect_comm]
      simp only [correlate_ker]

theorem exists_projection {I : Type} [Fintype I] [Nonempty I] (p : I → X → Y)
    (h : ∀ x z, x ≠ z → 𝔼 i, ker (p i x) (p i z) = 0) :
    ∃ i, 𝔼 y, miss (p i) y ≤ (Fintype.card Y : ℝ) / Fintype.card X := by
  have aux : 𝔼 i, 𝔼 y, miss (p i) y ≤ (Fintype.card Y : ℝ) / Fintype.card X := by
    refine (Finset.expect_le_expect (fun i _ => miss_le (p i))).trans ?_
    rw [Finset.expect_comm]
    refine Finset.expect_le Finset.univ_nonempty (fun x _ => ?_)
    rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Fintype.sum_eq_single x (fun z hz => h x z (Ne.symm hz))]
    simp [ker]
  simpa using Finset.exists_le_of_expect_le Finset.univ_nonempty aux

omit [Fintype X] [Nonempty X] in
theorem exists_pair [AddCommGroup Y] {p : X → Y} (h : 𝔼 y, miss p y < 1 / 2)
    (z : Y) : ∃ x y, p x - p y = z := by
  have h₁ : 𝔼 y, (miss p (z + y) + miss p y) < 1 := by
    rw [Finset.expect_add_distrib,
      Fintype.expect_equiv (Equiv.addLeft z) (fun i => miss p (z + i)) (miss p) (fun _ => rfl)]
    exact (add_lt_add h h).trans_eq (add_halves _)
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty h₁
  unfold miss at hy
  split_ifs at hy with h₁ h₂ <;> norm_num at hy
  obtain ⟨y', rfl⟩ := h₂
  obtain ⟨x, hx⟩ := h₁
  exact ⟨x, y', sub_eq_iff_eq_add.mpr hx⟩

end

theorem expect_ker_zero {I Y : Type} [Fintype I] [AddCommGroup I]
    [Fintype Y] [AddCommGroup Y] (f g : I → Y)
    (h : ∀ y, ∃ j, ∀ i, g (i + j) - f (i + j) = g i - f i + y) :
    𝔼 i, ker (f i) (g i) = 0 := by
  have e (y : Y) : 𝔼 i, ker (f i) (g i + y) = 𝔼 i, ker (f i) (g i) := by
    obtain ⟨j, hj⟩ := h y
    refine Fintype.expect_equiv (Equiv.addRight j) _ _ (fun i => ?_)
    have he : f i = g i + y ↔ f (i + j) = g (i + j) := by
      rw [eq_comm, ← sub_eq_zero, add_sub_right_comm, ← hj, sub_eq_zero, eq_comm]
    simp [ker, he]
    split <;> simp_all
  rw [← Fintype.expect_const (ι := Y) (𝔼 i, ker (f i) (g i)),
    ← Finset.expect_congr rfl (fun y _ => e y), Finset.expect_comm]
  have a (i : I) : 𝔼 y, ker (f i) (g i + y) = 0 :=
    (Fintype.expect_equiv (Equiv.addLeft _) _ _ (fun _ => rfl)).trans (expect_ker (f i))
  simp_rw [a, Fintype.expect_const]

theorem matrix_project {X F : Type} [Fintype X] [Nonempty X] [Field F] [Fintype F]
    {q d : ℕ} (v : X → Fin q → F) (hv : Function.Injective v) :
    ∃ M : Matrix (Fin d) (Fin q) F,
      𝔼 y, miss (fun x => M *ᵥ v x) y ≤ (Fintype.card F : ℝ) ^ d / Fintype.card X := by
  rw [show (Fintype.card F : ℝ) ^ d = Fintype.card (Fin d → F) by simp]
  apply exists_projection
  intro x z h
  apply expect_ker_zero
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (hv.ne h.symm)
  intro y
  let T : Matrix (Fin d) (Fin q) F :=
    of fun i j' => if j' = j then y i / (v z j - v x j) else 0
  have hT : T *ᵥ (v z - v x) = y := by
    funext i
    simpa [mulVec, dotProduct, T, ite_mul] using div_mul_cancel₀ (y i) (sub_ne_zero.mpr hj)
  refine ⟨T, fun M => ?_⟩
  simp only [← mulVec_sub]
  rw [add_mulVec, hT]

end Project

variable {K : Type} [Field K] [NumberField K]
theorem start_pow (v : FinPlace K) :
    exp (start v) ^ (2 * (finrank ℚ K)) = Fintype.card (Res v) := by
  have he : 0 < (finrank ℚ K) := Module.finrank_pos
  rw [← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, start, mul_div_cancel₀ _ (by positivity),
    exp_log (by positivity)]

theorem choose_prime {D : ℕ} (hD : 0 < D) {P : ℝ → Prop}
    (h : ∀ᶠ t in atTop, P t) :
    ∃ v : FinPlace K, (D : 𝓞 K) ∉ v.asIdeal ∧ P (exp (start v)) := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp h
  obtain ⟨N, hN⟩ := exists_nat_gt (t ^ (2 * (finrank ℚ K)))
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (D + N + 1)
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨v, hv⟩ := Classical.ofNonempty (α := PPlace K p)
  refine ⟨v, ?_, ht _ ?_⟩
  · rw [v.natCast_mem, hv]
    exact fun h => (Nat.le_of_dvd hD h).not_gt (by omega)
  · have le : N ≤ Fintype.card (Res v) := by
      rw [Res.card, v.absNorm_eq, hv]
      exact (show N ≤ p by omega).trans (Nat.le_self_pow (by have := v.f_pos; omega) p)
    by_contra! h
    exact hN.not_ge (by
      calc
        _ ≤ exp (start v) ^ (2 * (finrank ℚ K)) := by rw [start_pow]; exact_mod_cast le
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h.le _)

theorem vanish_short {v : FinPlace K} {x : 𝓞 K} (hx : Res.red v x = 0)
    {r : ℝ} (h : ∀ σ : (K →+* ℂ), ‖σ x‖ ≤ r) (hr : r < exp (start v) ^ 2) : x = 0 := by
  by_contra hne
  have hn : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hne
  suffices (Ideal.absNorm v.asIdeal : ℝ) < Ideal.absNorm v.asIdeal from (lt_irrefl _ this)
  calc
    _ ≤ |(Algebra.norm ℤ x : ℝ)| := by
      exact_mod_cast Int.le_of_dvd (abs_pos.mpr hn)
        (by simpa only [Int.natCast_natAbs] using
          Int.dvd_natAbs.mpr (Ideal.absNorm_dvd_norm_of_mem ((Res.red_eq_zero v).mp hx)))
    _ = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : K))‖ := by
      rw [← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
    _ ≤ r ^ (finrank ℚ K) := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => h σ.toRingHom)).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, AlgHom.card]
    _ < (exp (start v) ^ 2) ^ (finrank ℚ K) :=
      pow_lt_pow_left₀ hr ((norm_nonneg _).trans (h Classical.ofNonempty)) Module.finrank_pos.ne'
    _ = _ := by rw [← pow_mul, start_pow, Res.card]

variable {q : ℕ}

omit [NumberField K] in
theorem small_sub {C : ℝ} {x y : Fin q → 𝓞 K}
    (hx : Small C x) (hy : Small C y) : Small (2 * C) (x - y) := by
  intro i σ
  rw [Pi.sub_apply, map_sub, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hx i σ) (hy i σ))

theorem power_sub {B : ℝ} (hB : 0 ≤ B) (x y : Fin q → 𝓞 K) :
    power B (x - y) ≤ 2 * (power B x + power B y) := by
  have h (z w : ℂ) :
      1 + (‖z - w‖ + B) ^ 2 ≤ 2 * (1 + (‖z‖ + B) ^ 2 + (1 + (‖w‖ + B) ^ 2)) := by
    have e : ‖z - w‖ + B ≤ (‖z‖ + B) + (‖w‖ + B) := by linarith [norm_sub_le z w]
    linarith only [(pow_le_pow_left₀ (by positivity) e 2).trans add_sq_le]
  simp only [power, ← Finset.expect_add_distrib, Finset.mul_expect, Pi.sub_apply, map_sub]
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => h _ _

theorem small_of_ms {W : ℝ} (hW : 0 ≤ W) {x : Fin q → 𝓞 K}
    (hx : ms x ≤ W ^ 2) : Small (W * √((q : ℝ) * (finrank ℚ K))) x := by
  intro i σ
  have hq := i.pos
  have he : 0 < (finrank ℚ K) := Module.finrank_pos
  rw [ms_eq_sum, div_le_iff₀ (by positivity)] at hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  refine le_trans ?_ hx
  exact (Finset.single_le_sum (f := fun τ : (K →+* ℂ) => ‖τ (x i)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ σ)).trans (Finset.single_le_sum
    (f := fun i => ∑ τ : (K →+* ℂ), ‖τ (x i)‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem power_bound [NeZero q] {C B : ℝ} (hB : 0 ≤ B) {x : Fin q → 𝓞 K}
    (h : Small C x) : power B x ≤ ms x + (1 + B ^ 2 + 2 * C * B) := by
  calc
    _ ≤ 𝔼 i, 𝔼 σ : (K →+* ℂ), (‖embO σ (x i)‖ ^ 2 + (1 + B ^ 2 + 2 * C * B)) := by
      unfold power
      refine Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun σ _ => ?_
      linarith only [mul_le_mul_of_nonneg_right (h i σ) hB]
    _ = _ := by
      rw [Finset.expect_congr rfl (fun _ _ => Finset.expect_add_distrib ..),
        Finset.expect_add_distrib, Fintype.expect_const, Fintype.expect_const]
      rfl

theorem enlarge {A A' : ℝ} (hA : 0 < A) (h : A < A') (B C : ℝ) :
    ∀ᶠ t in atTop, (t * A) ^ 2 + (1 + B ^ 2 + 2 * (t * C) * B) ≤ (t * A') ^ 2 := by
  have hp := sub_pos.mpr (pow_lt_pow_left₀ h hA.le two_ne_zero)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((1 + B ^ 2 + 2 * C * B) / (A' ^ 2 - A ^ 2))] with t ht h
  have ht' := zero_le_one.trans ht
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp h) ht',
    le_mul_of_one_le_left (show 0 ≤ 1 + B ^ 2 by positivity) ht]

structure Candidates (v : FinPlace K) (B L W C : ℝ) (q : ℕ) (N : ℝ) where
  X : Type
  [fin : Fintype X]
  vec : X ↪ (Fin q → 𝓞 K)
  size : L * N ≤ Fintype.card X
  small x : Small C (vec x)
  bound x : power B (vec x) ≤ W ^ 2

instance {v : FinPlace K} {B L W C N : ℝ} (s : Candidates v B L W C q N) : Fintype s.X := s.fin

section
variable {v : FinPlace K} {B L W C N : ℝ} {d : ℕ}

theorem Candidates.repeatBlock (s : Candidates v B L W C q N) (hN : 0 ≤ N)
    (hL : 1 ≤ L) {m : ℕ} (hm : 0 < m) :
    Nonempty (Candidates v B L W C (m * q) (N ^ m)) := by
  let e : Fin (m * q) ≃ Fin m × Fin q := finProdFinEquiv.symm
  let u (x : Fin m → s.X) (i : Fin (m * q)) := s.vec (x (e i).1) (e i).2
  have hu : Function.Injective u := by
    intro x y h
    funext j
    apply s.vec.injective
    funext k
    simpa [u] using congrFun h (e.symm (j, k))
  refine ⟨⟨_, ⟨u, hu⟩, ?_, fun x i => s.small _ _, ?_⟩⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_right (le_self_pow₀ hL hm.ne') (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hL) (by positivity)) s.size _
  · intro x
    have : NeZero m := ⟨hm.ne'⟩
    calc
      _ = 𝔼 j, power B (s.vec (x j)) := by
        unfold power
        rw [← Finset.expect_product' (ι := Fin m), Finset.univ_product_univ]
        exact Fintype.expect_equiv e _ _ (fun _ => rfl)
      _ ≤ _ := Finset.expect_le Finset.univ_nonempty (fun _ _ => s.bound _)

theorem Candidates.inj_mod (s : Candidates v B L W C q N)
    (hshort : 2 * C < exp (start v) ^ 2) :
    Function.Injective (fun x i => Res.red v (s.vec x i)) := by
  intro x y h
  apply s.vec.injective
  funext i
  exact sub_eq_zero.mp (vanish_short
    (by rw [map_sub]; exact sub_eq_zero.mpr (congrFun h i))
    (small_sub (s.small x) (s.small y) i) hshort)

theorem Candidates.encode (s : Candidates v B L W C q ((Fintype.card (Res v):ℝ)^d))
    (hB : 0 ≤ B) (hL : 2 < L) (hC : 0 ≤ C) (hshort : 2 * C < exp (start v) ^ 2) :
    ∃ (T : Matrix (Fin d) (Fin q) (Res v))
      (f : (Fin d → Res v) → Fin q → 𝓞 K),
      (∀ y, T *ᵥ (fun i => Res.red v (f y i)) = y) ∧
      (∀ y, Small (2 * C) (f y)) ∧
      𝔼 y, power B (f y) ≤ (1 + 3 * L⁻¹) * W ^ 2 := by
  have hL' := two_pos.trans hL
  have : Nonempty s.X := Fintype.card_pos_iff.mp
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) s.size))
  obtain ⟨T, h⟩ := matrix_project (d := d) _ (s.inj_mod hshort)
  let P (x : Fin q → 𝓞 K) := T *ᵥ (fun i => Res.red v (x i))
  let p (x : s.X) := P (s.vec x)
  have hm : 𝔼 y, miss p y ≤ L⁻¹ := h.trans (by
    rw [← one_div, div_le_div_iff₀ (by positivity) hL', one_mul, mul_comm]
    exact s.size)
  have e (y : Fin d → Res v) :
      ∃ z, P z = y ∧ Small (2 * C) z ∧ power B z ≤ (1 + 3 * miss p y) * W ^ 2 := by
    unfold miss
    by_cases hy : y ∈ Set.range p
    · rw [ite_eq_left hy, mul_zero, add_zero, one_mul]
      obtain ⟨x, rfl⟩ := hy
      exact ⟨s.vec x, rfl, fun i σ => (s.small x i σ).trans (by linarith only [hC]), s.bound x⟩
    · rw [ite_eq_right hy]
      have hl : L⁻¹ < 1 / 2 := by rw [← one_div]; exact one_div_lt_one_div_of_lt two_pos hL
      obtain ⟨a, b, rfl⟩ := exists_pair (hm.trans_lt hl) y
      refine ⟨_, ?_, small_sub (s.small a) (s.small b), ?_⟩
      · simp only [P, p, Pi.sub_apply, map_sub, ← mulVec_sub]
        rfl
      · exact (power_sub hB _ _).trans (by linarith only [s.bound a, s.bound b])
  choose f hf hsmall hpow using e
  refine ⟨T, f, hf, hsmall, (Finset.expect_le_expect (fun y _ => hpow y)).trans ?_⟩
  rw [← Finset.expect_mul, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  gcongr

end

variable {v : FinPlace K} {D : ℕ}

theorem lift_matrix (h : (D : 𝓞 K) ∉ v.asIdeal) :
    ∃ C : ℝ, ∀ {q d : ℕ} (T : Matrix (Fin d) (Fin q) (Res v)),
      ∃ M : Matrix (Fin q) (Fin q) (𝓞 K),
        (∀ i, Small C (M i)) ∧
        (∀ x i, (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i) ∧
        ∀ x (i : Fin q), Res.red v ((M *ᵥ x) i) =
          if h : i.val < d then (T *ᵥ (fun j => Res.red v (x j))) ⟨i, h⟩ else 0 := by
  have hn : (Res.red v (D : 𝓞 K)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mt (Res.red_eq_zero v).mp h)
  have hlift (y : Res v) : ∃ z, Res.red v z = y ∧ (D : 𝓞 K) ^ 2 ∣ z := by
    obtain ⟨a, ha⟩ := Res.red_surjective v (y / (Res.red v (D : 𝓞 K)) ^ 2)
    exact ⟨_ * a, by rw [map_mul, map_pow, ha, mul_div_cancel₀ _ hn], dvd_mul_right _ _⟩
  choose f hf hdvd using hlift
  obtain ⟨C, hC⟩ := Finite.exists_le fun (x : Res v × (K →+* ℂ)) => ‖embO x.2 (f x.1)‖
  refine ⟨1 + C, fun {q d} T => ?_⟩
  let I : Matrix (Fin q) (Fin q) (𝓞 K) := 1
  let F := of fun i j => f ((if h : (i : Fin q).val < d then T ⟨i, h⟩ j else 0) -
    Res.red v (I i j))
  refine ⟨I + F, fun i j σ => ?_, fun x i => ?_, fun x i => ?_⟩
  · rw [Matrix.add_apply, map_add]
    refine (norm_add_le ..).trans (add_le_add ?_ (hC (_, σ)))
    simp only [I, Matrix.one_apply]
    split <;> simp
  · rw [add_mulVec, show I = 1 from rfl, one_mulVec, Pi.add_apply, add_sub_cancel_left]
    simp only [mulVec, dotProduct, F, of_apply]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hdvd _) _
  · simp only [mulVec, dotProduct, Matrix.add_apply, F, of_apply, map_sum, map_mul, map_add, hf,
      (add_sub_cancel)]
    by_cases hi : i.val < d <;> simp only [hi, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
    rfl


end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
All leaf shares use one prime ideal. Each sphere count applies at a different positive power of the same radius.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
def width (T : Layout) (i : T.Loc) (v : FinPlace K) := T.share i * start v
def counts (v : FinPlace K) (a : ℝ) (k : ℕ) :=
  (exp (a*start v) ^ (2*finrank ℚ K)) ^ k

lemma share_le (T : Layout) (i : T.Loc) : T.share i ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma sphere_choices (T : Layout) (hD : 0 < D) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hε : 0 < ε) :
    ∃ (v : FinPlace K), (D : 𝓞 K) ∉ v.asIdeal ∧
      ∃ k : ℕ, 0 < k ∧ ∃ C : ℝ, 0 ≤ C ∧ 2*C < exp (start v) ^ 2 ∧
      ∀ i : T.Loc, Nonempty (Candidates v B L
        (exp (width T i v) * exp (sphereTerm K + ε)) C (2*k) (counts v (T.share i) k)) := by
  obtain ⟨k,hk,hs⟩ := exists_sphere_block K (half_pos hε) hL
  let A := exp (sphereTerm K + ε / 2)
  let C := A * √(((2 * k : ℕ) : ℝ) * (finrank ℚ K))
  have hA : A < exp (sphereTerm K + ε) := exp_lt_exp.mpr (by linarith)
  let F := fun (t : ℝ) => ∀ i : T.Loc,
    ∃ S : Finset (Fin (2*k) → 𝓞 K),
      L*(exp (T.share i*log t) ^ (2*finrank ℚ K))^k < S.card ∧
        ∀ x ∈ S, Small (exp (T.share i*log t)*C) x ∧
          power B x ≤ (exp (T.share i*log t)*exp (sphereTerm K+ε))^2
  have hF : ∀ᶠ t in atTop, F t := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun t => exp (T.share i * log t)) atTop atTop :=
      tendsto_exp_atTop.comp (tendsto_log_atTop.const_mul_atTop (T.share_pos i))
    filter_upwards [ht.eventually hs,ht.eventually (enlarge (exp_pos _) hA B C)] with t h ht'
    obtain ⟨S,hS,hms⟩ := h
    refine ⟨S,hS,fun x hx => ?_⟩
    have hx' : Small (exp (T.share i*log t)*C) x := by
      unfold C
      rw [← mul_assoc]
      exact small_of_ms (by positivity) (hms x hx)
    have : NeZero (2*k) := ⟨by positivity⟩
    exact ⟨hx',(power_bound hB hx').trans ((add_le_add_left (hms _ hx) _).trans ht')⟩
  obtain ⟨v,hv,ht,hv',hh⟩ := choose_prime (K:=K) hD
    ((eventually_gt_atTop (2*C)).and ((eventually_ge_atTop (1:ℝ)).and hF))
  refine ⟨v,hv,k,hk,exp (start v)*C,by positivity,?_,fun i => ?_⟩
  · rw [mul_left_comm,pow_two]
    exact mul_lt_mul_of_pos_left ht (exp_pos _)
  obtain ⟨S,hS,hx⟩ := hh i
  rw [log_exp] at hS hx
  have hle : exp (T.share i * start v)*C ≤ exp (start v)*C := by
    have h0 := exp_le_exp.mp ((exp_zero.le).trans hv')
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_of_le_one_left h0 (share_le T i))) (by positivity)
  exact ⟨{ X := S
           vec := Function.Embedding.subtype _
           size := by rw [Fintype.card_coe]; exact hS.le
           small := fun x j σ => ((hx _ x.2).1 j σ).trans hle
           bound := fun x => (hx _ x.2).2 }⟩

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Repeat above the common denominator to obtain one square matrix for each leaf and the exact number of high digits.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
structure Code (v : FinPlace K) (D q d : ℕ) where
  M : Matrix (Fin q) (Fin q) (𝓞 K)
  sig : (Fin d → Res v) → Fin q → 𝓞 K
  target x (j : Fin q) :
    Res.red v ((M *ᵥ sig x) j) = if h : j.val < d then x ⟨j,h⟩ else 0
  sub_dvd x j : (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) j - x j

structure Code.Bounds {d : ℕ} (s : Code v D q d) (w B ε C : ℝ) : Prop where
  mat i : Small C (s.M i)
  signal x : Small C (s.sig x)
  power_le : 𝔼 x, power B (s.sig x) ≤ exp (w+sphereTerm K+ε)^2

lemma counts_pow (T : Layout) (i : T.Loc) (v : FinPlace K)
    {m k : ℕ} (hm : 2^T.height ∣ m*k) :
    counts v (T.share i) k ^ m =
      (Fintype.card (Res v):ℝ) ^ (T.count (m*k) i) := by
  have he : (T.count (m*k) i:ℝ) = T.share i*((m:ℝ)*k) := by
    have hv := (pow_dvd_pow (2:ℕ) (T.depth_le i)).trans hm
    have he := Nat.div_mul_cancel hv
    unfold Layout.count Layout.share
    rw [one_div,inv_pow,inv_mul_eq_div,eq_div_iff (by positivity)]
    exact_mod_cast he
  rw [counts,← start_pow,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,
    ← exp_nat_mul,← exp_nat_mul,he]
  congr 1
  ring

lemma exists_codes (T : Layout) (hD : 0 < D) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ (v : FinPlace K), (D : 𝓞 K) ∉ v.asIdeal ∧
    ∃ (C : ℝ), 0 ≤ C ∧ ∃ k : ℕ, 0 < k ∧
      ∀ (m : ℕ), 0 < m → 2^T.height ∣ m*k → ∀ i : T.Loc,
        ∃ S : Code v D (m*(2*k)) (T.count (m*k) i), S.Bounds (width T i v) B ε C := by
  obtain ⟨L,hL,hLe⟩ : ∃ L : ℝ, 2 < L ∧ 1 + 3 * L⁻¹ ≤ exp ε := by
    have he := one_lt_exp_iff.mpr hε
    obtain ⟨L,hL⟩ := exists_gt (max 2 (3 / (exp ε - 1)))
    obtain ⟨h₂,h₃⟩ := max_lt_iff.mp hL
    refine ⟨L,h₂,?_⟩
    rw [← div_eq_mul_inv,add_comm,← le_sub_iff_add_le,div_le_iff₀ (two_pos.trans h₂),mul_comm]
    exact ((div_lt_iff₀ (sub_pos.mpr he)).mp h₃).le
  obtain ⟨v,hv,k,hk,C,hC,hshort,s⟩ :=
    sphere_choices (K:=K) T hD hB (two_pos.trans hL).le (half_pos hε)
  obtain ⟨R,hR⟩ := lift_matrix hv
  refine ⟨v,hv,max R (2*C),le_max_of_le_right (by positivity),k,hk,fun m hm hdiv i => ?_⟩
  have hn : 0 ≤ counts v (T.share i) k := by unfold counts; positivity
  have hs := (s i).some.repeatBlock hn (one_lt_two.trans hL).le hm
  rw [counts_pow T i v hdiv] at hs
  obtain ⟨U,f,hf,hsmall,hp⟩ := hs.some.encode hB hL hC hshort
  obtain ⟨M,hM,hdvd,ht⟩ := hR U
  refine ⟨⟨M,f,fun x i => by rw [ht,hf],hdvd⟩,?_⟩
  refine ⟨fun i j σ => le_max_of_le_left (hM i j σ),
    fun x i σ => le_max_of_le_right (hsmall x i σ),
    hp.trans ((mul_le_mul_of_nonneg_right hLe (sq_nonneg _)).trans_eq ?_)⟩
  rw [← exp_add,← exp_nat_mul,← exp_nat_mul,← exp_add]
  congr 1
  push_cast
  ring

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Combine the ordinary places and all places above the auxiliary rational prime.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open IsDedekindDomain
variable (R : Low K D)

lemma dvd_power (m : ℕ) (x : 𝓞 K) :
    (D : 𝓞 K)^m ∣ x ↔ ∀ i, x ∈ R.prime i ^ (R.m i*m) := by
  rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_pow,R.factor,← Finset.prod_pow,
    Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp [Low.prime,pow_mul]
  · intro i _ j _ hij
    simp only [Function.onFun,← pow_mul]
    exact (HeightOneSpectrum.isCoprime_of_ne _ _ (R.inj.ne hij)).pow

lemma contains (hv : (D : 𝓞 K) ∈ v.asIdeal) : ∃ i, R.v i = v := by
  rw [← Ideal.span_singleton_le_iff_mem,R.factor,Ideal.IsPrime.prod_le (inferInstance :
    v.asIdeal.IsPrime)] at hv
  obtain ⟨i,_,hi⟩ := hv
  rw [Ideal.IsPrime.pow_le_iff (R.pos i).ne'] at hi
  exact ⟨i,HeightOneSpectrum.ext (Ideal.IsMaximal.eq_of_le inferInstance
    (Ideal.IsPrime.ne_top inferInstance) hi)⟩

structure Sites (K : Type) [Field K] [NumberField K] (D : ℕ) where
  base : Low K D
  p : ℕ
  prime : p.Prime
  primeBase : Low K p
  choice : primeBase.ι
  skip : ¬ p ∣ D

namespace Sites
variable (S : Sites K D)
def aux := S.primeBase.v S.choice

lemma make (hv : (D : 𝓞 K) ∉ v.asIdeal) : ∃ S : Sites K D, S.aux = v ∧ S.base = R := by
  obtain ⟨P⟩ := low_exists (K:=K) v.resPrime.prop.one_lt
  obtain ⟨j,hj⟩ := contains P v.resPrime_mem
  exact ⟨⟨R,_,v.resPrime.prop,P,j,mt (v.natCast_mem D).mpr hv⟩,hj,rfl⟩

lemma place (i : S.primeBase.ι) : (S.primeBase.v i).resPrime.val = S.p :=
  ((S.primeBase.v i).prime_mem_iff S.p S.prime).mp
    (Ideal.pow_le_self (S.primeBase.pos i).ne' (S.primeBase.mem i))

lemma aux_unit : (D : 𝓞 K) ∉ S.aux.asIdeal := by
  rw [FinPlace.natCast_mem,aux,S.place]
  exact S.skip

lemma disjoint (i : S.base.ι) (j : S.primeBase.ι) :
    S.base.v i ≠ S.primeBase.v j := by
  have h : (D : 𝓞 K) ∈ (S.base.v i).asIdeal :=
    Ideal.pow_le_self (S.base.pos i).ne' (S.base.mem i)
  intro he
  rw [he,FinPlace.natCast_mem,S.place] at h
  exact S.skip h

def union : Low K (D*S.p) where
  gt := S.base.gt.trans_le (Nat.le_mul_of_pos_right _ S.prime.pos)
  ι := S.base.ι ⊕ S.primeBase.ι
  v := Sum.elim S.base.v S.primeBase.v
  inj := S.base.inj.sumElim S.primeBase.inj S.disjoint
  m := Sum.elim S.base.m S.primeBase.m
  pos := Sum.rec S.base.pos S.primeBase.pos
  factor := by
    rw [Nat.cast_mul,← Ideal.span_singleton_mul_span_singleton,S.base.factor,S.primeBase.factor,
      Fintype.prod_sum_type]
    rfl

end Sites

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
The projection matrix, congruent to the identity at ordinary primes, loses no digit at any power.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
lemma Code.lift {d : ℕ} (S : Code v D q d) (x : Fin q → 𝓞 K) (m : ℕ)
    (hx : ∀ j, (D:𝓞 K)^m ∣ (S.M *ᵥ x) j) :
    ∀ j, (D:𝓞 K)^m ∣ x j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (fun j => dvd_trans (pow_dvd_pow (D:𝓞 K) (Nat.le_succ m)) (hx j))
    choose y hy using h
    have he : x = (D:𝓞 K)^m • y := funext hy
    intro j
    have h₁ : (D:𝓞 K)^(m+1) ∣ (S.M *ᵥ x) j - x j := by
      rw [he,mulVec_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
        ← mul_sub,pow_succ]
      exact mul_dvd_mul_left _ ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (S.sub_dvd y j))
    simpa using dvd_sub (hx j) h₁

lemma recover_low [NeZero q] (R : Low K D) (i : R.ι) {x y : Fin q → 𝓞 K} {m : ℕ}
    (h : ∀ a, a < m*q → splice R i x a = splice R i y a) :
    ∀ j, x j-y j ∈ R.prime i^m := by
  intro j
  cases m with
  | zero => simp
  | succ m =>
    rw [← Low.clip_zero, map_sub, sub_eq_zero]
    refine prefix_equal R i fun l hl => ?_
    let k := finProdFinEquiv (⟨l,Nat.lt_succ_of_le hl⟩,j)
    have h₁ : idx q k = j :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (⟨l,Nat.lt_succ_of_le hl⟩,j))
    have h₂ : k.val / q = l :=
      congrArg (fun a => a.1.val) (finProdFinEquiv.symm_apply_apply (⟨l,Nat.lt_succ_of_le hl⟩,j))
    simpa only [splice,h₁,h₂] using h k k.isLt

lemma recover_top [NeZero q] (R : Low K D) (i : R.ι) (x : Fin q → 𝓞 K) (j : Fin q) :
    splice R i x j = R.red i (x j) := by
  rw [splice,Nat.div_eq_of_lt j.isLt,show idx q j = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
  have h : R.clip i 0 (composeD R i 1 (fun _ => R.red i (x j))) = R.clip i 0 (x j) := by
    simp only [composeD,Finset.sum_range_one,pow_zero,one_mul]
    rw [← sub_eq_zero,← map_sub,Low.clip_zero,pow_one,Low.prime,← Res.red_eq_zero]
    rw [map_sub,Low.red,show ∀ a, Res.red (R.v i) (R.rep i a) = a from R.red_rep i,sub_self]
  exact (digit_of_clip R i h le_rfl).symm

end OrderTriple.Shaping
end
