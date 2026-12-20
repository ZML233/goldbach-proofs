import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.EdgeTransfer
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
A single Fourier error on the integers gives the bilinear hypothesis of
EdgeTransfer. We evaluate the given trigonometric polynomial on a finite
cyclic group chosen large enough to separate the relevant integers.
Neither the size of the group nor the other vertices occurs in the bound.
-/

namespace GN06.EdgeFourier

open Finset GN06.Intersections GN06.EdgeTransfer
open scoped ComplexConjugate Real

noncomputable section

/-- The sign agrees with the positive exponential in the prime estimate. -/
def fourier (I : Finset ℤ) (f : ℤ → ℝ) (ξ : ℝ) : ℂ :=
  ∑ t ∈ I, (f t : ℂ) * Complex.exp (2 * (π : ℂ) * Complex.I * ξ * t)

theorem fourier_sub (I : Finset ℤ) (f g : ℤ → ℝ) (ξ : ℝ) :
    fourier I (fun t => f t - g t) ξ = fourier I f ξ - fourier I g ξ := by
  simp only [fourier, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

section Cyclic

variable {q : ℕ} [NeZero q]

def wave (t : ℤ) (k : ZMod q) : ℂ := ZMod.stdAddChar (k * (t : ZMod q))

theorem wave_norm (t : ℤ) (k : ZMod q) : ‖wave t k‖ = 1 :=
  Circle.norm_coe (ZMod.toCircle (k * (t : ZMod q)))

theorem wave_mul (a b : ℤ) (k : ZMod q) :
    wave a k * wave b k = wave (a+b) k := by
  unfold wave
  rw [Int.cast_add, mul_add, AddChar.map_add_eq_mul]

private theorem wave_conj (a : ℤ) (k : ZMod q) :
    conj (wave a k) = wave (-a) k := by
  simp only [wave, Int.cast_neg, mul_neg, ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv]
  rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]

theorem wave_exp (t : ℤ) (k : ZMod q) :
    wave t k = Complex.exp (2 * (π : ℂ) * Complex.I * ((k.val : ℝ) / q : ℝ) * t) := by
  have he : k * (t : ZMod q) = (((k.val : ℤ)*t : ℤ) : ZMod q) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [wave, he, ZMod.stdAddChar_coe, Int.cast_mul, Int.cast_natCast,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  congr 1
  ring

/-- Orthogonality on a window with no wraparound. -/
theorem orthogonal {a b : ℤ} (hd : (a-b).natAbs < q) :
    ∑ k : ZMod q, wave (a-b) k = if a = b then (q : ℂ) else 0 := by
  have he : ((a-b : ℤ) : ZMod q) = 0 ↔ a = b := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h
      exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
        (by simpa only [Int.natAbs_natCast] using hd))
    · intro h
      rw [h,sub_self]
      exact dvd_zero _
  unfold wave
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
  simp only [he, apply_ite Nat.cast, Nat.cast_zero]

def segment (m : ℕ) (A : ℕ → ℝ) (k : ZMod q) : ℂ :=
  ∑ a ∈ range m, (A a : ℂ) * wave a k

private theorem segment_conj (m : ℕ) (A : ℕ → ℝ) (k : ZMod q) :
    conj (segment m A k) = ∑ a ∈ range m, (A a : ℂ) * wave (-a) k := by
  simp only [segment, map_sum, map_mul, Complex.conj_ofReal, wave_conj]

/-- Parseval for a real vector on an initial interval of the cyclic group. -/
theorem parseval {m : ℕ} (hm : m ≤ q) (A : ℕ → ℝ) :
    ∑ k : ZMod q, ‖segment m A k‖^2 = (q : ℝ) * ∑ a ∈ range m, (A a)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj, segment_conj]
  simp only [segment, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  rw [sum_eq_single_of_mem a ha]
  · have hd : ((a : ℤ)-a).natAbs < q := by
      rw [sub_self, Int.natAbs_zero]
      exact NeZero.pos q
    simp only [mul_mul_mul_comm (A a : ℂ) _ (A a : ℂ), wave_mul, ← sub_eq_add_neg,
      ← mul_sum, orthogonal hd, ite_true]
    ring
  · intro b hb hne
    have hd : ((a : ℤ)-b).natAbs < q := by
      have := mem_range.mp ha
      have := mem_range.mp hb
      omega
    have hn : (a : ℤ) ≠ b := fun h => hne (Int.natCast_inj.mp h).symm
    simp only [mul_mul_mul_comm (A a : ℂ) _ (A b : ℂ), wave_mul, ← sub_eq_add_neg,
      ← mul_sum, orthogonal hd, hn, ite_false, mul_zero]

def sample (I : Finset ℤ) (f : ℤ → ℝ) (k : ZMod q) :=
  fourier I f ((k.val : ℝ) / q)

private theorem sample_eq (I : Finset ℤ) (f : ℤ → ℝ) (k : ZMod q) :
    sample I f k = ∑ a ∈ I, (f a : ℂ) * wave a k := by
  simp only [wave_exp, sample, fourier]

variable {I : Finset ℤ} {f : ℤ → ℝ} {m n : ℕ} {s : ℤ}

/-- Fourier inversion only needs separation from the point evaluated. -/
theorem invert (hz : ∀ t ∉ I, f t = 0) {t : ℤ} (hd : ∀ a ∈ I, (a-t).natAbs < q) :
    ∑ k : ZMod q, sample I f k * wave (-t) k = (q : ℂ) * f t := by
  simp only [sample_eq, sum_mul, mul_assoc, wave_mul, ← sub_eq_add_neg]
  rw [sum_comm, sum_eq_single t]
  · have hd' : (t-t).natAbs < q := by
      rw [sub_self, Int.natAbs_zero]
      exact NeZero.pos q
    rw [← mul_sum, orthogonal hd', mul_comm]
    simp only [ite_true]
  · intro a ha hne
    rw [← mul_sum, orthogonal (hd a ha)]
    simp only [hne, ite_false, mul_zero]
  · intro ht
    simp only [hz t ht, Complex.ofReal_zero, zero_mul, sum_const_zero]

/-- Only the two endpoints have transforms. The translation is a unit phase. -/
theorem representation (hz : ∀ t ∉ I, f t = 0)
    (hd : ∀ a ∈ range m, ∀ b ∈ range n, ∀ t ∈ I, (t - (s + b - a)).natAbs < q)
    (A B : ℕ → ℝ) :
    (q : ℂ) * ((∑ a ∈ range m, ∑ b ∈ range n,
      f (s + b - a) * (A a * B b) : ℝ) : ℂ) =
    ∑ k : ZMod q, (sample I f k * wave (-s) k) *
      (segment m A k * conj (segment n B k)) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, segment_conj]
  simp only [segment, sum_mul_sum]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  calc
    _ = ∑ k : ZMod q, (sample I f k * wave (-(s + b - a)) k) *
        ((A a : ℂ) * (B b : ℂ)) := by
      rw [← sum_mul, invert hz (hd a ha b hb), mul_assoc]
    _ = _ := by
      refine sum_congr rfl fun k _ => ?_
      have he : -(s + b - a) = -s + ((a : ℤ) + -b) := by omega
      rw [he, ← wave_mul, ← wave_mul]
      ring

/-- Squared operator bound from finitely many samples. -/
theorem cyclic_bound {δ : ℝ} (hm : m ≤ q) (hn : n ≤ q)
    (hz : ∀ t ∉ I, f t = 0)
    (hd : ∀ a ∈ range m, ∀ b ∈ range n, ∀ t ∈ I, (t - (s + b - a)).natAbs < q)
    (hf : ∀ k : ZMod q, ‖sample I f k‖ ≤ δ) (A B : ℕ → ℝ) :
    (∑ a ∈ range m, ∑ b ∈ range n, f (s + b - a) * (A a * B b))^2 ≤
      δ^2 * ((∑ a ∈ range m, A a ^ 2) * ∑ b ∈ range n, B b ^ 2) := by
  let T := ∑ a ∈ range m, ∑ b ∈ range n, f (s + b - a) * (A a * B b)
  let R := ∑ k : ZMod q, ‖segment m A k‖ * ‖segment n B k‖
  have qp : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hT : (q : ℝ) * |T| ≤ δ * R := by
    calc
      _ = ‖(q : ℂ) * (T : ℂ)‖ := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∑ k : ZMod q, (sample I f k * wave (-s) k) *
          (segment m A k * conj (segment n B k))‖ := by
        unfold T
        rw [representation hz hd]
      _ ≤ _ := by
        apply (norm_sum_le _ _).trans
        unfold R
        rw [mul_sum]
        refine sum_le_sum fun k _ => ?_
        simp only [norm_mul, Complex.norm_conj, wave_norm, mul_one]
        exact mul_le_mul_of_nonneg_right (hf k) (by positivity)
  have hR : R^2 ≤ ((q : ℝ) * ∑ a ∈ range m, A a^2) *
      ((q : ℝ) * ∑ b ∈ range n, B b^2) := by
    rw [← parseval hm, ← parseval hn]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  apply le_of_mul_le_mul_left _ (pow_pos qp 2)
  calc
    _ = ((q : ℝ) * |T|)^2 := by rw [mul_pow,sq_abs]
    _ ≤ (δ * R)^2 := pow_le_pow_left₀ (by positivity) hT 2
    _ = δ^2 * R^2 := mul_pow ..
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hR (sq_nonneg δ)).trans
      exact le_of_eq (by ring)

end Cyclic

section Rectangle

variable {I : Finset ℤ} {f : ℤ → ℝ} {δ ε L : ℝ} {m n : ℕ}

/-- No condition on the shift or lengths is needed. -/
theorem rectangle_sq (hz : ∀ t ∉ I, f t = 0)
    (hf : ∀ ξ : ℝ, ‖fourier I f ξ‖ ≤ δ) (s : ℤ) (m n : ℕ) (A B : ℕ → ℝ) :
    (∑ a ∈ range m, ∑ b ∈ range n, f (s + b - a) * (A a * B b))^2 ≤
      δ^2 * ((∑ a ∈ range m, A a ^ 2) * ∑ b ∈ range n, B b ^ 2) := by
  let q := I.sup Int.natAbs + s.natAbs + m + n + 1
  have : NeZero q := ⟨by unfold q; omega⟩
  apply cyclic_bound (q := q) (by unfold q; omega) (by unfold q; omega) hz
  · intro a ha b hb t ht
    have ht' : t.natAbs ≤ I.sup Int.natAbs := le_sup (f := Int.natAbs) ht
    have := mem_range.mp ha
    have := mem_range.mp hb
    unfold q
    omega
  · intro k
    exact hf _

private theorem energy_bound {A : ℕ → ℝ} (h : ∀ a ∈ range m, 0 ≤ A a ∧ A a ≤ L) :
    ∑ a ∈ range m, A a ^ 2 ≤ (m : ℝ) * L^2 := by
  calc
    _ ≤ ∑ _a ∈ range m, L^2 :=
      sum_le_sum fun a ha => pow_le_pow_left₀ (h a ha).1 (h a ha).2 2
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Sufficient numerical condition for the normalized two-variable test. -/
theorem rectangle (hz : ∀ t ∉ I, f t = 0)
    (hf : ∀ ξ : ℝ, ‖fourier I f ξ‖ ≤ δ) (s : ℤ) (hε : 0 ≤ ε)
    (hcost : δ^2 * L^4 ≤ ε^2 * m * n) {A B : ℕ → ℝ}
    (hA : ∀ a ∈ range m, 0 ≤ A a ∧ A a ≤ L)
    (hB : ∀ b ∈ range n, 0 ≤ B b ∧ B b ≤ L) :
    |∑ a ∈ range m, ∑ b ∈ range n, f (s + b - a) * (A a * B b)| ≤ ε * m * n := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply (rectangle_sq hz hf s m n A B).trans
  have hAB := mul_le_mul (energy_bound hA) (energy_bound hB)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  apply (mul_le_mul_of_nonneg_left hAB (sq_nonneg δ)).trans
  calc
    _ = δ^2 * L^4 * ((m : ℝ) * n) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcost (show (0 : ℝ) ≤ m * (n : ℝ) by positivity)).trans
      (le_of_eq (by ring))
end Rectangle

section Box

variable {V : Type*} [DecidableEq V] [Fintype V]
  {M : ℕ} {c : V → ℤ} {n : V → ℕ} {i j : V}

private def assign (i j : V) (x : V → ℤ) (a b : ℤ) (u : V) :=
  if u = i then a else if u = j then b else x u

private theorem assign_mem {x : V → ℤ} {a b : ℤ} (hx : x ∈ box M c n)
    (ha : a ∈ line M (c i) (n i)) (hb : b ∈ line M (c j) (n j)) :
    assign i j x a b ∈ box M c n := by
  apply Fintype.mem_piFinset.mpr
  intro u
  unfold assign
  split
  · subst u
    exact ha
  · split
    · subst u
      exact hb
    · exact Fintype.mem_piFinset.mp hx u

private theorem sum_line (hM : 0 < M) (r : ℤ) (m : ℕ) (F : ℤ → ℝ) :
    ∑ x ∈ line M r m, F x = ∑ a ∈ range m, F (r + (M : ℤ)*a) := by
  unfold line
  apply sum_image
  intro a _ b _ h
  exact Int.natCast_inj.mp (Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr hM.ne')
    (add_left_cancel h))

/-- Two fresh indices, with the remaining coordinates unchanged. -/
def fresh (M : ℕ) (c : V → ℤ) (i j : V) (x : V → ℤ) (a b : ℕ) :=
  assign i j x (c i + (M : ℤ)*a) (c j + (M : ℤ)*b)

theorem fresh_mem {x : V → ℤ} {a b : ℕ} (hx : x ∈ box M c n)
    (ha : a ∈ range (n i)) (hb : b ∈ range (n j)) :
    fresh M c i j x a b ∈ box M c n :=
  assign_mem hx (mem_image.mpr ⟨a,ha,rfl⟩) (mem_image.mpr ⟨b,hb,rfl⟩)

/-- Swapping the two entries of the box with two independent line
coordinates is an involution, even when the other axes have different sizes. -/
theorem average (hM : 0 < M) (hij : i ≠ j) (F : (V → ℤ) → ℝ) :
    ∑ x ∈ box M c n, ∑ a ∈ range (n i), ∑ b ∈ range (n j), F (fresh M c i j x a b) =
      (n i : ℝ) * n j * ∑ x ∈ box M c n, F x := by
  let D := box M c n ×ˢ (line M (c i) (n i) ×ˢ line M (c j) (n j))
  let r : (V → ℤ) × ℤ × ℤ → (V → ℤ) × ℤ × ℤ :=
    fun z => (assign i j z.1 z.2.1 z.2.2, z.1 i, z.1 j)
  have hr (z) (hz : z ∈ D) : r z ∈ D := by
    obtain ⟨hx,hab⟩ := mem_product.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact mem_product.mpr ⟨assign_mem hx ha hb,
      mem_product.mpr ⟨Fintype.mem_piFinset.mp hx i, Fintype.mem_piFinset.mp hx j⟩⟩
  have hinv (z) (_ : z ∈ D) : r (r z) = z := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext u
      by_cases hi : u = i
      · simp [r,assign,hi]
      · by_cases hj : u = j <;> simp [r,assign,hi,hj,hij.symm]
    · simp [r,assign]
    · simp [r,assign,hij.symm]
  have h := sum_nbij' (s := D) (t := D)
    (f := fun z => F (r z).1) (g := fun z => F z.1)
    r r hr hr hinv hinv (fun _ _ => rfl)
  simp only [D, sum_product, sum_const, nsmul_eq_mul, card_product, card_line hM, Nat.cast_mul] at h
  simp_rw [sum_line hM] at h
  rw [← mul_sum] at h
  exact h

variable {w : (V → ℤ) → ℝ} {ε L δ : ℝ} {I : Finset ℤ} {f : ℤ → ℝ} {s : ℤ}

/-- A bound for the two free coordinates, uniform in the background,
already has the correct normalization for the full box. -/
theorem bilinear_of_rectangle (hM : 0 < M) (hij : i ≠ j)
    (htest : ∀ x ∈ box M c n, ∀ A B : ℕ → ℝ,
      (∀ a ∈ range (n i), 0 ≤ A a ∧ A a ≤ L) →
      (∀ b ∈ range (n j), 0 ≤ B b ∧ B b ≤ L) →
      |∑ a ∈ range (n i), ∑ b ∈ range (n j),
        w (fresh M c i j x a b) * (A a * B b)| ≤ ε * n i * n j) :
    Bilinear (box M c n) i j w L ε := by
  intro A B hi hj hA hB
  by_cases hne : (box M c n).Nonempty
  · have hlen (v : V) : 0 < n v := by
      obtain ⟨x,hx⟩ := hne
      obtain ⟨a,ha,_⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx v)
      exact Nat.zero_lt_of_lt (mem_range.mp ha)
    let F := fun y => w y * (A y * B y)
    have hrow (x) (hx : x ∈ box M c n) :
        |∑ a ∈ range (n i), ∑ b ∈ range (n j), F (fresh M c i j x a b)| ≤
          ε * n i * n j := by
      let A' := fun a => A (fresh M c i j x a 0)
      let B' := fun b => B (fresh M c i j x 0 b)
      have he₁ (a b : ℕ) : A (fresh M c i j x a b) = A' a :=
        hi _ _ (by simp [fresh,assign])
      have he₂ (a b : ℕ) : B (fresh M c i j x a b) = B' b :=
        hj _ _ (by simp [fresh,assign,hij.symm])
      unfold F
      simp_rw [he₁, he₂]
      exact htest x hx A' B'
        (fun _ ha => hA _ (fresh_mem hx ha (mem_range.mpr (hlen j))))
        (fun _ hb => hB _ (fresh_mem hx (mem_range.mpr (hlen i)) hb))
    have hp : 0 < (n i : ℝ) * n j :=
      mul_pos (Nat.cast_pos.mpr (hlen i)) (Nat.cast_pos.mpr (hlen j))
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, ← average hM hij F]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum hrow).trans
    rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  · simp only [not_nonempty_iff_eq_empty.mp hne, sum_empty, abs_zero, card_empty,
      Nat.cast_zero, mul_zero, le_refl]

/-- The index on edge i → j. The integer s absorbs all fixed offsets. -/
def index (M : ℕ) (c : V → ℤ) (i j : V) (s : ℤ) (x : V → ℤ) : ℤ :=
  s + (x j - c j) / M - (x i - c i) / M

omit [Fintype V] in
theorem index_fresh (hM : 0 < M) (hij : i ≠ j) (x : V → ℤ) (a b : ℕ) :
    index M c i j s (fresh M c i j x a b) = s + b - a := by
  have h : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM.ne'
  simp [index, fresh, assign, hij.symm, Int.mul_ediv_cancel_left _ h]

/-- The full-box test for a finitely supported difference kernel. There is
no loss from the shift, the progression spacing, or any other vertex. -/
theorem bilinear (hM : 0 < M) (hij : i ≠ j)
    (hw : ∀ x ∈ box M c n, w x = f (index M c i j s x))
    (hz : ∀ t ∉ I, f t = 0)
    (hfreq : ∀ ξ : ℝ, ‖fourier I f ξ‖ ≤ δ)
    (hε : 0 ≤ ε) (hcost : δ^2 * L^4 ≤ ε^2 * n i * n j) :
    Bilinear (box M c n) i j w L ε := by
  apply bilinear_of_rectangle hM hij
  intro x hx A B hA hB
  have hsum : ∑ a ∈ range (n i), ∑ b ∈ range (n j),
      w (fresh M c i j x a b) * (A a * B b) =
      ∑ a ∈ range (n i), ∑ b ∈ range (n j), f (s + b - a) * (A a * B b) := by
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    rw [hw _ (fresh_mem hx ha hb), index_fresh hM hij]
  rw [hsum]
  exact rectangle hz hfreq s hε hcost hA hB

variable {g F G : ℤ → ℝ} {d r : ℤ} {v : (V → ℤ) → ℤ}

/-- Only the values on the given integer window enter the test. -/
theorem bilinear_sub (hM : 0 < M) (hij : i ≠ j)
    (hw : ∀ x ∈ box M c n, w x = f (index M c i j s x) - g (index M c i j s x))
    (hI : ∀ x ∈ box M c n, index M c i j s x ∈ I)
    (hfreq : ∀ ξ : ℝ, ‖fourier I f ξ - fourier I g ξ‖ ≤ δ)
    (hε : 0 ≤ ε) (hcost : δ^2 * L^4 ≤ ε^2 * n i * n j) :
    Bilinear (box M c n) i j w L ε := by
  let z := fun t => if t ∈ I then f t - g t else 0
  apply bilinear (s := s) (I := I) (f := z) hM hij _ _ _ hε hcost
  · intro x hx
    simp only [hw x hx, z, hI x hx, ite_true]
  · intro t ht
    simp only [z, ht, ite_false]
  · intro ξ
    have he : fourier I z ξ = fourier I f ξ - fourier I g ξ := by
      rw [← fourier_sub]
      refine sum_congr rfl fun t ht => ?_
      simp only [z, ht, ite_true]
    rw [he]
    exact hfreq ξ

/-- The actual label lies on the progression with the stated index.
The integer s is allowed to have either sign. -/
theorem difference_index (hM : 0 < M) (hr : c j - c i + d = r + (M : ℤ) * s)
    {x : V → ℤ} (hx : x ∈ box M c n) :
    x j - x i + d = r + (M : ℤ) * index M c i j s x := by
  have h : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM.ne'
  obtain ⟨a,_,ha⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx i)
  obtain ⟨b,_,hb⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx j)
  unfold index
  rw [← ha, ← hb, add_sub_cancel_left, add_sub_cancel_left,
    Int.mul_ediv_cancel_left _ h, Int.mul_ediv_cancel_left _ h]
  calc
    _ = c j - c i + d + (M : ℤ) * ((b : ℤ)-a) := by ring
    _ = _ := by rw [hr]; ring

def progression (M : ℕ) (r : ℤ) (F : ℤ → ℝ) (t : ℤ) := F (r + (M : ℤ) * t)

/-- Direct interface for two weights on an affine edge label. -/
theorem bilinear_label (hM : 0 < M) (hij : i ≠ j)
    (hv : ∀ x ∈ box M c n, v x = x j - x i + d)
    (hr : c j - c i + d = r + (M : ℤ) * s)
    (hI : ∀ x ∈ box M c n, index M c i j s x ∈ I)
    (hfreq : ∀ ξ : ℝ, ‖fourier I (progression M r F) ξ -
      fourier I (progression M r G) ξ‖ ≤ δ)
    (hε : 0 ≤ ε) (hcost : δ^2 * L^4 ≤ ε^2 * n i * n j) :
    Bilinear (box M c n) i j (fun x => F (v x) - G (v x)) L ε := by
  refine bilinear_sub hM hij ?_ hI hfreq hε hcost
  intro x hx
  simp only [hv x hx, difference_index hM hr hx, progression]

/-- A uniform integer interval containing all endpoint differences. -/
theorem index_window (hM : 0 < M) (s : ℤ) (i j : V) {x : V → ℤ} (hx : x ∈ box M c n) :
    index M c i j s x ∈ Icc (s - n i + 1) (s + n j - 1) := by
  have h : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM.ne'
  obtain ⟨a,ha,ha'⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx i)
  obtain ⟨b,hb,hb'⟩ := mem_image.mp (Fintype.mem_piFinset.mp hx j)
  unfold index
  rw [← ha', ← hb', add_sub_cancel_left, add_sub_cancel_left,
    Int.mul_ediv_cancel_left _ h, Int.mul_ediv_cancel_left _ h, mem_Icc]
  have := mem_range.mp ha
  have := mem_range.mp hb
  omega

end Box

/-- With eight remaining edges at each endpoint the exponent drops by
sixteen. The choice r = 134 starts from the Fourier exponent 150.
C accounts for the two lower bounds on the side lengths. -/
theorem cost_eight {r : ℕ} {U W C D δ ε : ℝ} {m n : ℕ}
    (hU : 0 < U) (hD : 0 ≤ D) (hmax : D ≤ W * U) (hδ : 0 ≤ δ)
    (hm : δ * U^(16+r) ≤ C * m) (hn : δ * U^(16+r) ≤ C * n)
    (hε : C * W^16 ≤ ε * U^r) :
    δ^2 * (D^8)^4 ≤ ε^2 * m * n := by
  have loss (a : ℕ) (ha : δ * U^(16+r) ≤ C * a) : δ * (D^8)^2 ≤ ε * a := by
    apply le_of_mul_le_mul_right _ (pow_pos hU r)
    calc
      _ = δ * D^16 * U^r := by ring
      _ ≤ δ * (W * U)^16 * U^r :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hmax 16) hδ) (by positivity)
      _ = δ * U^(16+r) * W^16 := by ring
      _ ≤ C * a * W^16 := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = C * W^16 * a := by ring
      _ ≤ ε * U^r * a := mul_le_mul_of_nonneg_right hε (by positivity)
      _ = _ := by ring
  have h : 0 ≤ δ * (D^8)^2 := by positivity
  calc
    _ = δ * (D^8)^2 * (δ * (D^8)^2) := by ring
    _ ≤ ε * m * (ε * n) := mul_le_mul (loss m hm) (loss n hn) h (h.trans (loss m hm))
    _ = _ := by ring

end
end GN06.EdgeFourier
