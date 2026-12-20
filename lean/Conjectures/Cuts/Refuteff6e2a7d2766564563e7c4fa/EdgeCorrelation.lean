import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.EdgeFourier

/-!
Finite correlation estimates for the ordinary joints of GN06. Both
functions are zero outside their own index windows. The integer shift h
corresponds to an actual label difference M*h + r₂ - r₁.
-/

namespace GN06.EdgeCorrelation

open Finset GN06.EdgeFourier
open scoped ComplexConjugate Real

noncomputable section

variable {I J K H : Finset ℤ} {f g f₁ f₂ g₁ g₂ : ℤ → ℝ} {δ : ℝ}

/-- All possibly nonzero shifts, including negative ones. -/
def shifts (I J : Finset ℤ) := I.biUnion fun x => J.image fun y => y-x

theorem mem_shifts {x y : ℤ} (hx : x ∈ I) (hy : y ∈ J) : y-x ∈ shifts I J :=
  mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,hy,rfl⟩⟩

/-- Cross-correlation of the two restricted functions with shift h. -/
def corr (I J : Finset ℤ) (f g : ℤ → ℝ) (h : ℤ) : ℝ :=
  ∑ x ∈ I, ∑ y ∈ J, if y-x = h then f x * g y else 0

theorem corr_outside {h : ℤ} (hh : h ∉ shifts I J) : corr I J f g h = 0 := by
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  have he : y-x ≠ h := fun he => hh (he ▸ mem_shifts hx hy)
  simp only [he, ite_false]

theorem corr_shift (I J : Finset ℤ) (f g : ℤ → ℝ) (h : ℤ) :
    corr I J f g h = ∑ x ∈ I, if x+h ∈ J then f x * g (x+h) else 0 := by
  simp only [corr, sub_eq_iff_eq_add', sum_ite_eq']

theorem corr_zero (I : Finset ℤ) (f : ℤ → ℝ) :
    corr I I f f 0 = ∑ x ∈ I, f x ^ 2 := by
  rw [corr_shift]
  refine sum_congr rfl fun x hx => ?_
  simp only [add_zero,hx,ite_true,sq]

private theorem phase_sub (x y : ℤ) (ξ : ℝ) :
    Complex.exp (2 * (π : ℂ) * Complex.I * ξ * ((y-x : ℤ) : ℂ)) =
      conj (Complex.exp (2 * (π : ℂ) * Complex.I * ξ * x)) *
        Complex.exp (2 * (π : ℂ) * Complex.I * ξ * y) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [Int.cast_sub,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast]
  ring

/-- Exact product formula at every real frequency. -/
theorem fourier_corr (hk : shifts I J ⊆ K) (f g : ℤ → ℝ) (ξ : ℝ) :
    fourier K (corr I J f g) ξ = conj (fourier I f ξ) * fourier J g ξ := by
  simp only [fourier, corr, Complex.ofReal_sum, map_sum]
  conv_lhs => simp only [sum_mul]
  rw [sum_mul_sum, sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_eq_single_of_mem (y-x) (hk (mem_shifts hx hy))]
  · simp only [ite_true, Complex.ofReal_mul, map_mul, Complex.conj_ofReal, phase_sub]
    ring
  · intro h _ hne
    simp only [hne.symm, ite_false, Complex.ofReal_zero, zero_mul]

/-- A period greater than this quantity suffices for Parseval. -/
def radius (I : Finset ℤ) := (shifts I I).sup Int.natAbs

/-- Invert the autocorrelation at zero, with a period avoiding aliasing. -/
theorem parseval {q : ℕ} [NeZero q] (hd : radius I < q) (f : ℤ → ℝ) :
    ∑ k : ZMod q, ‖sample I f k‖^2 = (q : ℝ) * ∑ x ∈ I, f x^2 := by
  have hh (t) (ht : t ∈ shifts I I) : (t - 0).natAbs < q := by
    rw [sub_zero]
    exact lt_of_le_of_lt (le_sup (f := Int.natAbs) ht) hd
  have hi := invert (f := corr I I f f) (fun _ ht => corr_outside ht) hh
  simp only [wave, neg_zero, Int.cast_zero, mul_zero, AddChar.map_zero_eq_one, mul_one,
    corr_zero, sample, fourier_corr (Subset.refl (shifts I I))] at hi
  apply Complex.ofReal_injective
  simp only [sample, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj] at hi ⊢
  rw [← hi]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem split_error {a b c d : ℂ} (ha : ‖a-c‖ ≤ δ) (hb : ‖b-d‖ ≤ δ) :
    ‖conj a * b - conj c * d‖^2 ≤ 2 * δ^2 * (‖b‖^2 + ‖c‖^2) := by
  have he : conj a * b - conj c * d = conj (a-c) * b + conj c * (b-d) := by
    rw [map_sub]
    ring
  have h : ‖conj a * b - conj c * d‖ ≤ δ * ‖b‖ + ‖c‖ * δ := by
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  linarith only [sq_nonneg (δ * ‖b‖ - ‖c‖ * δ)]

/-- The two unaltered factors are the second true weight and the first
model weight. No dependence on the number of possible shifts remains. -/
theorem total_sq (hk : shifts I J ⊆ K)
    (h₁ : ∀ ξ : ℝ, ‖fourier I f₁ ξ - fourier I g₁ ξ‖ ≤ δ)
    (h₂ : ∀ ξ : ℝ, ‖fourier J f₂ ξ - fourier J g₂ ξ‖ ≤ δ) :
    ∑ h ∈ K, (corr I J f₁ f₂ h - corr I J g₁ g₂ h)^2 ≤
      2 * δ^2 * ((∑ y ∈ J, f₂ y ^ 2) + ∑ x ∈ I, g₁ x ^ 2) := by
  let q := radius I + radius J + radius K + 1
  have : NeZero q := ⟨by unfold q; omega⟩
  have hi : radius I < q := by unfold q; omega
  have hj : radius J < q := by unfold q; omega
  have hh : radius K < q := by unfold q; omega
  let e := fun h => corr I J f₁ f₂ h - corr I J g₁ g₂ h
  have hpoint (k : ZMod q) :
      ‖sample K e k‖^2 ≤ 2 * δ^2 * (‖sample J f₂ k‖^2 + ‖sample I g₁ k‖^2) := by
    unfold sample e
    rw [fourier_sub, fourier_corr hk, fourier_corr hk]
    exact split_error (h₁ _) (h₂ _)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos q) : (0 : ℝ) < q)
  rw [← parseval hh e]
  apply (sum_le_sum (s := univ) (fun k _ => hpoint k)).trans
  rw [← mul_sum, sum_add_distrib, parseval hj, parseval hi]
  exact le_of_eq (by ring)

/-- The shift set under test may be arbitrary. Each sequence is
restricted to its own window before forming its correlation. -/
theorem correlation_sq (H : Finset ℤ)
    (h₁ : ∀ ξ : ℝ, ‖fourier I f₁ ξ - fourier I g₁ ξ‖ ≤ δ)
    (h₂ : ∀ ξ : ℝ, ‖fourier J f₂ ξ - fourier J g₂ ξ‖ ≤ δ) :
    ∑ h ∈ H, (corr I J f₁ f₂ h - corr I J g₁ g₂ h)^2 ≤
      2 * δ^2 * ((∑ y ∈ J, f₂ y ^ 2) + ∑ x ∈ I, g₁ x ^ 2) := by
  apply le_trans _ (total_sq (K := H ∪ shifts I J) subset_union_right h₁ h₂)
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => sq_nonneg _

theorem corr_of_support (I : Finset ℤ) (f : ℤ → ℝ) (h : ℤ) (hg : ∀ y ∉ J, g y = 0) :
    corr I J f g h = ∑ x ∈ I, f x * g (x+h) := by
  rw [corr_shift]
  refine sum_congr rfl fun x _ => ?_
  split
  · rfl
  · rename_i hy
    rw [hg _ hy, mul_zero]

/-- The shifted-sum form for zero-extended functions. -/
theorem shifted_sq (H : Finset ℤ)
    (hf : ∀ y ∉ J, f₂ y = 0) (hg : ∀ y ∉ J, g₂ y = 0)
    (h₁ : ∀ ξ : ℝ, ‖fourier I f₁ ξ - fourier I g₁ ξ‖ ≤ δ)
    (h₂ : ∀ ξ : ℝ, ‖fourier J f₂ ξ - fourier J g₂ ξ‖ ≤ δ) :
    ∑ h ∈ H, (∑ x ∈ I, (f₁ x * f₂ (x+h) - g₁ x * g₂ (x+h)))^2 ≤
      2 * δ^2 * ((∑ y ∈ J, f₂ y ^ 2) + ∑ x ∈ I, g₁ x ^ 2) := by
  simpa only [corr_of_support I f₁ _ hf, corr_of_support I g₁ _ hg, sum_sub_distrib]
    using correlation_sq H h₁ h₂

section Counts

variable {τ D : ℝ} {h : ℤ}

def bad (I J H : Finset ℤ) (f g : ℤ → ℝ) (τ : ℝ) :=
  H.filter fun h => corr I J f g h < τ

/-- Chebyshev at a fixed threshold. All tested model correlations
must be at least twice the target for the true correlation. -/
theorem bad_card (hτ : 0 ≤ τ) (hl : ∀ h ∈ H, 2*τ ≤ corr I J g₁ g₂ h)
    (h₁ : ∀ ξ : ℝ, ‖fourier I f₁ ξ - fourier I g₁ ξ‖ ≤ δ)
    (h₂ : ∀ ξ : ℝ, ‖fourier J f₂ ξ - fourier J g₂ ξ‖ ≤ δ) :
    (bad I J H f₁ f₂ τ).card * τ^2 ≤
      2 * δ^2 * ((∑ y ∈ J, f₂ y ^ 2) + ∑ x ∈ I, g₁ x ^ 2) := by
  apply le_trans _ (correlation_sq (bad I J H f₁ f₂ τ) h₁ h₂)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun h hh => ?_
  obtain ⟨hm,hbad⟩ := mem_filter.mp hh
  rw [← sq_abs (corr I J f₁ f₂ h - corr I J g₁ g₂ h)]
  apply pow_le_pow_left₀ hτ _ 2
  apply le_trans _ (neg_le_abs _)
  linarith only [hbad, hl h hm]

/-- Indices of true nonzero pairs. The shared integer determines both
progression values and therefore also determines the intermediate center. -/
def candidates (I J : Finset ℤ) (f g : ℤ → ℝ) (h : ℤ) :=
  I.filter fun x => x+h ∈ J ∧ f x ≠ 0 ∧ g (x+h) ≠ 0

theorem corr_candidates (I J : Finset ℤ) (f g : ℤ → ℝ) (h : ℤ) :
    corr I J f g h = ∑ x ∈ candidates I J f g h, f x * g (x+h) := by
  rw [corr_shift, candidates, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hy : x+h ∈ J
  · by_cases hx : f x = 0
    · simp [hx]
    · by_cases hg : g (x+h) = 0 <;> simp [hx,hy,hg]
  · simp [hy]

theorem candidates_lower (hh : h ∈ H) (hn : h ∉ bad I J H f g τ)
    (hf : ∀ x ∈ I, 0 ≤ f x ∧ f x ≤ D) (hg : ∀ y ∈ J, 0 ≤ g y ∧ g y ≤ D) :
    τ ≤ (candidates I J f g h).card * D^2 := by
  have ht : τ ≤ corr I J f g h :=
    le_of_not_gt (fun hlt => hn (mem_filter.mpr ⟨hh,hlt⟩))
  rw [corr_candidates] at ht
  apply ht.trans
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hi,hj,_⟩ := mem_filter.mp hx
  rw [sq]
  exact mul_le_mul (hf x hi).2 (hg _ hj).2 (hg _ hj).1 ((hf _ hi).1.trans (hf _ hi).2)

private theorem energy_bound (hf : ∀ x ∈ I, 0 ≤ f x ∧ f x ≤ D) :
    ∑ x ∈ I, (f x)^2 ≤ I.card * D^2 := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => pow_le_pow_left₀ (hf x hx).1 (hf x hx).2 _

end Counts

section Size

variable {K N p B : ℕ}

private theorem count_budget (hp : 10 ≤ p) (hk : 2 ≤ K) (hN : 0 < N)
    (hd : 0 ≤ δ) (hδ : δ * (K:ℝ)^p ≤ N)
    (h : (B:ℝ) * ((N:ℝ)/K)^2 ≤ 2 * δ^2 * (N * (K:ℝ)^5)) :
    B * K^(p+2) ≤ N := by
  have hK : (2:ℝ) ≤ K := by exact_mod_cast hk
  have kp : (0:ℝ) < K := lt_of_lt_of_le (by norm_num) hK
  have np : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hpow : 2 * (K:ℝ)^(p+9) ≤ (K:ℝ)^(p*2) := by
    calc
      _ ≤ (K:ℝ)^(p+9) * K := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hK (by positivity)
      _ = (K:ℝ)^(p+9+1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [hK]) (by omega)
  have hu : (B:ℝ) * (N:ℝ)^2 ≤ 2 * δ^2 * N * (K:ℝ)^7 := by
    calc
      _ = (B:ℝ) * ((N:ℝ)/K)^2 * (K:ℝ)^2 := by
        rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ kp.ne']
      _ ≤ 2 * δ^2 * (N * (K:ℝ)^5) * (K:ℝ)^2 :=
        mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := by ring
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_pow]
  apply le_of_mul_le_mul_right _ (pow_pos np 2)
  calc
    _ = (B:ℝ) * (N:ℝ)^2 * (K:ℝ)^(p+2) := by ring
    _ ≤ 2 * δ^2 * N * (K:ℝ)^7 * (K:ℝ)^(p+2) :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ = δ^2 * N * (2 * (K:ℝ)^(p+9)) := by ring
    _ ≤ δ^2 * N * (K:ℝ)^(p*2) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (δ * (K:ℝ)^p)^2 * N := by rw [pow_mul]; ring
    _ ≤ (N:ℝ)^2 * N :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hδ 2) np.le
    _ = _ := mul_comm _ _

/-- A single list saves two powers beyond the target. This is enough
for a union of at most K lists and the additional forbidden value zero. -/
theorem bad_budget (hp : 10 ≤ p) (hk : 2 ≤ K) (hN : 0 < N)
    (hδ : δ * (K:ℝ)^p ≤ N)
    (hw : I.card + J.card ≤ N * K)
    (hf : ∀ y ∈ J, 0 ≤ f₂ y ∧ f₂ y ≤ (K:ℝ)^2)
    (hg : ∀ x ∈ I, 0 ≤ g₁ x ∧ g₁ x ≤ (K:ℝ)^2)
    (hl : ∀ h ∈ H, 2*((N:ℝ)/K) ≤ corr I J g₁ g₂ h)
    (h₁ : ∀ ξ : ℝ, ‖fourier I f₁ ξ - fourier I g₁ ξ‖ ≤ δ)
    (h₂ : ∀ ξ : ℝ, ‖fourier J f₂ ξ - fourier J g₂ ξ‖ ≤ δ) :
    (bad I J H f₁ f₂ ((N:ℝ)/K)).card * K^(p+2) ≤ N := by
  apply count_budget hp hk hN ((norm_nonneg _).trans (h₁ 0)) hδ
  apply (bad_card (by positivity : (0:ℝ) ≤ N / (K:ℝ)) hl h₁ h₂).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (add_le_add (energy_bound hf) (energy_bound hg)).trans
  have hw' : (J.card:ℝ) + I.card ≤ N * (K:ℝ) := by
    rw [add_comm]
    exact_mod_cast hw
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right hw' (by positivity)).trans (le_of_eq (by ring))

/-- Every retained shift has enough true candidates under the same
K² bound on both weights. -/
theorem candidates_budget {h : ℤ} (hk : 0 < K) (hh : h ∈ H)
    (hn : h ∉ bad I J H f g ((N:ℝ)/K))
    (hf : ∀ x ∈ I, 0 ≤ f x ∧ f x ≤ (K:ℝ)^2)
    (hg : ∀ y ∈ J, 0 ≤ g y ∧ g y ≤ (K:ℝ)^2) :
    N ≤ (candidates I J f g h).card * K^5 := by
  have hc := candidates_lower hh hn hf hg
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_pow]
  exact ((div_le_iff₀ (Nat.cast_pos.mpr hk : (0:ℝ) < K)).mp hc).trans (le_of_eq (by ring))

end Size

section Union

variable {ι : Type*} {E : Finset ι} {A : ι → Finset ℤ} {P : ι → ℤ → ℤ} {k N p : ℕ}

/-- Each list has its own map to actual differences. In particular either
choice of orientation is permitted. Zero is excluded even for empty lists. -/
def combine (E : Finset ι) (A : ι → Finset ℤ) (P : ι → ℤ → ℤ) :=
  insert 0 (E.biUnion fun a => (A a).image (P a))

theorem outside {a : ι} {h : ℤ} (ha : a ∈ E) (hh : P a h ∉ combine E A P) :
    h ∉ A a := by
  intro hm
  exact hh (mem_insert_of_mem (mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨h,hm,rfl⟩⟩))

/-- One extra forbidden difference and at most k families. No disjointness
or injectivity of the maps to actual differences is needed. -/
theorem combine_card (hk : 2 ≤ k) (hN : 2*k^p ≤ N) (hE : E.card ≤ k)
    (hA : ∀ a ∈ E, (A a).card * k^(p+2) ≤ N) (P : ι → ℤ → ℤ) :
    (combine E A P).card * k^p ≤ N := by
  let t := N / k^(p+2)
  have kp : 0 < k := by omega
  have h (a) (ha : a ∈ E) : ((A a).image (P a)).card ≤ t :=
    card_image_le.trans ((Nat.le_div_iff_mul_le (Nat.pow_pos kp)).mpr (hA a ha))
  have hc : (combine E A P).card ≤ k*t+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_biUnion_le_card_mul E _ t h).trans (Nat.mul_le_mul_right t hE)) 1)
  have ht : 2*(k*t*k^p) ≤ N := by
    calc
      _ = t * k^p * k * 2 := by ring
      _ ≤ t * k^p * k * k := Nat.mul_le_mul_left _ hk
      _ = t * k^(p+2) := by rw [pow_add]; ring
      _ ≤ N := Nat.div_mul_le_self _ _
  have hh := Nat.mul_le_mul_right (k^p) hc
  rw [Nat.add_mul, Nat.one_mul] at hh
  omega

private theorem room_of_power {m : ℕ} (hk : 2 ≤ k)
    (hm : 133 ≤ m) (hn : k^m ≤ N) : 2*k^132 ≤ N := by
  calc
    _ ≤ k * k^132 := Nat.mul_le_mul_right _ hk
    _ = k^133 := by rw [pow_succ k 132, Nat.mul_comm]
    _ ≤ k^m := Nat.pow_le_pow_right (by omega) hm
    _ ≤ N := hn

/-- The window and lower length fields of the scale budget suffice
for the extra unit of cardinality when p is 132. -/
theorem room_for_zero {j : ℕ} (hk : 2 ≤ k)
    (hw : k^500 < 2^(1024*j)) (hn : 2^(3000000*j) ≤ N) : 2*k^132 ≤ N := by
  have hh : 2^(1024*j) ≤ 2^(3000000*j) := Nat.pow_le_pow_right (by decide) (by omega)
  exact room_of_power hk (by decide : 133 ≤ 500) ((Nat.le_of_lt hw).trans (hh.trans hn))

end Union

/-- One fixed choice of local classes and endpoint windows. H lists the
integer shifts for which the model lower bound is available. -/
structure Pair where
  r₁ : ℤ
  r₂ : ℤ
  I : Finset ℤ
  J : Finset ℤ
  H : Finset ℤ

variable {M k N : ℕ} {F G : ℤ → ℝ}

namespace Pair

def difference (T : Pair) (M : ℕ) (h : ℤ) := (M:ℤ)*h + T.r₂ - T.r₁

theorem difference_eq (T : Pair) (M : ℕ) (x h : ℤ) :
    T.r₁ + (M:ℤ)*x + T.difference M h = T.r₂ + (M:ℤ)*(x+h) := by
  unfold difference
  ring

def faulty (T : Pair) (M k N : ℕ) (F : ℤ → ℝ) :=
  bad T.I T.J T.H (progression M T.r₁ F) (progression M T.r₂ F) ((N:ℝ)/k)

def choices (T : Pair) (M : ℕ) (F : ℤ → ℝ) (h : ℤ) :=
  candidates T.I T.J (progression M T.r₁ F) (progression M T.r₂ F) h

/-- All analytic assumptions are local to the two windows. -/
structure Good (T : Pair) (M k N : ℕ) (F G : ℤ → ℝ) (δ : ℝ) : Prop where
  width : T.I.card + T.J.card ≤ N*k
  true₁ : ∀ x ∈ T.I, 0 ≤ progression M T.r₁ F x ∧ progression M T.r₁ F x ≤ (k:ℝ)^2
  true₂ : ∀ y ∈ T.J, 0 ≤ progression M T.r₂ F y ∧ progression M T.r₂ F y ≤ (k:ℝ)^2
  model₁ : ∀ x ∈ T.I, 0 ≤ progression M T.r₁ G x ∧ progression M T.r₁ G x ≤ (k:ℝ)^2
  lower : ∀ h ∈ T.H, 2*((N:ℝ)/k) ≤
    corr T.I T.J (progression M T.r₁ G) (progression M T.r₂ G) h
  freq₁ : ∀ ξ : ℝ, ‖fourier T.I (progression M T.r₁ F) ξ -
    fourier T.I (progression M T.r₁ G) ξ‖ ≤ δ
  freq₂ : ∀ ξ : ℝ, ‖fourier T.J (progression M T.r₂ F) ξ -
    fourier T.J (progression M T.r₂ G) ξ‖ ≤ δ

variable {T : Pair}

theorem Good.faulty_budget (h : T.Good M k N F G δ) (hk : 2 ≤ k) (hn : 0 < N)
    (hδ : δ * (k:ℝ)^132 ≤ N) : (T.faulty M k N F).card * k^134 ≤ N :=
  bad_budget (p := 132) (by decide) hk hn hδ h.width h.true₂ h.model₁ h.lower h.freq₁ h.freq₂

theorem Good.many (h : T.Good M k N F G δ) (hk : 0 < k) {t : ℤ}
    (ht : t ∈ T.H) (ht' : t ∉ T.faulty M k N F) :
    N ≤ (T.choices M F t).card * k^5 :=
  candidates_budget hk ht ht' h.true₁ h.true₂

/-- Unpack a choice as two actual labels with the prescribed difference. -/
theorem choice_labels {t x : ℤ} (hx : x ∈ T.choices M F t) :
    x ∈ T.I ∧ x+t ∈ T.J ∧ F (T.r₁ + (M:ℤ)*x) ≠ 0 ∧
      F (T.r₁ + (M:ℤ)*x + T.difference M t) ≠ 0 := by
  rw [difference_eq]
  exact mem_filter.mp hx

end Pair

section Families

variable {ι : Type*} {E : Finset ι} {T : ι → Pair}

/-- Actual forbidden differences for all local classes, with zero included. -/
def exceptions (E : Finset ι) (T : ι → Pair) (M k N : ℕ) (F : ℤ → ℝ) : Finset ℤ :=
  combine E (fun a => (T a).faulty M k N F) (fun a => (T a).difference M)

/-- The exact integer budget used by the boundary rows. -/
theorem exceptions_card (hk : 2 ≤ k) (hn : 2*k^132 ≤ N)
    (hδ : δ * (k:ℝ)^132 ≤ N) (he : E.card ≤ k)
    (h : ∀ a ∈ E, (T a).Good M k N F G δ) :
    (exceptions E T M k N F).card * k^132 ≤ N := by
  have hn' : 0 < N :=
    lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.pow_pos (by omega : 0 < k))) hn
  exact combine_card hk hn he (fun a ha => (h a ha).faulty_budget hk hn' hδ)
    (fun a => (T a).difference M)

/-- Retained differences work in all applicable lists simultaneously. -/
theorem many_outside (hk : 0 < k) (h : ∀ a ∈ E, (T a).Good M k N F G δ)
    {a : ι} (ha : a ∈ E) {t : ℤ} (ht : t ∈ (T a).H)
    (hout : (T a).difference M t ∉ exceptions E T M k N F) :
    N ≤ ((T a).choices M F t).card * k^5 :=
  (h a ha).many hk ht (outside (A := fun a => (T a).faulty M k N F)
    (P := fun a => (T a).difference M) ha hout)

end Families

namespace Pair

variable {T : Pair} {t Δ : ℤ}

/-- Recover the shift from the signed difference in the original labels. -/
def offset (T : Pair) (M : ℕ) (Δ : ℤ) := (Δ + T.r₁ - T.r₂) / (M:ℤ)

theorem difference_offset (hΔ : (M:ℤ) ∣ Δ + T.r₁ - T.r₂) :
    T.difference M (T.offset M Δ) = Δ := by
  rw [difference, offset, mul_comm, Int.ediv_mul_cancel hΔ]
  ring

theorem offset_difference (hM : 0 < M) (T : Pair) (t : ℤ) :
    T.offset M (T.difference M t) = t := by
  have he : T.difference M t + T.r₁ - T.r₂ = (M:ℤ)*t := by
    unfold difference
    ring
  rw [offset, he, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hM.ne')]

def labels (T : Pair) (M : ℕ) (F : ℤ → ℝ) (t : ℤ) :=
  (T.choices M F t).image fun x => T.r₁ + (M:ℤ)*x

theorem labels_card (hM : 0 < M) (T : Pair) (F : ℤ → ℝ) (t : ℤ) :
    (T.labels M F t).card = (T.choices M F t).card := by
  apply card_image_of_injOn
  intro x _ y _ h
  exact Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr hM.ne') (add_left_cancel h)

/-- Every first label has a genuine second label at distance Δ, with both
indices in their prescribed windows. -/
theorem labels_spec (hΔ : (M:ℤ) ∣ Δ + T.r₁ - T.r₂) {p : ℤ}
    (hp : p ∈ T.labels M F (T.offset M Δ)) :
    F p ≠ 0 ∧ F (p+Δ) ≠ 0 ∧
      (∃ x ∈ T.I, p = T.r₁ + (M:ℤ)*x) ∧
      (∃ y ∈ T.J, p+Δ = T.r₂ + (M:ℤ)*y) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hi,hj,hf,hg⟩ := choice_labels hx
  rw [difference_offset hΔ] at hg
  have he := T.difference_eq M x (T.offset M Δ)
  rw [difference_offset hΔ] at he
  exact ⟨hf,hg,⟨x,hi,rfl⟩,⟨_,hj,he⟩⟩

/-- Translating or reflecting the first label to obtain the intermediate
center preserves the number of choices. -/
theorem centers_card (hM : 0 < M) (T : Pair) (F : ℤ → ℝ)
    (t z : ℤ) (inc : Bool) :
    ((T.labels M F t).image (fun p => if inc then z+p else z-p)).card =
      (T.choices M F t).card := by
  rw [← labels_card hM]
  apply card_image_of_injOn
  intro x _ y _ he
  cases inc <;> simp at he <;> exact he

end Pair

theorem many_labels {ι : Type*} {E : Finset ι} {T : ι → Pair} (hM : 0 < M)
    (hk : 0 < k) (h : ∀ a ∈ E, (T a).Good M k N F G δ) {a : ι} (ha : a ∈ E)
    {Δ : ℤ} (hΔ : (M:ℤ) ∣ Δ + (T a).r₁ - (T a).r₂)
    (ht : (T a).offset M Δ ∈ (T a).H) (hout : Δ ∉ exceptions E T M k N F) :
    N ≤ ((T a).labels M F ((T a).offset M Δ)).card * k^5 := by
  rw [Pair.labels_card hM]
  apply many_outside hk h ha ht
  rw [Pair.difference_offset hΔ]
  exact hout

section Model

variable {P : Finset ℕ} {L p : ℕ}

/-- Same statement as the line-sieve input Many. Only two residues per
prime will be used, so the existing nine-residue bound suffices. -/
def LineBound (P : Finset ℕ) (N L : ℕ) : Prop :=
  ∀ B : ℕ → Finset ℕ, (∀ p ∈ P, B p ⊆ range p ∧ (B p).card ≤ 9) →
    N ≤ L * ((range N).filter (fun a => ∀ p ∈ P, a % p ∉ B p)).card

private def hits (M N : ℕ) (z : ℤ) (p : ℕ) :=
  ((range N).filter fun a : ℕ => (p:ℤ) ∣ z + (M:ℤ)*a).image (· % p)

private theorem hits_one (hp : p.Coprime M) (N : ℕ) (z : ℤ) :
    (hits M N z p).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  change a ≡ b [MOD p]
  apply Nat.ModEq.cancel_left_of_coprime hp
  apply Int.natCast_modEq_iff.mp
  rw [Int.modEq_iff_dvd,Nat.cast_mul,Nat.cast_mul]
  have h := dvd_sub (mem_filter.mp hb).2 (mem_filter.mp ha).2
  rwa [add_sub_add_left_eq_sub] at h

private theorem hits_subset (hp : 0 < p) (M N : ℕ) (z : ℤ) :
    hits M N z p ⊆ range p := by
  intro i hi
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Nat.mod_lt a hp)

/-- Simultaneously sieve two translated progressions on one interval. -/
theorem two_lines (hp : ∀ p ∈ P, p.Prime ∧ ¬p ∣ M)
    (hs : LineBound P N L) (c d : ℤ) :
    ∃ A ⊆ range N, N ≤ L * A.card ∧ ∀ a ∈ A, ∀ p ∈ P,
      ¬ (p:ℤ) ∣ c + (M:ℤ)*a ∧ ¬ (p:ℤ) ∣ d + (M:ℤ)*a := by
  let B := fun p => hits M N c p ∪ hits M N d p
  have hm (p) (ht : p ∈ P) : B p ⊆ range p ∧ (B p).card ≤ 9 := by
    obtain ⟨hprime,hnd⟩ := hp p ht
    have hc := hprime.coprime_iff_not_dvd.mpr hnd
    refine ⟨union_subset (hits_subset hprime.pos _ _ _) (hits_subset hprime.pos _ _ _),?_⟩
    exact (card_union_le _ _).trans ((Nat.add_le_add
      (hits_one hc N c) (hits_one hc N d)).trans (by decide))
  refine ⟨_,filter_subset _ _,hs B hm,?_⟩
  intro a ha p ht
  obtain ⟨hr,hb⟩ := mem_filter.mp ha
  constructor
  · intro hd
    exact hb p ht (mem_union_left _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨hr,hd⟩,rfl⟩))
  · intro hd
    exact hb p ht (mem_union_right _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨hr,hd⟩,rfl⟩))

/-- A lower bound from any common subset with both weights at least one. -/
theorem lower_of_subset {t : ℤ} {A : Finset ℤ}
    (hf : ∀ x ∈ I, 0 ≤ f x) (hg : ∀ y ∈ J, 0 ≤ g y)
    (ha : ∀ x ∈ A, x ∈ I ∧ x+t ∈ J ∧ 1 ≤ f x ∧ 1 ≤ g (x+t)) :
    (A.card:ℝ) ≤ corr I J f g t := by
  rw [corr_shift]
  have hs : A ⊆ I := fun x hx => (ha x hx).1
  calc
    (A.card:ℝ) = ∑ _x ∈ A, (1:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ∑ x ∈ A, (if x+t ∈ J then f x * g (x+t) else 0) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨_,hj,hf',hg'⟩ := ha x hx
      simp only [hj, ite_true]
      exact one_le_mul_of_one_le_of_one_le hf' hg'
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun x hx _ => by
      split
      · rename_i hy
        exact mul_nonneg (hf _ hx) (hg _ hy)
      · exact le_rfl

end Model

namespace Pair

/-- Geometric input to the two local estimates. The two windows can be
different. For each tested shift it suffices to know a common interval
of N consecutive indices somewhere inside their intersection. -/
structure Frame (T : Pair) (M k N : ℕ) (W : ℤ → Prop) : Prop where
  width : T.I.card + T.J.card ≤ N*k
  reduced₁ : T.r₁.natAbs.Coprime M
  reduced₂ : T.r₂.natAbs.Coprime M
  interval₁ : ∃ a b, T.I = Icc a b
  interval₂ : ∃ a b, T.J = Icc a b
  band₁ : ∀ x ∈ T.I, W (T.r₁ + (M:ℤ)*x)
  band₂ : ∀ x ∈ T.J, W (T.r₂ + (M:ℤ)*x)
  overlap : ∀ t ∈ T.H, ∃ z : ℤ, ∀ a ∈ range N, z + a ∈ T.I ∧ z + a + t ∈ T.J

variable {W : ℤ → Prop} {T : Pair} {P : Finset ℕ} {L : ℕ} {B : ℝ}

theorem Frame.lower (hw : T.Frame M k N W) (hk : 0 < k) (hL : 2*L ≤ k)
    (hp : ∀ p ∈ P, p.Prime ∧ ¬p ∣ M) (hs : LineBound P N L)
    (hg : ∀ z, W z → 0 ≤ G z ∧ G z ≤ B ∧ ((∀ p ∈ P, ¬(p:ℤ) ∣ z) → 1 ≤ G z))
    {t : ℤ} (ht : t ∈ T.H) :
    2*((N:ℝ)/k) ≤ corr T.I T.J (progression M T.r₁ G) (progression M T.r₂ G) t := by
  obtain ⟨z,hz⟩ := hw.overlap t ht
  let c := T.r₁ + (M:ℤ)*z
  let d := T.r₂ + (M:ℤ)*(z+t)
  obtain ⟨A,hA,hn,ha⟩ := two_lines hp hs c d
  let X := A.image fun a : ℕ => z + (a:ℤ)
  have hcard : X.card = A.card := by
    apply card_image_of_injOn
    intro a _ b _ he
    exact Int.natCast_inj.mp (add_left_cancel he)
  have hh : 2*N ≤ X.card*k := by
    rw [hcard, Nat.mul_comm A.card]
    exact (Nat.mul_le_mul_left 2 hn).trans (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hL)
  have hcount : 2*((N:ℝ)/k) ≤ X.card := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hk : 0 < (k:ℝ))).mpr
    exact_mod_cast hh
  apply hcount.trans
  apply lower_of_subset (fun _ hx => (hg _ (hw.band₁ _ hx)).1)
    (fun _ hy => (hg _ (hw.band₂ _ hy)).1)
  intro x hx
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hj⟩ := hz a (hA ha')
  refine ⟨hi,hj,(hg _ (hw.band₁ _ hi)).2.2 ?_,(hg _ (hw.band₂ _ hj)).2.2 ?_⟩
  · intro p hpm
    have e : T.r₁ + (M:ℤ)*(z+a) = c + (M:ℤ)*a := by unfold c; ring
    rw [e]
    exact (ha a ha' p hpm).1
  · intro p hpm
    have e : T.r₂ + (M:ℤ)*(z+a+t) = d + (M:ℤ)*a := by unfold d; ring
    rw [e]
    exact (ha a ha' p hpm).2

/-- The last four arguments agree with the fields large, prime, model
and frequency of the prime estimate. The model lower bound is derived
from the line sieve. -/
theorem Frame.good (hw : T.Frame M k N W) (hk : 0 < k) (hL : 2*L ≤ k)
    (hp : ∀ p ∈ P, p.Prime ∧ ¬p ∣ M) (hs : LineBound P N L)
    (hB : B ≤ (k:ℝ)^2)
    (hf : ∀ z, W z → 0 ≤ F z ∧ F z ≤ (k:ℝ)^2 ∧ (F z ≠ 0 → z.toNat.Prime))
    (hg : ∀ z, W z → 0 ≤ G z ∧ G z ≤ B ∧ ((∀ p ∈ P, ¬(p:ℤ) ∣ z) → 1 ≤ G z))
    (hfreq : ∀ r : ℤ, r.natAbs.Coprime M → ∀ l u : ℤ,
      (∀ t ∈ Icc l u, W (r + (M:ℤ)*t)) → ∀ ξ : ℝ,
      ‖fourier (Icc l u) (progression M r F) ξ - fourier (Icc l u) (progression M r G) ξ‖ ≤ δ) :
    T.Good M k N F G δ := by
  refine ⟨hw.width,?_,?_,?_,fun _ ht => hw.lower hk hL hp hs hg ht,?_,?_⟩
  · intro x hx
    have h := hf _ (hw.band₁ _ hx)
    exact ⟨h.1,h.2.1⟩
  · intro y hy
    have h := hf _ (hw.band₂ _ hy)
    exact ⟨h.1,h.2.1⟩
  · intro x hx
    have h := hg _ (hw.band₁ _ hx)
    exact ⟨h.1,h.2.1.trans hB⟩
  · obtain ⟨a,b,he⟩ := hw.interval₁
    rw [he]
    exact hfreq _ hw.reduced₁ a b (he ▸ hw.band₁)
  · obtain ⟨a,b,he⟩ := hw.interval₂
    rw [he]
    exact hfreq _ hw.reduced₂ a b (he ▸ hw.band₂)

theorem Frame.prime_labels (hw : T.Frame M k N W)
    (hf : ∀ z, W z → 0 ≤ F z ∧ F z ≤ (k:ℝ)^2 ∧ (F z ≠ 0 → z.toNat.Prime))
    {Δ p : ℤ} (hΔ : (M:ℤ) ∣ Δ + T.r₁ - T.r₂)
    (hp : p ∈ T.labels M F (T.offset M Δ)) :
    p.toNat.Prime ∧ (p+Δ).toNat.Prime := by
  obtain ⟨h₁,h₂,⟨x,hx,he⟩,⟨y,hy,he'⟩⟩ := labels_spec hΔ hp
  exact ⟨(hf p (he.symm ▸ hw.band₁ x hx)).2.2 h₁,
    (hf (p+Δ) (he'.symm ▸ hw.band₂ y hy)).2.2 h₂⟩

end Pair

namespace Pair

variable {X : ℕ} {u v Δ : ℤ}

/-- Translate a possibly negative residue to the first copy above X. -/
def lift (M X : ℕ) (r : ℤ) := (X:ℤ) + 1 + (r - (X:ℤ) - 1) % (M:ℤ)

theorem lift_dvd (M X : ℕ) (r : ℤ) : (M:ℤ) ∣ r - lift M X r := by
  have he : r - lift M X r =
      (r - (X:ℤ) - 1) - (r - (X:ℤ) - 1) % (M:ℤ) := by unfold lift; ring
  rw [he]
  exact Int.dvd_self_sub_emod

theorem lift_bounds (hM : 0 < M) (X : ℕ) (r : ℤ) :
    (X:ℤ) < lift M X r ∧ lift M X r ≤ (X:ℤ)+M := by
  have hm := Int.natCast_pos.mpr hM
  have h := Int.emod_nonneg (r - (X:ℤ) - 1) hm.ne'
  have h' := Int.emod_lt_of_pos (r - (X:ℤ) - 1) hm
  unfold lift
  omega

theorem lift_coprime (X : ℕ) (hu : u.natAbs.Coprime M) :
    (lift M X u).natAbs.Coprime M := by
  apply Nat.coprime_of_dvd'
  intro p _ hp hd
  have h1 := Int.natCast_dvd.mpr hp
  have h2 := dvd_trans (Int.ofNat_dvd.mpr hd) (lift_dvd M X u)
  have h3 : (p:ℤ) ∣ u := by simpa using dvd_add h2 h1
  have hh := Nat.dvd_gcd (Int.natCast_dvd.mp h3) hd
  rwa [Nat.coprime_iff_gcd_eq_one.mp hu] at hh

/-- With N the rounded length X/(10000 M), the narrow interval has
exactly N terms. The second window covers every allowed translate. -/
def standard (M X N : ℕ) (u v : ℤ) : Pair where
  r₁ := lift M X u
  r₂ := lift M X v
  I := Icc 0 ((N:ℤ)-1)
  J := Icc (-3000*(N:ℤ)) (3001*(N:ℤ)-1)
  H := Icc (-3000*(N:ℤ)) (3000*(N:ℤ))

private theorem band_of_window (hM : 0 < M) (hl : 10000*M*N ≤ X)
    (r : ℤ) {t : ℤ} (ht : t ∈ Icc (-3000*(N:ℤ)) (3001*(N:ℤ)-1)) :
    (X:ℤ) < 2*(lift M X r + (M:ℤ)*t) ∧ lift M X r + (M:ℤ)*t ≤ 2*(X:ℤ) := by
  have hs : 10000*((M:ℤ)*N) ≤ X := by rw [← mul_assoc]; exact_mod_cast hl
  have hc := lift_bounds hM X r
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht
  have h1 : -3000*((M:ℤ)*N) ≤ (M:ℤ)*t := by
    calc
      _ = (M:ℤ)*(-3000*(N:ℤ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht₁ (Int.natCast_nonneg M)
  have h2 : (M:ℤ)*t ≤ 3001*((M:ℤ)*N) - M := by
    calc
      _ ≤ (M:ℤ)*(3001*(N:ℤ)-1) := mul_le_mul_of_nonneg_left ht₂ (Int.natCast_nonneg M)
      _ = _ := by ring
  omega

theorem standard_frame (hM : 0 < M) (hN : 0 < N) (hk : 6002 ≤ k)
    (hl : 10000*M*N ≤ X) (hu : u.natAbs.Coprime M) (hv : v.natAbs.Coprime M) :
    (standard M X N u v).Frame M k N (fun z => (X:ℤ) < 2*z ∧ z ≤ 2*(X:ℤ)) := by
  refine ⟨?_,lift_coprime X hu,lift_coprime X hv,⟨_,_,rfl⟩,⟨_,_,rfl⟩,?_,?_,?_⟩
  · simp only [standard,Int.card_Icc]
    have hh := Nat.mul_le_mul_left N hk
    omega
  · intro t ht
    have h := mem_Icc.mp ht
    exact band_of_window hM hl u (mem_Icc.mpr (by omega))
  · intro t ht
    exact band_of_window hM hl v ht
  · intro t ht
    have h := mem_Icc.mp ht
    refine ⟨0,fun a ha => ?_⟩
    have := mem_range.mp ha
    simp only [standard,mem_Icc]
    omega

theorem standard_allowed (hM : 0 < M) (hN : 0 < N) (hu : X ≤ 20000*M*N)
    (hd : 8*Δ.natAbs ≤ X) (hdiv : (M:ℤ) ∣ Δ + u - v) :
    let T := standard M X N u v
    (M:ℤ) ∣ Δ + T.r₁ - T.r₂ ∧ T.offset M Δ ∈ T.H := by
  dsimp only [standard]
  have hd' : (M:ℤ) ∣ Δ + lift M X u - lift M X v := by
    have he : Δ + lift M X u - lift M X v =
        Δ + u - v - ((u - lift M X u) - (v - lift M X v)) := by ring
    rw [he]
    exact dvd_sub hdiv (dvd_sub (lift_dvd M X u) (lift_dvd M X v))
  refine ⟨hd',mem_Icc.mpr ?_⟩
  let t := (Δ + lift M X u - lift M X v) / (M:ℤ)
  change -3000*(N:ℤ) ≤ t ∧ t ≤ 3000*(N:ℤ)
  have hm := Int.natCast_pos.mpr hM
  have hmn : (M:ℤ) ≤ (M:ℤ)*N := by exact_mod_cast Nat.le_mul_of_pos_right M hN
  have hs : (X:ℤ) ≤ 20000*((M:ℤ)*N) := by rw [← mul_assoc]; exact_mod_cast hu
  have h₁ := lift_bounds hM X u
  have h₂ := lift_bounds hM X v
  have he : (M:ℤ)*t = Δ + lift M X u - lift M X v := by
    unfold t
    rw [mul_comm,Int.ediv_mul_cancel hd']
  constructor
  · apply le_of_mul_le_mul_left _ hm
    rw [show (M:ℤ)*(-3000*(N:ℤ)) = -3000*((M:ℤ)*N) by ring]
    omega
  · apply le_of_mul_le_mul_left _ hm
    rw [show (M:ℤ)*(3000*(N:ℤ)) = 3000*((M:ℤ)*N) by ring]
    omega

theorem standard_label (hM : 0 < M) (hl : 10000*M*N ≤ X)
    {p t : ℤ} (hp : p ∈ (standard M X N u v).labels M F t) :
    (X:ℤ) < p ∧ 10000 * (p-X) ≤ (X:ℤ) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (choice_labels hx).1
  have hb := lift_bounds hM X u
  have hs : 10000*((M:ℤ)*N) ≤ X := by rw [← mul_assoc]; exact_mod_cast hl
  have hx₁ := mul_nonneg (Int.natCast_nonneg M) h₁
  have hx₂ := mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg M)
  rw [mul_sub,mul_one] at hx₂
  dsimp only [standard]
  omega

end Pair

end
end GN06.EdgeCorrelation
