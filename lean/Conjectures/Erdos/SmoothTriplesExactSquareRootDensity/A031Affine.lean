import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A011Affine

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- AffineElliott.PublicData
/-! # Negligible reference excess for any finite query design using public information -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {X : ℕ → ℝ} {r : ℕ → ℕ → ℂ} {P H : ℕ} {τ : ℝ} {L : Type*}
  [Fintype L] [DecidableEq L]

theorem reference_expand (H : ℕ) (τ : ℝ) (A : ℕ → Finset ℕ)
    (B : ℕ → ℕ → Finset L) (a : ℕ → ℕ → ℂ) (S : ℕ → ℂ) :
    reference H τ A B a S = ∑ σ, inkWeight 0 (fun _ : L => 0) σ *
      (trial H S (fun i => capScore τ (signRow (A i) (B i) (a i) σ)) - 1) := by
  simp only [reference,mul_sub,mul_one,sum_sub_distrib,inkWeight_sum]

/-- A fixed number of cuts is enough. Only the active list and
its bounded coefficients need to respect the public partition. -/
theorem public_reference (hX : Tendsto X atTop atTop) (hr : ∀ l n, ‖r l n‖ ≤ 1)
    (hm : PrefixMoments X r) (hP : 0 < P) (hτ : 0 ≤ τ)
    (T M : ℕ) (D : ℕ → Finset ℕ) (hD : ∀ l, #(D l) ≤ M)
    (A : ℕ → ℕ → ℕ → Finset ℕ) (B : ℕ → ℕ → Finset L) (a : ℕ → ℕ → ℕ → ℕ → ℂ)
    (hfree : ∀ l x y, sameSlice P (D l) x y → ∀ i ∈ range H,
      A l x i = A l y i ∧ ∀ d ∈ A l x i, a l x i d = a l y i d) :
    negligible X (fun l => ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊),
      reference H τ (A l x) B (a l x) (fun i => r l (x+i))) := by
  let K := fun (σ : L → Fin 4) l x i => capScore τ (signRow (A l x i) (B i) (a l x i) σ)
  have hh (σ : L → Fin 4) (l x y : ℕ) (he : sameSlice P (D l) x y)
      (i : ℕ) (hi : i ∈ range H) : K σ l x i = K σ l y i := by
    obtain ⟨hA,ha⟩ := hfree l x y he i hi
    unfold K signRow
    refine congrArg _ (sum_congr hA (fun d hd => ?_))
    rw [ha d (by rwa [hA])]
  simp_rw [reference_expand,sum_comm (s:=Ioc 0 _),← mul_sum]
  refine negligible_sum hX _ (fun σ l => inkWeight 0 (fun _ : L => 0) σ *
    ∑ x ∈ Ioc 0 (T * ⌊X l⌋₊), (trial H (fun i => r l (x+i)) (K σ l x) - 1))
    (fun σ _ => ?_)
  exact negligible_mul _ (trial_average hX hr hm hP T M D hD (K σ)
    (fun _ _ _ _ => (capScore_norm hτ _).trans (by norm_num)) (hh σ)) hX

end
end ShiftAffine
end

-- AffineElliott.SmoothTest
/-! # Smoothing cutoff and the distance of a twisted mean -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {N q : ℕ} {f : ℕ → ℂ} {y U : ℝ}

/-- Completely multiplicative truncation that removes every prime above y. -/
def truncateAt (y : ℝ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if smooth y n = n then f n else 0

theorem complete_truncate (y : ℝ) (hf : CompleteDisk f) :
    CompleteDisk (truncateAt y f) := by
  refine ⟨by simp [truncateAt,smooth,hf.1],fun n hn => ?_,fun n m hn hm => ?_⟩
  · unfold truncateAt
    split
    · exact hf.2.1 n hn
    simp
  simp only [truncateAt,smooth_mul_eq_self hn hm,hf.2.2 n m hn hm]
  by_cases e : smooth y n = n <;> by_cases g : smooth y m = m <;> simp [e,g]

theorem sum_truncate (f w : ℕ → ℂ) (y : ℝ) (v : ℕ) :
    ∑ n ∈ Ioc 0 v, truncateAt y f n * w n =
    ∑ n ∈ (Ioc 0 v).filter (fun n => smooth y n = n), f n * w n := by
  simp only [truncateAt,sum_filter,ite_mul,zero_mul]

theorem truncate_distance (hf : CompleteDisk f) (hy : 1 ≤ y)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    distSq f (twist χ t) (min y N) ≤ distSq (truncateAt y f) (twist χ t) N := by
  have he : distSq f (twist χ t) (min y N) =
      distSq (truncateAt y f) (twist χ t) (min y N) := by
    refine sum_congr rfl fun p hp => ?_
    have e := (primes_mem (show 0 ≤ min y N from le_min (zero_le_one.trans hy) (by positivity))).mp hp
    simp only [truncateAt,smooth_of_le e.1.pos (le_min_iff.mp e.2).1,ite_true]
  rw [he]
  exact distance_mono (complete_truncate _ hf).disk _ _ (min_le_right _ _)

theorem band_distance (hf : CompleteDisk f) (χ : DirichletCharacter ℂ q)
    (t : ℝ) {z : ℝ} (h : z ≤ y) :
    distSq f (twist χ t) y ≤ distSq f (twist χ t) z +
    2 * ∑ p ∈ primes y \ primes z, 1/(p:ℝ) := by
  rw [add_comm,← sub_le_iff_le_add,distSq,distSq,← sum_sdiff_eq_sub (primes_mono h),mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (summand_budget hf.disk χ t
    (mem_filter.mp (mem_sdiff.mp hp).1).2).2 (by positivity)

/-- Extension from the selected smooth length costs only a logarithm of the
window ratio, even when y is much smaller than N. -/
theorem truncate_cost : ∃ C : ℝ, 0 ≤ C ∧ ∀ U y : ℝ, 2 ≤ U → 1 ≤ y → 2*U ≤ log y →
    ∀ v : ℕ, log y / U - 1 ≤ log v → ∀ f, CompleteDisk f →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s t : ℝ),
    distSq f (twist (χ.ringHomComp (starRingEnd ℂ)) (t-s)) y ≤
    distSq (fun n => truncateAt y f n * twist χ s n) (arch t) v +
      2 * log U + C := by
  obtain ⟨B,hB,h⟩ := band_mertens
  refine ⟨2*B+2,by positivity,?_⟩
  intro U y hU hy hs v hv f hf q χ s t
  rw [twist_dist]
  let ξ := χ.ringHomComp (starRingEnd ℂ)
  have hx := truncate_distance (N:=v) hf hy ξ (t-s)
  have hu : 0 < U := by linarith
  have hlog := log_nonneg (show 1 ≤ U by linarith)
  rcases le_total y (v:ℝ) with l|l
  · rw [min_eq_left l] at hx
    linarith
  rw [min_eq_right l] at hx
  have h₁ : log y ≤ U*(log v+1) := (div_le_iff₀' hu).mp (show log y / U ≤ log v + 1 by linarith)
  have h₂ : 1 ≤ log v := by nlinarith
  have h₃ : 2 ≤ (v:ℝ) := by
    by_contra! r
    have e : v ≤ 1 := by have : v < 2 := by exact_mod_cast r
                         omega
    interval_cases v <;> norm_num at h₂
  have h₄ := (abs_le.mp (h _ _ h₃ l)).2
  have h₅ := log_le_log (show 0 < log y by linarith) (show log y ≤ 2*U*log v by nlinarith)
  rw [log_mul (by positivity) (by linarith),log_mul (by norm_num) hu.ne'] at h₅
  have h₆ := band_distance hf ξ (t-s) l
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end
end ShiftAffine
end

-- AffineElliott.Cycle
/-! # Complete residue system averages and exact Chinese remainder splitting -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {q r n m : ℕ} {f g : ℕ → ℂ}

def cycle (q : ℕ) (f : ℕ → ℂ) : ℂ := (∑ n ∈ range q, f n)/q

theorem periodic_enlarge {E : Type*} {f : ℕ → E} (hf : Function.Periodic f q) (hd : q ∣ r) :
    Function.Periodic f r := by
  obtain ⟨d,rfl⟩ := hd
  simpa only [Nat.cast_id,mul_comm d] using hf.nat_mul d

theorem periodic_mod {E : Type*} {f : ℕ → E} (hf : Function.Periodic f q) (n : ℕ) :
    f (n % q) = f n := by
  have h := periodic_enlarge hf (dvd_mul_right q (n/q)) (n % q)
  rwa [Nat.mod_add_div,eq_comm] at h

theorem periodic_eq {E : Type*} {f : ℕ → E} (hf : Function.Periodic f q)
    (he : n ≡ m [MOD q]) : f n = f m := by
  rw [← periodic_mod hf n,← periodic_mod hf m,show n % q=m % q from he]

theorem periodic_shift_sum {E : Type*} [AddCommGroup E] {f : ℕ → E}
    (hf : Function.Periodic f q) (a : ℕ) :
    ∑ n ∈ range q, f (a+n) = ∑ n ∈ range q, f n := by
  have e := sum_range_add f a q
  rw [add_comm a q,sum_range_add] at e
  have h : ∑ n ∈ range a, f (q+n) = ∑ n ∈ range a, f n :=
    sum_congr rfl fun n _ => by rw [add_comm,hf n]
  rw [h,add_comm] at e
  exact (add_left_cancel e).symm

theorem cycle_shift (hf : Function.Periodic f q) (a : ℕ) :
    cycle q (fun n => f (a+n)) = cycle q f := by rw [cycle,cycle,periodic_shift_sum hf]

theorem periodic_blocks (hf : Function.Periodic f q) (d : ℕ) :
    ∑ n ∈ range (q*d), f n = (d:ℂ) * ∑ n ∈ range q, f n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,sum_range_add,ih,periodic_shift_sum hf,Nat.cast_succ,add_mul,one_mul]

theorem cycle_dvd (hf : Function.Periodic f q) (hr : 0 < r) (hd : q ∣ r) :
    cycle r f = cycle q f := by
  obtain ⟨d,rfl⟩ := hd
  have hq := Nat.pos_of_mul_pos_right hr
  have h₀ : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h₁ : (d:ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hr).ne'
  rw [cycle,cycle,periodic_blocks hf,Nat.cast_mul]
  field_simp

theorem cycle_Ico (hf : Function.Periodic f q) (hq : 0 < q) (a : ℕ) (hd : q ∣ r) :
    ∑ n ∈ Ico a (a+r), f n = (r:ℂ) * cycle q f := by
  obtain ⟨d,rfl⟩ := hd
  have h₀ : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
    periodic_shift_sum (periodic_enlarge hf (dvd_mul_right q d)),
    periodic_blocks hf,Nat.cast_mul,cycle]
  field_simp

theorem cycle_norm (hq : 0 < q) (hf : ∀ n, ‖f n‖ ≤ 1) : ‖cycle q f‖ ≤ 1 := by
  rw [cycle,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr hq),one_mul]
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun n _ => hf n)).trans_eq (by simp))

theorem sum_zmod [NeZero q] (f : ℕ → ℂ) :
    ∑ u : ZMod q, f u.val = ∑ n ∈ range q, f n := by
  refine sum_bij (fun u _ => u.val) (fun u _ => mem_range.mpr (ZMod.val_lt u))
    (fun _ _ _ _ h => ZMod.val_injective q h) ?_ (fun _ _ => rfl)
  exact fun n hn => ⟨n,mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hn)]⟩

theorem cycle_crt (hq : 0 < q) (hr : 0 < r) (h : q.Coprime r)
    (hf : Function.Periodic f q) (hg : Function.Periodic g r) :
    cycle (q*r) (fun n => f n * g n) = cycle q f * cycle r g := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ : NeZero r := ⟨hr.ne'⟩
  let e := ZMod.chineseRemainder h
  rw [cycle,cycle,cycle,Nat.cast_mul,div_mul_div_comm]
  congr 1
  rw [← sum_zmod,← sum_zmod f,← sum_zmod g]
  let F (v : ZMod q × ZMod r) := f v.1.val * g v.2.val
  calc
    _ = ∑ u : ZMod (q*r), F (e u) := by
      refine sum_congr rfl fun u _ => ?_
      have he : e u = ((u.val : ZMod q),(u.val : ZMod r)) := by
        have ee := map_natCast e u.val
        rw [ZMod.natCast_zmod_val] at ee
        exact ee
      simp only [he,F,ZMod.val_natCast,periodic_mod hf,periodic_mod hg]
    _ = ∑ v, F v := Equiv.sum_comp e.toEquiv F
    _ = _ := by rw [Fintype.sum_prod_type]; simp [F,sum_mul_sum]

end
end ShiftAffine
end

-- AffineElliott.RealWave
/-! # Logarithmic phases, cell integrals and short-period tests -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open MeasureTheory intervalIntegral

variable {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {X η : ℝ}

/-- Complex exponential of a real phase. -/
def wave (φ : ℝ → ℝ) (x : ℝ) := Complex.exp ((φ x : ℂ) * Complex.I)

theorem wave_norm (φ : ℝ → ℝ) (x : ℝ) : ‖wave φ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

def logPhase (a : Fin k → ℕ) (b : Fin k → ℤ) (t : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ i, t i * log ((a i:ℝ)*x + (b i:ℝ))

/-- Integral over the union of unit cells with left endpoints in I. -/
def cellIntegral (φ : ℝ → ℝ) (I : Finset ℕ) : ℂ :=
  ∑ n ∈ I, ∫ x in (n:ℝ)..(n+1:ℝ), wave φ x

theorem cell_bound (φ : ℝ → ℝ) (n : ℕ) :
    ‖∫ x in (n:ℝ)..(n+1:ℝ), wave φ x‖ ≤ 1 := by
  apply (norm_integral_le_of_norm_le_const (fun x _ => (wave_norm φ x).le)).trans
  simp

theorem cellIntegral_bound (φ : ℝ → ℝ) (I : Finset ℕ) : ‖cellIntegral φ I‖ ≤ I.card :=
  (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun n _ => cell_bound φ n)).trans_eq
    (by simp))

/-- A saving for a single real-phase sum against every short-period test.
The main term J is unnormalized. -/
def ShortTest (X η : ℝ) (v : ℕ → ℂ) (I : Finset ℕ) (J : ℂ) :=
  ∀ P : ℕ, 0 < P → (P:ℝ) ≤ X^η → ∀ u : ℕ → ℂ, Weight P u →
    ‖(∑ n ∈ I, u n * v n) - cycle P u * J‖ ≤ X / (X^η)^2

/-- Quantitative short-period estimate of Section 4. -/
def LogShort (a : Fin k → ℕ) (b : Fin k → ℤ) :=
  ∀ A : ℝ, 1 ≤ A → ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℝ in atTop,
    ∀ t : Fin k → ℝ, (∀ j, |t j| ≤ X^A) → ∀ I : Finset ℕ, InScale X I →
    ShortTest X η (fun n => wave (logPhase a b t) n) I (cellIntegral (logPhase a b t) I)

/-- Decay of the normalized integral away from the joint resonance region. -/
def LogDecay (a : Fin k → ℕ) (b : Fin k → ℤ) :=
  ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ X : ℝ in atTop,
    ∀ t : Fin k → ℝ, ∀ I : Finset ℕ, InScale X I →
    δ * X ≤ ‖cellIntegral (logPhase a b t) I‖ → Resonance (beta a b) t X R

end
end ShiftAffine
end

-- AffineElliott.Cells
/-! # Real cells of a dyadic interval and their overlaps under integral shifts -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {I J : Finset ℕ} {X x y t : ℝ} {n h : ℕ}

/-- Closed span of the cells with left endpoint in an integer interval. -/
def Cells (I : Finset ℕ) (x : ℝ) := ∃ n ∈ I, (n:ℝ) ≤ x ∧ x ≤ n+1

theorem InScale.card_le (hX : 1 ≤ X) (hI : InScale X I) : (I.card:ℝ) ≤ 2*X := by
  have hs : I ⊆ Ioc 0 ⌊2*X⌋₊ := by
    intro n hn
    exact mem_Ioc.mpr ⟨by exact_mod_cast hX.trans (hI.2 n hn).1,Nat.le_floor (hI.2 n hn).2⟩
  have he : I.card ≤ ⌊2*X⌋₊ := by simpa using card_le_card hs
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by linarith))

theorem cell_left (hn : n ∈ I) : Cells I n := ⟨n,hn,le_rfl,by simp⟩

theorem cell_right (hn : n ∈ I) : Cells I (n+1) := ⟨n,hn,by simp,le_rfl⟩

theorem Cells.mono (hx : Cells I x) (h : I ⊆ J) : Cells J x := by
  obtain ⟨n,hn,e⟩ := hx
  exact ⟨n,h hn,e⟩

theorem Cells.bounds (hx : Cells I x) (hi : InScale X I) (hX : 1 ≤ X) :
    X ≤ x ∧ x ≤ 3*X := by
  obtain ⟨n,hn,l,r⟩ := hx
  exact ⟨(hi.2 n hn).1.trans l,by linarith [(hi.2 n hn).2]⟩

theorem InScale.between (hi : InScale X I) {m n j : ℕ} (hm : m ∈ I) (hn : n ∈ I)
    (h : m ≤ j) (e : j ≤ n) : j ∈ I := hi.1.out hm hn ⟨h,e⟩

theorem InScale.cells_between (hi : InScale X I) (hx : Cells I x) (hy : Cells I y)
    (h : x ≤ t) (e : t ≤ y) : Cells I t := by
  obtain ⟨m,hm,l,_⟩ := hx
  obtain ⟨n,hn,l',r⟩ := hy
  by_cases ht : (n:ℝ) ≤ t
  · exact ⟨n,hn,ht,e.trans r⟩
  have h' := l.trans h
  have ht' := (Nat.cast_nonneg m).trans h'
  have hh : ⌊t⌋₊ ≤ n :=
    Nat.cast_le.mp ((Nat.floor_le ht').trans (le_of_not_ge ht))
  exact ⟨⌊t⌋₊,hi.between hm hn (Nat.le_floor h') hh,Nat.floor_le ht',(Nat.lt_floor_add_one _).le⟩

theorem InScale.endpoints (hi : InScale X I) (h : I.Nonempty) :
    ∃ m n : ℕ, m < n ∧ I = Ico m n := by
  let m := I.min' h
  let n := I.max' h
  have hm : m ∈ I := min'_mem _ _
  have hn : n ∈ I := max'_mem _ _
  refine ⟨m,n+1,Nat.lt_succ_of_le (le_max' _ _ hm),?_⟩
  ext j
  rw [mem_Ico]
  exact ⟨fun hj => ⟨min'_le _ _ hj,Nat.lt_succ_of_le (le_max' _ _ hj)⟩,
    fun hj => hi.between hm hn hj.1 (Nat.le_of_lt_succ hj.2)⟩

theorem InScale.restrict (hi : InScale X I) (hs : J ⊆ I)
    (h : ∀ m ∈ J, ∀ n ∈ J, ∀ j, m ≤ j → j ≤ n → j ∈ J) : InScale X J :=
  ⟨⟨fun _ hm _ hn _ hj => h _ hm _ hn _ hj.1 hj.2⟩,fun n hn => hi.2 n (hs hn)⟩

theorem InScale.before (hi : InScale X I) (n : ℕ) :
    InScale X (I.filter fun j => j < n) := by
  refine hi.restrict (filter_subset _ _) ?_
  intro i hi' j hj l hl hu
  exact mem_filter.mpr ⟨hi.between (mem_filter.mp hi').1 (mem_filter.mp hj).1 hl hu,
    hu.trans_lt (mem_filter.mp hj).2⟩

theorem InScale.after (hi : InScale X I) (n : ℕ) :
    InScale X (I.filter fun j => n ≤ j) := by
  refine hi.restrict (filter_subset _ _) ?_
  intro i hi' j hj l hl hu
  exact mem_filter.mpr ⟨hi.between (mem_filter.mp hi').1 (mem_filter.mp hj).1 hl hu,
    (mem_filter.mp hi').2.trans hl⟩

def overlap (I : Finset ℕ) (h : ℕ) := I.filter fun n => n+h ∈ I

theorem InScale.overlap (hi : InScale X I) (h : ℕ) :
    InScale X (ShiftAffine.overlap I h) := by
  refine hi.restrict (filter_subset _ _) ?_
  intro i hi' j hj l hl hu
  exact mem_filter.mpr ⟨hi.between (mem_filter.mp hi').1 (mem_filter.mp hj).1 hl hu,
    hi.between (mem_filter.mp hi').2 (mem_filter.mp hj).2
      (Nat.add_le_add_right hl _) (Nat.add_le_add_right hu _)⟩

theorem overlap_cells (hx : Cells (overlap I h) x) : Cells I x ∧ Cells I (x+h) := by
  obtain ⟨n,hn,l,r⟩ := hx
  obtain ⟨a,b⟩ := mem_filter.mp hn
  exact ⟨⟨n,a,l,r⟩,⟨n+h,b,by push_cast; linarith,by push_cast; linarith⟩⟩

end
end ShiftAffine
end

-- AffineElliott.Jets
/-! # Derivative bounds on intervals under finite differences -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


variable {I : Finset ℕ} {X x y L U V : ℝ} {d h : ℕ} {φ f g : ℝ → ℝ}

def Differentiates (I : Finset ℕ) (f g : ℝ → ℝ) :=
  ∀ x, Cells I x → HasDerivAt f (g x) x

def forward (φ : ℝ → ℝ) (h : ℕ) (x : ℝ) := φ (x+h) - φ x

theorem wave_forward (φ : ℝ → ℝ) (h : ℕ) (x : ℝ) :
    wave (forward φ h) x = wave φ (x+h) * conj (wave φ x) := by
  simp only [wave,forward,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem wave_diff (φ : ℝ → ℝ) (x y : ℝ) :
    ‖wave φ y - wave φ x‖ ≤ |φ y - φ x| := by
  have h : wave φ y - wave φ x = (Complex.exp (Complex.I * ↑(φ y - φ x)) - 1) * wave φ x := by
    rw [sub_mul,one_mul,wave,wave,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h,norm_mul,wave_norm,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem hasDerivAt_wave (hf : HasDerivAt φ (f x) x) :
    HasDerivAt (wave φ) (wave φ x * (↑(f x) * Complex.I)) x :=
  (hf.ofReal_comp.mul_const Complex.I).cexp

theorem Differentiates.forward (hf : Differentiates I φ f) (h : ℕ) :
    Differentiates (overlap I h) (forward φ h) (forward f h) := by
  intro x hx
  obtain ⟨h₀,h₁⟩ := overlap_cells hx
  exact ((hf _ h₁).comp_add_const x (h:ℝ)).sub (hf _ h₀)

theorem Differentiates.between (hf : Differentiates I φ f) (hi : InScale X I)
    (hx : Cells I x) (hy : Cells I y) (h : x ≤ y) :
    ∃ t, Cells I t ∧ φ y - φ x = f t * (y-x) := by
  rcases h.eq_or_lt with rfl|hh
  · exact ⟨_,hx,by simp⟩
  have hd (t) (ht : t ∈ Set.Icc x y) := hf _ (hi.cells_between hx hy ht.1 ht.2)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope φ f hh
    (fun t ht => (hd _ ht).continuousAt.continuousWithinAt)
    (fun t ht => hd _ ⟨ht.1.le,ht.2.le⟩)
  exact ⟨_,hi.cells_between hx hy ht.1.le ht.2.le,((eq_div_iff (sub_pos.mpr hh).ne').mp he).symm⟩

theorem Differentiates.wave_bound (hf : Differentiates I φ f) (hi : InScale X I)
    (hu : ∀ t, Cells I t → |f t| ≤ U) (hx : Cells I x) (hy : Cells I y) (h : x ≤ y) :
    ‖wave φ y - wave φ x‖ ≤ U*(y-x) := by
  obtain ⟨t,ht,he⟩ := hf.between hi hx hy h
  apply (wave_diff _ _ _).trans
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  exact mul_le_mul_of_nonneg_right (hu t ht) (sub_nonneg.mpr h)

/-- With d differences left to take, control derivatives d+1 and d+2. -/
def Jet (I : Finset ℕ) (φ : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | 0, L, U, V => ∃ f g, Differentiates I φ f ∧ Differentiates I f g ∧
      ∀ x, Cells I x → ContinuousAt g x ∧ L ≤ |f x| ∧ |f x| ≤ U ∧ |g x| ≤ V
  | d+1, L, U, V => ∃ f, Differentiates I φ f ∧ Jet I f d L U V

theorem Jet.difference (hi : InScale X I) (hφ : Jet I φ (d+1) L U V) (h : ℕ) :
    Jet (overlap I h) (forward φ h) d (L*h) (U*h) (V*h) := by
  induction d generalizing φ with
  | zero =>
    rw [Jet] at hφ
    obtain ⟨f,hf,hs⟩ := hφ
    rw [Jet] at hs ⊢
    obtain ⟨g,u,hg,hu,he⟩ := hs
    refine ⟨_,_,hf.forward h,hg.forward h,?_⟩
    intro x hx
    obtain ⟨l,r⟩ := overlap_cells hx
    have hl : x ≤ x+h := le_add_of_nonneg_right (Nat.cast_nonneg _)
    obtain ⟨t,ht,et⟩ := hg.between hi l r hl
    obtain ⟨s,hs,es⟩ := hu.between hi l r hl
    have hc := (hu.forward h x hx).continuousAt
    refine ⟨hc,?_⟩
    simp only [forward,et,es,add_sub_cancel_left,abs_mul,Nat.abs_cast]
    exact ⟨mul_le_mul_of_nonneg_right (he _ ht).2.1 (by positivity),
      mul_le_mul_of_nonneg_right (he _ ht).2.2.1 (by positivity),
      mul_le_mul_of_nonneg_right (he _ hs).2.2.2 (by positivity)⟩
  | succ d ih =>
    rw [Jet] at hφ ⊢
    obtain ⟨f,hf,hs⟩ := hφ
    exact ⟨_,hf.forward h,ih hs⟩

end
end ShiftAffine
end

-- AffineElliott.Nonstationary
/-! # A nonstationary integral estimate without monotone derivatives -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open MeasureTheory intervalIntegral
variable {I : Finset ℕ} {X L U V x : ℝ} {n : ℕ} {φ f g : ℝ → ℝ}

def slopeFactor (f : ℝ → ℝ) (x : ℝ) := (f x:ℂ)*Complex.I

def waveBoundary (φ f : ℝ → ℝ) (x : ℝ) := wave φ x / slopeFactor f x

def waveDrift (φ f g : ℝ → ℝ) (x : ℝ) := wave φ x * slopeFactor g x / (slopeFactor f x)^2

theorem slopeFactor_norm (f : ℝ → ℝ) (x : ℝ) : ‖slopeFactor f x‖ = |f x| := by
  simp [slopeFactor]

theorem boundary_norm (hl : 0 < L) (he : L ≤ |f x|) (φ : ℝ → ℝ) :
    ‖waveBoundary φ f x‖ ≤ 1/L := by
  rw [waveBoundary,norm_div,wave_norm,slopeFactor_norm]
  exact one_div_le_one_div_of_le hl he

theorem drift_norm (hl : 0 < L) (he : L ≤ |f x|) (hg : |g x| ≤ V) (φ : ℝ → ℝ) :
    ‖waveDrift φ f g x‖ ≤ V/L^2 := by
  rw [waveDrift,norm_div,norm_pow,norm_mul,wave_norm,one_mul,slopeFactor_norm,slopeFactor_norm]
  exact div_le_div₀ (le_trans (abs_nonneg _) hg) hg (by positivity) (by gcongr)

theorem waveBoundary_deriv (hf : HasDerivAt φ (f x) x) (hg : HasDerivAt f (g x) x)
    (h : 0 < |f x|) :
    HasDerivAt (waveBoundary φ f) (wave φ x - waveDrift φ f g x) x := by
  have hn : slopeFactor f x ≠ 0 := norm_pos_iff.mp ((slopeFactor_norm f x).symm ▸ h)
  have hd : HasDerivAt (slopeFactor f) (slopeFactor g x) x := hg.ofReal_comp.mul_const _
  have hw : HasDerivAt (wave φ) (wave φ x * slopeFactor f x) x := hasDerivAt_wave hf
  have he : wave φ x - waveDrift φ f g x =
      (wave φ x * slopeFactor f x * slopeFactor f x - wave φ x * slopeFactor g x) /
        (slopeFactor f x)^2 := by
    unfold waveDrift
    field_simp
  rw [he]
  exact hw.div hd hn

theorem waveDrift_continuous (hf : HasDerivAt φ (f x) x) (hg : HasDerivAt f (g x) x)
    (hc : ContinuousAt g x) (h : 0 < |f x|) : ContinuousAt (waveDrift φ f g) x := by
  have hn : slopeFactor f x ≠ 0 := norm_pos_iff.mp (by rwa [slopeFactor_norm])
  have hd : ContinuousAt (slopeFactor f) x := hg.ofReal_comp.continuousAt.mul continuousAt_const
  have he : ContinuousAt (slopeFactor g) x := hc.ofReal.mul continuousAt_const
  exact ((hasDerivAt_wave hf).continuousAt.mul he).div (hd.pow 2) (pow_ne_zero _ hn)

theorem cell_span (hn : n ∈ I) {x : ℝ} (h : x ∈ Set.uIcc (n:ℝ) (n+1)) : Cells I x := by
  rw [Set.uIcc_of_le (by simp)] at h
  exact ⟨n,hn,h⟩

theorem cell_nonstationary (hn : n ∈ I) (hl : 0 < L)
    (hf : Differentiates I φ f) (hg : Differentiates I f g)
    (he : ∀ x, Cells I x → ContinuousAt g x ∧ L ≤ |f x| ∧ |g x| ≤ V) :
    ‖(∫ x in (n:ℝ)..(n+1:ℝ), wave φ x) -
      (waveBoundary φ f (n+1:ℕ) - waveBoundary φ f n)‖ ≤ V/L^2 := by
  have hw : ContinuousOn (wave φ) (Set.uIcc (n:ℝ) (n+1)) :=
    fun x hx => (hasDerivAt_wave (hf x (cell_span hn hx))).continuousAt.continuousWithinAt
  have hd : ContinuousOn (waveDrift φ f g) (Set.uIcc (n:ℝ) (n+1)) := by
    intro x hx
    have h := cell_span hn hx
    exact (waveDrift_continuous (hf _ h) (hg _ h) (he _ h).1
      (hl.trans_le (he _ h).2.1)).continuousWithinAt
  have hs : ∀ x ∈ Set.uIcc (n:ℝ) (n+1),
      HasDerivAt (waveBoundary φ f) ((wave φ - waveDrift φ f g) x) x := by
    intro x hx
    have h := cell_span hn hx
    exact waveBoundary_deriv (hf _ h) (hg _ h) (hl.trans_le (he _ h).2.1)
  have ht := integral_eq_sub_of_hasDerivAt hs ((hw.sub hd).intervalIntegrable)
  simp only [Pi.sub_apply] at ht
  rw [integral_sub hw.intervalIntegrable hd.intervalIntegrable] at ht
  rw [Nat.cast_add,Nat.cast_one,← ht,sub_sub_cancel]
  have hb : ∀ x ∈ Set.uIoc (n:ℝ) (n+1), ‖waveDrift φ f g x‖ ≤ V/L^2 := by
    intro x hx
    have h := he _ (cell_span hn (Set.uIoc_subset_uIcc hx))
    exact drift_norm hl h.2.1 h.2.2 φ
  exact (norm_integral_le_of_norm_le_const hb).trans_eq (by simp)

theorem Jet.integral (hi : InScale X I) (hφ : Jet I φ 0 L U V) (hl : 0 < L) :
    ‖cellIntegral φ I‖ ≤ 2/L + I.card * (V/L^2) := by
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h,cellIntegral]; positivity
  rw [Jet] at hφ
  obtain ⟨f,g,hf,hg,he⟩ := hφ
  let A (n : ℕ) := waveBoundary φ f n
  have hs : ‖cellIntegral φ I - (∑ n ∈ I, (A (n+1) - A n))‖ ≤ I.card * (V/L^2) := by
    rw [cellIntegral,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    exact (sum_le_card_nsmul _ _ _ (fun _ hn => cell_nonstationary hn hl hf hg
      (fun x hx => ⟨(he x hx).1,(he x hx).2.1,(he x hx).2.2.2⟩))).trans_eq (by rw [nsmul_eq_mul])
  obtain ⟨a,b,hab,hI⟩ := hi.endpoints h
  have hl' : Cells I a := cell_left (by rw [hI]; exact mem_Ico.mpr ⟨le_rfl,hab⟩)
  have hr : Cells I b := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rw [Nat.cast_succ]
    exact cell_right (by rw [hI]; exact mem_Ico.mpr ⟨by omega,by omega⟩)
  apply (norm_le_norm_sub_add _ _).trans
  rw [add_comm]
  refine add_le_add ?_ hs
  rw [hI,sum_Ico_sub A hab.le]
  exact (norm_sub_le _ _).trans
    ((add_le_add (boundary_norm hl (he _ hr).2.1 φ) (boundary_norm hl (he _ hl').2.1 φ)).trans_eq
      (by ring))

end
end ShiftAffine
end

-- AffineElliott.PeriodicWave
/-! # A uniform comparison of short-period sums with cell integrals -/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ShiftAffine
noncomputable section


open MeasureTheory intervalIntegral
variable {I : Finset ℕ} {X L U V : ℝ} {n P : ℕ} {φ f : ℝ → ℝ} {w : ℕ → ℂ}

def discrepancy (P : ℕ) (w : ℕ → ℂ) (n : ℕ) := ∑ i ∈ range n, (w i - cycle P w)

theorem discrepancy_next (P : ℕ) (w : ℕ → ℂ) (n : ℕ) :
    discrepancy P w (n+1) = discrepancy P w n + (w n - cycle P w) :=
  sum_range_succ _ _

theorem discrepancy_period (hP : 0 < P) (hw : Weight P w) :
    Function.Periodic (discrepancy P w) P := by
  intro n
  have e : (P:ℂ) * cycle P w = ∑ n ∈ range P, w n :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hP.ne')
  rw [discrepancy,sum_range_add,sum_sub_distrib (s:=range P),periodic_shift_sum hw.1,
    sum_const,card_range,nsmul_eq_mul,e,sub_self,add_zero]
  rfl

theorem discrepancy_bound (hP : 0 < P) (hw : Weight P w) (n : ℕ) :
    ‖discrepancy P w n‖ ≤ 2*P := by
  rw [← periodic_mod (discrepancy_period hP hw) n,discrepancy]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ 2 (fun i _ => (norm_sub_le _ _).trans
    ((add_le_add (hw.2 _) (cycle_norm hP hw.2)).trans_eq (by norm_num)))).trans
  rw [card_range,nsmul_eq_mul,mul_comm]
  gcongr
  exact (Nat.mod_lt n hP).le

theorem telescopic_bound (hi : InScale X I) {A : ℕ → ℂ}
    (ha : ∀ n, ‖A n‖ ≤ U) (hu : 0 ≤ U) :
    ‖∑ n ∈ I, (A (n+1) - A n)‖ ≤ 2*U := by
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h]; positivity
  obtain ⟨m,n,h,e⟩ := hi.endpoints h
  rw [e,sum_Ico_sub A h.le,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ha _) (ha _))

theorem periodic_discrete (hi : InScale X I) (hP : 0 < P) (hw : Weight P w)
    (hf : Differentiates I φ f) (hu : ∀ t, Cells I t → |f t| ≤ U) :
    ‖(∑ n ∈ I, w n * wave φ n) - cycle P w * ∑ n ∈ I, wave φ n‖ ≤
      4*P + I.card * (2*P*U) := by
  let A := fun n : ℕ => discrepancy P w n * wave φ n
  have ha (n) : ‖A n‖ ≤ 2*P := by
    unfold A
    rw [norm_mul,wave_norm,mul_one]
    exact discrepancy_bound hP hw _
  let B := fun n : ℕ => discrepancy P w (n+1) * (wave φ n - wave φ (n+1:ℕ))
  have hb (n) (hn : n ∈ I) : ‖B n‖ ≤ 2*P*U := by
    unfold B
    rw [norm_mul,norm_sub_rev,Nat.cast_succ]
    have he := hf.wave_bound hi hu (cell_left hn) (cell_right hn) (by simp)
    simp only [add_sub_cancel_left,mul_one] at he
    exact mul_le_mul (discrepancy_bound hP hw _) he (norm_nonneg _) (by positivity)
  have e : (∑ n ∈ I, w n * wave φ n) - cycle P w * (∑ n ∈ I, wave φ n) =
      (∑ n ∈ I, (A (n+1) - A n)) + ∑ n ∈ I, B n := by
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold A B
    rw [discrepancy_next]
    ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add
    ((telescopic_bound hi ha (by positivity)).trans_eq (by ring))
    ((norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ hb).trans_eq (by rw [nsmul_eq_mul]))))

theorem cell_approx (hi : InScale X I) (hn : n ∈ I) (hf : Differentiates I φ f)
    (hu : ∀ t, Cells I t → |f t| ≤ U) :
    ‖wave φ n - ∫ t in (n:ℝ)..(n+1:ℝ), wave φ t‖ ≤ U := by
  have hw : ContinuousOn (wave φ) (Set.uIcc (n:ℝ) (n+1)) :=
    fun x hx => (hasDerivAt_wave (hf x (cell_span hn hx))).continuousAt.continuousWithinAt
  have he : (∫ _ in (n:ℝ)..(n+1:ℝ), wave φ n) = wave φ n := by simp
  rw [← he,← integral_sub intervalIntegrable_const hw.intervalIntegrable]
  have h : ∀ t ∈ Set.uIoc (n:ℝ) (n+1), ‖wave φ n - wave φ t‖ ≤ U := by
    rw [Set.uIoc_of_le (by simp)]
    intro t ht
    rw [norm_sub_rev]
    apply (hf.wave_bound hi hu (cell_left hn) ⟨n,hn,ht.1.le,ht.2⟩ ht.1.le).trans
    exact mul_le_of_le_one_right ((abs_nonneg _).trans (hu _ (cell_left hn))) (by linarith [ht.2])
  exact (norm_integral_le_of_norm_le_const h).trans_eq (by simp)

theorem periodic_approx (hi : InScale X I) (hP : 0 < P) (hw : Weight P w)
    (hf : Differentiates I φ f) (hu : ∀ t, Cells I t → |f t| ≤ U) :
    ‖(∑ n ∈ I, w n * wave φ n) - cycle P w * cellIntegral φ I‖ ≤
      4*P + I.card * ((2*P+1)*U) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (cycle P w * ∑ n ∈ I, wave φ n) _).trans
  rw [← mul_sub,norm_mul,cellIntegral,← sum_sub_distrib]
  apply (add_le_add (periodic_discrete hi hP hw hf hu) (mul_le_of_le_one_left
    (norm_nonneg _) (cycle_norm hP hw.2))).trans
  exact (add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _
    (fun _ hn => cell_approx hi hn hf hu)))).trans_eq (by rw [nsmul_eq_mul]; ring)

theorem Jet.sum (hi : InScale X I) (hφ : Jet I φ 0 L U V) (hl : 0 < L)
    (hP : 0 < P) (hw : Weight P w) :
    ‖∑ n ∈ I, w n * wave φ n‖ ≤
      4*P + I.card * ((2*P+1)*U) + (2/L + I.card * (V/L^2)) := by
  have h := hφ.integral hi hl
  rw [Jet] at hφ
  obtain ⟨f,g,hf,_,he⟩ := hφ
  apply (norm_le_norm_sub_add _ (cycle P w * cellIntegral φ I)).trans
  rw [norm_mul]
  exact add_le_add (periodic_approx hi hP hw hf (fun t ht => (he t ht).2.2.1))
    ((mul_le_of_le_one_left (norm_nonneg _) (cycle_norm hP hw.2)).trans h)

end
end ShiftAffine
end
