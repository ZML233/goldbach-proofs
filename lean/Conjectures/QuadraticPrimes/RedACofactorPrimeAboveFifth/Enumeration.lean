import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.MomentBounds

/- An enumeration of admissible logarithmic profiles and its completeness proof. -/

noncomputable section
open scoped BigOperators Classical
open Finset Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

namespace Conjectures.QuadraticPrimes.MarkedCofactor

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid
namespace Screen

def excess (n : ℕ) (P l b : ℤ) (R : ℕ → Plane) (t : ℕ → ℤ) (i k : ℕ) :=
  max 0 (along n P l b P P R i k - project n P l b P P t k)

def clear (n : ℕ) (P l b c e : ℤ) (R : ℕ → Plane) (t : ℕ → ℤ) (L : List ℕ) :=
  ∀ k ≤ n+1, gate n P l b R k + project n P l b c e t k +
    (L.map fun i => excess n P l b R t i k).sum ≤ 0

lemma excess_ge {n : ℕ} {P l b : ℤ} {R : ℕ → Plane} {t : ℕ → ℤ} {i : ℕ}
    {x y z a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : (l:ℝ)*x+b*y=P*z)
    (hxy : x+y=1) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    ((P:ℝ)^(n+1) * rate n R i z - (P:ℝ)^(n+1) * (∑ r ∈ range (n+1), (t r:ℝ)*z^r))*a ≤
      homogeneous (n+1) (excess n P l b R t i) x y := by
  have h0 : (P:ℝ)*x+P*y=P*(1:ℝ) := by rw [←mul_add,hxy]
  have hh (f : ℕ → ℤ) : homogeneous (n+1) (project n P l b P P f) x y =
      (P:ℝ)^(n+1) * (∑ r ∈ range (n+1), (f r:ℝ)*z^r) := by
    rw [homogeneous_project _ _ _ _ _ _ _ _ _ _ _ hz h0 hxy,mul_one]
  unfold rate
  rw [← hh, ← hh,homogeneous,homogeneous,←sum_sub_distrib,sum_mul]
  refine sum_le_sum fun k _ => ?_
  let D := along n P l b P P R i k - project n P l b P P t k
  have hD : (D:ℝ)*a ≤ ↑(max 0 D) := by
    rw [Int.cast_max,Int.cast_zero]
    rcases le_total (D:ℝ) 0 with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg h ha.1).trans (le_max_left ..)
    · exact (mul_le_of_le_one_right h ha.2).trans (le_max_right ..)
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD
    (pow_nonneg hx (n+1-k))) (pow_nonneg hy k)
  unfold D along at h
  rw [Int.cast_sub] at h
  unfold excess along
  convert h using 1
  ring

theorem clear_sound {n : ℕ} {P l b c e : ℤ} {R : ℕ → Plane} {t : ℕ → ℤ}
    {x y z : ℝ} {u : UnitLen} {X : ℕ} {A : Parts}
    (hP : 0 < P) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : (l:ℝ)*x+b*y=P*z)
    (ha : (c:ℝ)*x+e*y=P*(∑ q ∈ A, fraction u X q)) (hxy : x+y=1)
    (hg : clear n P l b c e R t (profileKey u X A)) :
    priceAt n R u X A z ≤ -1 := by
  let f := fun q => label u (score X q)
  have h0 : (P:ℝ)*x+P*y=P*(1:ℝ) := by rw [←mul_add,hxy]
  unfold clear profileKey at hg
  simp_rw [key_map] at hg
  have h := homogeneous_nonpos hx hy hg
  change homogeneous (n+1) (fun k => gate n P l b R k + project n P l b c e t k +
    ∑ q ∈ A, excess n P l b R t (f q) k) x y ≤ 0 at h
  rw [homogeneous_add, homogeneous_add,
    homogeneous_sum _ _ (fun q => excess n P l b R t (f q)),
    homogeneous_project _ _ _ _ _ _ _ _ _ _ _ hz ha hxy] at h
  have hG : homogeneous (n+1) (gate n P l b R) x y =
      (P:ℝ)^(n+1)*(intercept n R z + 1) := by
    unfold gate
    rw [homogeneous_add,homogeneous_project _ _ _ _ _ _ _ _ _ _ _ hz h0 hxy,
      homogeneous_coeff (Nat.zero_le n) _ _ _ _ _ _ _ _ _ hz h0 hxy]
    unfold intercept
    ring
  rw [hG] at h
  have hE := sum_le_sum (s := A) fun q _ => excess_ge (R := R) (t := t) (n := n)
    (i := f q) hx hy hz hxy (fraction_range u X q)
  simp only [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum] at hE
  have hPr : 0 < (P:ℝ) := by exact_mod_cast hP
  apply le_of_mul_le_mul_left _ (pow_pos hPr (n+1))
  unfold priceAt
  unfold f at h hE
  linarith only [h,hE]

end Screen
end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid
namespace Screen

def block (w : ℤ) (n : ℕ) (v : ℕ → ℤ) := ∑ k ∈ range (n+1), v k * w^k

lemma block_cons (w : ℤ) (n : ℕ) (v : ℕ → ℤ) :
    block w (n+1) v = v 0 + w * block w n (fun i => v (i+1)) := by
  unfold block
  rw [sum_range_succ' _ (n+1),pow_zero,mul_one,add_comm,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

lemma block_add (w : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    block w n (fun k => f k + g k) = block w n f + block w n g := by
  simp only [block,add_mul,sum_add_distrib]

lemma block_sub (w : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    block w n (fun k => f k - g k) = block w n f - block w n g := by
  simp only [block,sub_mul,sum_sub_distrib]

lemma block_list (w : ℤ) (n : ℕ) (L : List ℕ) (f : ℕ → ℕ → ℤ) :
    block w n (fun k => (L.map fun i => f i k).sum) = (L.map fun i => block w n (f i)).sum := by
  induction L with
  | nil => simp [block]
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,block_add,ih]

lemma block_comb (w l b : ℤ) (n : ℕ) (v : ℕ → ℤ) (hv : v (n+1) = 0) :
    block w (n+1) (comb l b v) = (l+b*w)*block w n v := by
  unfold block
  rw [add_mul,mul_sum,mul_sum]
  have hp : (∑ k ∈ range (n+1), l*(v k*w^k)) = ∑ k ∈ range (n+2), l * v k * w^k := by
    rw [sum_range_succ _ (n+1),hv,mul_zero,zero_mul,add_zero]
    exact sum_congr rfl fun k _ => (mul_assoc ..).symm
  rw [hp,sum_range_succ' _ (n+1),sum_range_succ' (fun k => l * v k * w^k) (n+1)]
  simp only [comb,add_mul,sum_add_distrib,pow_succ]
  have h : (∑ k ∈ range (n+1), b*v k * (w^k*w)) =
      ∑ k ∈ range (n+1), b*w*(v k*w^k) := sum_congr rfl fun k _ => by ring
  rw [h,add_right_comm]

lemma block_run (w l b : ℤ) {m : ℕ} {v : ℕ → ℤ} (h : ∀ k > m, v k = 0)
    (r : ℕ) :
    block w (m+r) (runComb l b r v) = (l + b*w)^r * block w m v := by
  induction r with
  | zero => simp [runComb]
  | succ r ih =>
    rw [runComb,Nat.add_succ,block_comb _ _ _ _ _ (runComb_zero _ _ h r _ (by omega)),ih,pow_succ]
    ring

lemma block_coeff (w : ℤ) {n r : ℕ} (hr : r ≤ n) (P l b c e : ℤ) :
    block w (n+1) (coeff n r P l b c e) =
    (c+e*w)*((P+P*w)^(n-r)*(l+b*w)^r) := by
  have h : ∀ k > r, runComb l b r initCoeff k = 0 := by
    simpa only [zero_add] using runComb_zero l b init_zero r
  have hz : runComb P P (n-r) (runComb l b r initCoeff) (n+1) = 0 :=
    runComb_zero P P h (n-r) _ (by omega)
  have he := block_run w P P h (n-r)
  rw [Nat.add_sub_of_le hr] at he
  have hb := block_run w l b init_zero r
  rw [zero_add] at hb
  rw [coeff,block_comb _ _ _ _ _ hz,he,hb, show block w 0 initCoeff = 1 by simp [block,initCoeff],mul_one]

def point (n : ℕ) (w P l b : ℤ) (f : ℕ → ℤ) :=
  ((List.range (n+1)).map fun r => f r * ((P+P*w)^(n-r)*(l+b*w)^r)).sum

lemma block_project (w : ℤ) (n : ℕ) (P l b c e : ℤ) (f : ℕ → ℤ) :
    block w (n+1) (project n P l b c e f) = (c+e*w) * point n w P l b f := by
  unfold block project point
  simp only [map_sum_eq,sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hh := block_coeff w (Nat.lt_succ_iff.mp (mem_range.mp hr)) P l b c e
  unfold block at hh
  rw [← mul_assoc, mul_comm (c+e*w), mul_assoc, ← hh,mul_sum]
  exact sum_congr rfl fun k _ => mul_assoc ..

end Screen
end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid
namespace Screen

lemma comb_bound {v : ℕ → ℤ} {l b K M : ℤ} (hl : |l| + |b| ≤ K)
    (hm : 0 ≤ M) (hv : ∀ i, |v i| ≤ M) (i : ℕ) : |comb l b v i| ≤ K*M := by
  cases i with
  | zero =>
    rw [comb,abs_mul]
    exact mul_le_mul ((le_add_of_nonneg_right (abs_nonneg _)).trans hl) (hv 0)
      (abs_nonneg _) ((abs_nonneg _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hl))
  | succ i =>
    rw [comb]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hv _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hv _) (abs_nonneg _))).trans
        ((add_mul ..).symm.le.trans (mul_le_mul_of_nonneg_right hl hm))

lemma run_bound {v : ℕ → ℤ} {l b K M : ℤ} (hl : |l| + |b| ≤ K)
    (hm : 0 ≤ M) (hv : ∀ i, |v i| ≤ M) (r i : ℕ) :
    |runComb l b r v i| ≤ K^r*M := by
  induction r generalizing i with
  | zero => simpa [runComb] using hv i
  | succ r ih =>
    have hk : 0 ≤ K := le_trans (by positivity) hl
    rw [runComb,pow_succ',mul_assoc]
    exact comb_bound hl (by positivity) ih i

structure Scope (P l b c e K : ℤ) : Prop where
  atP : |P| + |P| ≤ K
  atBox : |l| + |b| ≤ K
  atWeight : |c| + |e| ≤ K

variable {P l b c e K A : ℤ} {n : ℕ}

lemma Scope.nonneg (h : Scope P l b c e K) : 0 ≤ K := le_trans (by positivity) h.atP

lemma Scope.same (h : Scope P l b c e K) : Scope P l b P P K :=
  ⟨h.atP,h.atBox,h.atP⟩

theorem coeff_bound (h : Scope P l b c e K) {r : ℕ} (hr : r ≤ n) (i : ℕ) :
    |coeff n r P l b c e i| ≤ K^(n+1) := by
  have hK := h.nonneg
  have hz : ∀ i, |initCoeff i| ≤ 1 := fun i => by simp only [initCoeff]; split <;> decide
  rw [coeff,pow_succ']
  refine comb_bound h.atWeight (by positivity) ?_ i
  intro a
  have hr' := run_bound h.atBox (by decide) hz r
  have hn := run_bound h.atP (by positivity) hr' (n-r) a
  rwa [mul_one,←pow_add,Nat.sub_add_cancel hr] at hn

theorem project_bound (h : Scope P l b c e K) (ha : 0 ≤ A)
    {f : ℕ → ℤ} (hf : ∀ r ≤ n, |f r| ≤ A) (i : ℕ) :
    |project n P l b c e f i| ≤ (n+1:ℤ)*A*K^(n+1) := by
  have hK := h.nonneg
  rw [project,map_sum_eq]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _r ∈ range (n+1), A * K^(n+1) := by
      refine sum_le_sum fun r hr => ?_
      have h' := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [abs_mul]
      exact mul_le_mul (hf r h') (coeff_bound h h' i) (abs_nonneg _) ha
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

end Screen
end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Screen

def safe (H : ℤ) (n : ℕ) (v : ℕ → ℤ) := ∀ k ≤ n, |v k| < H

def positive (H : ℤ) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | k+1, x =>
      let a := x+H
      max 0 (Int.emod a (2*H) - H) + 2*H * positive H k (a / (2*H))

def passes (H : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | k+1, x =>
      let a := x+H
      decide (Int.emod a (2*H) ≤ H) && passes H k (a / (2*H))

lemma safe_head {H : ℤ} {n : ℕ} {v : ℕ → ℤ} (h : safe H n v) :
    Int.emod (block (2*H) n v + H) (2*H) = v 0 + H := by
  have h0 := abs_lt.mp (h 0 (Nat.zero_le _))
  have hc : Int.emod (v 0 + H) (2*H) = v 0 + H :=
    Int.emod_eq_of_lt (by omega) (by omega)
  cases n with
  | zero => simpa [block] using hc
  | succ n =>
    rw [block_cons, add_right_comm]
    exact (Int.add_mul_emod_self_left _ (2*H) _).trans hc

lemma safe_tail {H : ℤ} {n : ℕ} {v : ℕ → ℤ} (h : safe H (n+1) v) :
    (block (2*H) (n+1) v + H) / (2*H) = block (2*H) n (fun i => v (i+1)) := by
  have h0 := abs_lt.mp (h 0 (Nat.zero_le _))
  rw [block_cons,add_right_comm,Int.add_mul_ediv_left _ _ (by omega : (2:ℤ)*H ≠ 0),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

lemma safe_next {H : ℤ} {n : ℕ} {v : ℕ → ℤ} (h : safe H (n+1) v) :
    safe H n (fun i => v (i+1)) :=
  fun _ hi => h _ (Nat.succ_le_succ hi)

lemma positive_eq {H : ℤ} {n : ℕ} {v : ℕ → ℤ} (h : safe H n v) :
    positive H (n+1) (block (2*H) n v) =
    block (2*H) n (fun k => max 0 (v k)) := by
  induction n generalizing v with
  | zero =>
    simp only [positive,safe_head h,mul_zero,add_zero]
    simp [block]
  | succ n ih =>
    rw [positive]
    rw [safe_head h, safe_tail h, add_sub_cancel_right, ih (safe_next h),block_cons]

lemma passes_eq {H : ℤ} {n : ℕ} {v : ℕ → ℤ} (h : safe H n v) :
    passes H (n+1) (block (2*H) n v) ↔ ∀ k ≤ n, v k ≤ 0 := by
  induction n generalizing v with
  | zero =>
    simp only [passes,safe_head h,Bool.and_true,decide_eq_true_eq,Nat.le_zero,forall_eq]
    omega
  | succ n ih =>
    rw [passes]
    rw [safe_head h, safe_tail h, Bool.and_eq_true, decide_eq_true_eq, ih (safe_next h)]
    constructor
    · rintro ⟨h0,ht⟩ (_|k) hk
      · omega
      exact ht k (by omega)
    intro ht
    exact ⟨by have := ht 0 (by omega); omega,fun k hk => ht _ (by omega)⟩

end Screen
end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid
namespace Screen

structure Small (n : ℕ) (A : ℤ) (R : ℕ → Plane) (t : ℕ → ℤ) (L : List ℕ) : Prop where
  base : ∀ r ≤ n, |(R r).base| ≤ A
  price : ∀ r ≤ n, |t r| ≤ A
  slopes : ∀ i ∈ L, ∀ r ≤ n, |(R r).slope i| ≤ A

def spreadCost (n : ℕ) (K A : ℤ) : ℤ := (n+1:ℤ)*A*K^(n+1)

def diff (n : ℕ) (P l b : ℤ) (R : ℕ → Plane) (t : ℕ → ℤ) (i k : ℕ) :=
  along n P l b P P R i k - project n P l b P P t k

def checkAt (n : ℕ) (P l b c e : ℤ) (R : ℕ → Plane) (t : ℕ → ℤ) (L : List ℕ) (k : ℕ) :=
  gate n P l b R k + project n P l b c e t k + (L.map fun i => excess n P l b R t i k).sum

variable {n : ℕ} {K A H P l b c e : ℤ} {L : List ℕ} {R : ℕ → Plane} {t : ℕ → ℤ}

lemma diff_bound (h : Scope P l b c e K) (ha : 0 ≤ A) (hf : Small n A R t L)
    {i : ℕ} (hi : i ∈ L) (k : ℕ) :
    |diff n P l b R t i k| ≤ 2*spreadCost n K A := by
  rw [diff,along,two_mul]
  exact (abs_sub ..).trans (add_le_add (project_bound h.same ha (hf.slopes i hi) k)
    (project_bound h.same ha hf.price k))

lemma list_bound (B : ℤ) (g : ℕ → ℤ) (hg : ∀ i ∈ L, |g i| ≤ B) :
    |(L.map g).sum| ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((L.length:ℤ)*B) B]
    exact (abs_add_le ..).trans (add_le_add (hg i (by simp))
      (ih fun j hj => hg j (List.mem_cons_of_mem i hj)))

lemma check_bound (h : Scope P l b c e K) (ha : 0 ≤ A) (hf : Small n A R t L) (k : ℕ) :
    |checkAt n P l b c e R t L k| ≤
      ((L.length:ℤ)+1)*(2*spreadCost n K A)+K^(n+1) := by
  have hk := h.nonneg
  have h₁ := project_bound h.same ha hf.base k
  have h₂ := coeff_bound h.same (Nat.zero_le n) k
  have h₃ := project_bound h ha hf.price k
  have h₄ := list_bound (L := L) (2*spreadCost n K A) (fun i => excess n P l b R t i k)
    (fun i hi => by
      have hd := diff_bound h ha hf hi k
      change |max 0 (diff n P l b R t i k)| ≤ _
      rw [abs_of_nonneg (le_max_left ..)]
      exact le_trans (max_le (abs_nonneg _) (le_abs_self _)) hd)
  unfold checkAt gate
  refine (abs_add_le ..).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add h₁ h₂)) h₃)) h₄).trans ?_)
  unfold spreadCost
  exact le_of_eq (by ring)

def value (n : ℕ) (H P l b c e : ℤ) (R : ℕ → Plane) (t : ℕ → ℤ) (L : List ℕ) :=
  let w := 2*H
  let y := P+P*w
  let v := point n w P l b t
  let g := point n w P l b (fun r => (R r).base)
  let z := fun i => point n w P l b (fun r => (R r).slope i)
  y*g + y*y^n + (c+e*w)*v +
     (L.map fun i => positive H (n+2) (y*(z i-v))).sum

lemma block_check (h : Scope P l b c e K) (ha : 0 ≤ A) (hf : Small n A R t L)
    (hh : 2*spreadCost n K A < H) :
    block (2*H) (n+1) (checkAt n P l b c e R t L) = value n H P l b c e R t L := by
  have he : ∀ i ∈ L, block (2*H) (n+1) (excess n P l b R t i) =
      positive H (n+2) ((P+P*(2*H))*
        (point n (2*H) P l b (fun r => (R r).slope i) - point n (2*H) P l b t)) := by
    intro i hi
    have hd : safe H (n+1) (diff n P l b R t i) :=
      fun k _ => (diff_bound h ha hf hi k).trans_lt hh
    have hp := positive_eq hd
    unfold diff along at hp
    rw [block_sub,block_project,block_project,← mul_sub] at hp
    exact hp.symm
  unfold checkAt gate value
  dsimp only
  rw [block_add,block_add,block_add,block_project,block_project,
    block_coeff _ (Nat.zero_le n),Nat.sub_zero,pow_zero,mul_one,
    block_list _ _ _ (excess n P l b R t)]
  congr 2
  exact List.map_congr_left fun i hi => he i hi

theorem clear_of_passes (h : Scope P l b c e K) (ha : 0 ≤ A) (hf : Small n A R t L)
    (hh : ((L.length:ℤ)+1)*(2*spreadCost n K A)+K^(n+1) < H)
    (hp : passes H (n+2) (value n H P l b c e R t L)) :
    clear n P l b c e R t L := by
  have hK := h.nonneg
  have hh' : 2*spreadCost n K A < H :=
    lt_of_le_of_lt ((le_mul_of_one_le_left (by unfold spreadCost; positivity)
      (show (1:ℤ) ≤ L.length+1 by omega)).trans (le_add_of_nonneg_right (by positivity))) hh
  rw [←block_check h ha hf hh'] at hp
  exact (passes_eq (v := checkAt n P l b c e R t L)
    (n := n+1) (H := H) (fun k _ => (check_bound h ha hf k).trans_lt hh)).mp hp

end Screen
end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid
namespace Screen

def depth (L : List ℕ) (J Q : ℕ) : ℕ := Q - J*L.sum

def slab (n j J Q : ℕ) (R : ℕ → Plane) (L : List ℕ) (a b : ℕ) :=
  ∀ (u : UnitLen) (X : ℕ) (A : Parts), profileKey u X A = L →
    ∀ z : ℝ, 0 ≤ z → L.sum + (∑ q ∈ A, fraction u X q) + j*z = Q/(J:ℝ) →
    (a:ℝ) ≤ J*j*z → (J:ℝ)*j*z ≤ b → priceAt n R u X A z ≤ -1

theorem slab_sufficient {n j J Q a b : ℕ} {R : ℕ → Plane} {L : List ℕ} {t : ℕ → ℤ}
    (hj : 0 < j) (hJ : 0 < J) (h : b ≤ depth L J Q)
    (hc : clear n ((J:ℤ)*j) a b ((↑(depth L J Q-a):ℤ)*j) ((↑(depth L J Q-b):ℤ)*j) R t L) :
    slab n j J Q R L a b := by
  intro u X A hL z hz he ha hb
  subst L
  set m := ∑ q ∈ A, fraction u X q
  set p := profileKey u X A
  have hm : 0 ≤ m := sum_nonneg fun q _ => (fraction_range ..).1
  have hjr : (0:ℝ) < j := by exact_mod_cast hj
  have hJr : (0:ℝ) < J := by exact_mod_cast hJ
  rw [eq_div_iff hJr.ne'] at he
  have hu : J * p.sum ≤ Q := by
    have hb' : (J:ℝ) * p.sum ≤ Q := by
      nlinarith only [he, mul_nonneg hJr.le hm, mul_nonneg hJr.le (mul_nonneg hjr.le hz)]
    exact_mod_cast hb'
  have hd : (depth p J Q:ℝ) = J * (m + (j:ℝ)*z) := by
    rw [depth,Nat.cast_sub hu,Nat.cast_mul]
    linarith only [he]
  have hle : a ≤ b := by exact_mod_cast ha.trans hb
  obtain ⟨i,hi,x,y,hx,hy,hxy,hz'⟩ := tile_point (by decide : 0 < 1) ha hb
  have hi' : i = 0 := by omega
  subst i
  simp only [Nat.cast_one, Nat.cast_zero,zero_mul,one_mul,zero_add,add_zero, add_sub_cancel] at hz'
  refine clear_sound (by positivity) hx hy ?_ ?_ hxy hc
  · push_cast
    linarith only [hz']
  · push_cast [Nat.cast_sub (hle.trans h), Nat.cast_sub h]
    change ((depth p J Q:ℝ)-a)*j*x + ((depth p J Q:ℝ)-b)*j*y=(J:ℝ)*j*m
    linear_combination (j:ℝ) * (depth p J Q:ℝ) * hxy + (j:ℝ)*hd - (j:ℝ)*hz'

theorem slab_join {n j J Q a b c : ℕ} {R : ℕ → Plane} {L : List ℕ}
    (h : slab n j J Q R L a b) (h' : slab n j J Q R L b c) : slab n j J Q R L a c := by
  intro u X A hl z hz he ha hc
  rcases le_total ((J:ℝ)*j*z) b with ht|ht
  · exact h u X A hl z hz he ha ht
  exact h' u X A hl z hz he ht hc

theorem slab_strict {n j J Q : ℕ} {R : ℕ → Plane} {L : List ℕ}
    (hJ : 0 < J)
    (h : slab n j J Q R L (depth L J Q - J*L.length) (depth L J Q)) :
    Strict n j (Q/(J:ℝ)) L R := by
  intro u X A hL z hz he
  apply h u X A hL z hz he
  all_goals
    have hJr : (0:ℝ) < J := by exact_mod_cast hJ
    rw [eq_div_iff hJr.ne'] at he
    have hm : 0 ≤ ∑ q ∈ A, fraction u X q := sum_nonneg fun q _ => (fraction_range ..).1
    have ht : J * L.sum ≤ Q := by
      have hb : (J:ℝ) * L.sum ≤ Q := by
        nlinarith only [he, mul_nonneg hJr.le hm,
          mul_nonneg hJr.le (mul_nonneg (Nat.cast_nonneg j) hz)]
      exact_mod_cast hb
  · by_cases hle : J*L.length ≤ depth L J Q
    · have hlen : L.length = A.card := hL ▸ key_length (fun q => label u (score X q)) A
      have hs : (∑ q ∈ A, fraction u X q) ≤ (L.length:ℝ) := by
        rw [hlen]
        simpa using sum_le_sum (s := A) fun q _ => (fraction_range u X q).2
      rw [Nat.cast_sub hle,depth,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_mul]
      linarith only [he,mul_le_mul_of_nonneg_left hs hJr.le]
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle),Nat.cast_zero]
    positivity
  · rw [depth,Nat.cast_sub ht,Nat.cast_mul]
    linarith only [he,mul_nonneg hJr.le hm]

end Screen
end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid
namespace Screen

inductive Book where
  | leaf
  | node (a : ℤ) (g : ℕ → Book)

namespace Book

def entry : List ℕ → Book → ℤ
  | _,.leaf => 0
  | [],.node a _ => a
  | i::L,.node _ g => entry L (g i)

def weight : List ℕ → Book → ℤ
  | _,.leaf => 0
  | [],.node a _ => a
  | i::L,.node a g => weight L (.node a g) + weight L (g i)

lemma zero (L : List ℕ) : foldSubs L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [foldSubs,ih,zero_add]

lemma weight_eq (L : List ℕ) (t : Book) :
    weight L t = foldSubs L (fun p => entry p t) := by
  induction L generalizing t with
  | nil => cases t <;> rfl
  | cons i L ih =>
    cases t with
    | leaf =>
      simp only [weight,entry,zero]
    | node a g =>
      rw [weight,ih,ih,foldSubs]
      simp only [entry]

def sound (D : Support) (d : ℕ) : ℕ → List ℕ → Book → Bool
  | _,_,.leaf => true
  | 0,P,.node a _ => decide (a=0 ∨ P ∈ D)
  | m+1,P,.node a g => decide (a=0 ∨ P ∈ D) &&
      (List.range (d+1)).all (fun i => sound D d m (P ++ [i]) (g i))

lemma absent {D : Support} {d m : ℕ} {P L : List ℕ} {t : Book}
    (hs : sound D d m P t) (hL : L.length ≤ m)
    (hd : ∀ i ∈ L, i ≤ d) (ho : P ++ L ∉ D) : entry L t = 0 := by
  induction m generalizing P L t with
  | zero =>
    have he : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    rw [List.append_nil] at ho
    cases t with
    | leaf => rfl
    | node a g => exact (of_decide_eq_true hs).resolve_right ho
  | succ m ih =>
    cases t with
    | leaf => simp [entry]
    | node a g =>
      rw [sound,Bool.and_eq_true,decide_eq_true_eq] at hs
      cases L with
      | nil =>
        rw [List.append_nil] at ho
        exact hs.1.resolve_right ho
      | cons i L =>
        apply ih (P := P ++ [i]) (t := g i)
        · exact List.all_eq_true.mp hs.2 i (List.mem_range.mpr (Nat.lt_succ_of_le (hd i (by simp))))
        · simpa using hL
        · exact fun j hj => hd j (List.mem_cons_of_mem _ hj)
        · simpa using ho

lemma weight_valid {D : Support} {d m : ℕ} {L : List ℕ} {t : Book} {f : List ℕ → ℤ}
    (hs : sound D d m [] t) (hL : L.length ≤ m) (hd : ∀ i ∈ L, i ≤ d)
    (ht : ∀ p ∈ D, entry p t = f p) (hf : ∀ p ∉ D, f p = 0) :
    weight L t = foldSubs L f := by
  have congruence (U : List ℕ) (g h : List ℕ → ℤ) (he : ∀ V, V.Sublist U → g V = h V) :
      foldSubs U g = foldSubs U h := by
    induction U generalizing g h with
    | nil => exact he [] .slnil
    | cons k U ih =>
      rw [foldSubs,foldSubs]
      exact congrArg₂ (· + ·) (ih _ _ fun V hv => he V (.cons k hv))
        (ih _ _ fun V hv => he _ (.cons_cons k hv))
  rw [weight_eq]
  refine congruence _ _ _ fun p hp => ?_
  by_cases h : p ∈ D
  · exact ht p h
  rw [hf p h]
  exact absent hs (hp.length_le.trans hL) (fun i hi => hd i (hp.subset hi)) (by simpa using h)

end Book
end Screen
end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid
namespace Screen

def pad (H : ℤ) (n : ℕ) :=
  H * (((2*H)^(n+1)-1)/(2*H-1))

def digit (H : ℤ) (k : ℕ) (a : ℤ) := Int.emod (a/(2*H)^k) (2*H) - H

lemma pad_eq {H : ℤ} (_h : 0 < H) (n : ℕ) :
    pad H n = block (2*H) n (fun _ => H) := by
  unfold pad block
  have he := geom_sum_mul ((2:ℤ)*H) (n+1)
  rw [←he, Int.mul_ediv_cancel _ (show (2:ℤ)*H-1 ≠ 0 by omega),mul_sum]

lemma digit_eq {H : ℤ} {n : ℕ} {v : ℕ → ℤ} (h : safe H n v)
    {k : ℕ} (hk : k ≤ n) : digit H k (block (2*H) n v + pad H n) = v k := by
  have hp : 0 < H := (abs_nonneg _).trans_lt (h 0 (Nat.zero_le _))
  induction k generalizing v n with
  | zero =>
    rw [digit,pow_zero,Int.ediv_one,pad_eq hp,←block_add]
    cases n with
    | zero =>
      have hc := abs_lt.mp (h 0 le_rfl)
      rw [show block (2*H) 0 (fun k => v k + H) = v 0 + H by simp [block]]
      change (v 0+H) % (2*H) - H = v 0
      rw [Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]
    | succ n =>
      rw [block_cons]
      have hc := abs_lt.mp (h 0 (Nat.zero_le _))
      change (v 0+H+2*H*_ ) % (2*H) - H = _
      rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have he := ih (safe_next h) (Nat.le_of_succ_le_succ hk)
      rw [digit,pow_succ',←Int.ediv_ediv_of_nonneg (by positivity),
        pad_eq hp,block_cons,block_cons]
      have hh : (v 0 + 2*H*block (2*H) n (fun i => v (i+1)) +
          (H + 2*H*block (2*H) n (fun _ => H)))/(2*H) =
          block (2*H) n (fun i => v (i+1)) + pad H n := by
        rw [pad_eq hp,add_add_add_comm,←mul_add,
          Int.add_mul_ediv_left _ _ (show 2*H ≠ 0 by omega)]
        have hc := abs_lt.mp (h 0 (Nat.zero_le _))
        rw [Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
      rw [hh]
      exact he

def address (n r i : ℕ) := r + (n+1)*i

def lastSlot (n d : ℕ) := address n n d

def partPrice (L : List ℕ) (R : ℕ → Plane) (r i : ℕ) : ℤ :=
  if i=0 then (R r).base else (L.count i:ℤ) * (R r).slope i

def item (n : ℕ) (L : List ℕ) (R : ℕ → Plane) (k : ℕ) :=
  partPrice L R (Nat.mod k (n+1)) (k/(n+1))

def encode (n d : ℕ) (H : ℤ) (L : List ℕ) (R : ℕ → Plane) :=
  block (2*H) (lastSlot n d) (item n L R)

lemma item_address {n r : ℕ} (hr : r ≤ n) (L : List ℕ) (R : ℕ → Plane) (i : ℕ) :
    item n L R (address n r i) = partPrice L R r i := by
  have h : r < n+1 := Nat.lt_succ_of_le hr
  unfold item address
  change partPrice L R ((r + (n+1)*i) % (n+1)) _ = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,zero_add]

lemma read_price {H : ℤ} {n d r i : ℕ} {L : List ℕ} {R : ℕ → Plane}
    (h : safe H (lastSlot n d) (item n L R)) (hr : r ≤ n) (hi : i ≤ d) :
    digit H (address n r i) (encode n d H L R + pad H (lastSlot n d)) = partPrice L R r i := by
  have hp : address n r i ≤ lastSlot n d :=
    Nat.add_le_add hr (Nat.mul_le_mul_left (n+1) hi)
  exact (digit_eq h hp).trans (item_address hr L R i)

end Screen
end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid
namespace Screen

lemma count_price (f : ℕ → ℕ) (A : Parts) (i : ℕ) (x : ℝ) :
    ((key f A).count i:ℝ) * x = ∑ p ∈ A, if f p = i then x else 0 := by
  have h (L : List ℕ) : (L.count i:ℝ)*x = (L.map fun k => if k=i then x else 0).sum := by
    induction L with
    | nil => simp
    | cons k L ih =>
      by_cases he : k=i
      · subst k
        simp only [List.count_cons_self,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
          List.map_cons,List.sum_cons,ite_true,ih]
        ring
      simp [he,ih]
  exact (h _).trans (key_map ..)

lemma fold_count (f : ℕ → ℕ) (A : Parts) (P : Bank) (i : ℕ) :
    foldSubs (key f A) (fun T => (T.count i:ℤ) * (P T).slope i) =
      ((key f A).count i:ℤ) * (combine P (key f A)).slope i := by
  apply Int.cast_injective (α := ℝ)
  rw [fold_identity]
  simp only [Int.cast_mul,Int.cast_natCast,count_price]
  rw [sum_subsets_point A (fun T p => if f p = i then ((P (key f T)).slope i:ℝ) else 0)]
  refine sum_congr rfl fun p hp => ?_
  by_cases he : f p = i
  · subst i
    simp only [ite_true,combine_slope P f A hp]
  simp [he]

theorem fold_item (n : ℕ) (f : ℕ → ℕ) (A : Parts) (P : ℕ → Bank) (k : ℕ) :
    foldSubs (key f A) (fun T => item n T (fun r => P r T) k) =
      item n (key f A) (fun r => combine (P r) (key f A)) k := by
  unfold item partPrice
  by_cases h : k/(n+1) = 0
  · simp only [ite_eq_left h]
    rfl
  simp only [ite_eq_right h]
  exact fold_count ..

lemma fold_block (w : ℤ) (m : ℕ) (L : List ℕ) (f : List ℕ → ℕ → ℤ) :
    foldSubs L (fun p => block w m (f p)) =
      block w m (fun k => foldSubs L (fun p => f p k)) := by
  induction L generalizing f with
  | nil => rfl
  | cons i L ih =>
    rw [foldSubs, ih, ih (fun p => f (i::p))]
    simp only [foldSubs,block_add]

theorem fold_encode (n d : ℕ) (H : ℤ) (f : ℕ → ℕ) (A : Parts) (P : ℕ → Bank) :
    foldSubs (key f A) (fun T => encode n d H T (fun r => P r T)) =
      encode n d H (key f A) (fun r => combine (P r) (key f A)) := by
  unfold encode
  rw [fold_block _ _ _ (fun T => item n T (fun r => P r T))]
  simp_rw [fold_item]

lemma encode_outside {D : Support} (n d : ℕ) (H : ℤ) {P : ℕ → Bank}
    {T : List ℕ} (h : T ∉ D) :
    encode n d H T (fun r => limited D (P r) T) = 0 := by
  simp [encode,block,item,partPrice,limited,h,blank]

end Screen
end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid
namespace Screen

structure Capped (n d : ℕ) (A : ℤ) (D : Support) (P : ℕ → Bank) : Prop where
  base : ∀ T ∈ D, ∀ r ≤ n, |(P r T).base| ≤ A
  slope : ∀ T ∈ D, ∀ r ≤ n, ∀ i ≤ d, |(P r T).slope i| ≤ A

lemma fold_bound (L : List ℕ) (A : ℤ) (v : List ℕ → ℤ) (h : ∀ T, |v T| ≤ A) :
    |foldSubs L v| ≤ 2^L.length*A := by
  induction L generalizing v with
  | nil => simpa [foldSubs] using h []
  | cons i L ih =>
    rw [foldSubs,List.length_cons,pow_succ',mul_assoc,two_mul]
    exact (abs_add_le ..).trans (add_le_add (ih v h) (ih _ fun T => h (i::T)))

variable {D : Support} {P : ℕ → Bank} {n d m : ℕ} {H A : ℤ} {L : List ℕ}

lemma Capped.bound (h : Capped n d A D P) (ha : 0 ≤ A) (hl : L.length ≤ m) :
    Capped n d (2^m*A) [L] (fun r M => combined D P M r) := by
  have hp {a : ℕ} (hn : a ≤ m) : (2:ℤ)^a*A ≤ 2^m*A :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) hn) ha
  constructor
  · intro T ht r hr
    rw [List.mem_singleton] at ht
    subst T
    refine (fold_bound L A _ ?_).trans (hp hl)
    intro U
    rw [limited]
    split
    · exact h.base _ ‹_› r hr
    simpa [blank] using ha
  intro T ht r hr i hi
  rw [List.mem_singleton] at ht
  subst T
  have hv : (L.erase i).length ≤ m := (List.erase_sublist ..).length_le.trans hl
  refine (fold_bound (L.erase i) A _ ?_).trans (hp hv)
  intro U
  rw [limited]
  split
  · exact h.slope _ ‹_› r hr i hi
  simpa [blank] using ha

lemma safe_item {R : ℕ → Plane} (ha : 0 ≤ A) (hl : L.length ≤ m)
    (hb : ∀ r ≤ n, |(R r).base| ≤ A) (hs : ∀ r ≤ n, ∀ i ≤ d, |(R r).slope i| ≤ A)
    (hh : ((m:ℤ)+1)*A < H) : safe H (lastSlot n d) (item n L R) := by
  intro k hk
  have hir : k/(n+1) ≤ d := by
    rw [Nat.le_iff_lt_add_one,Nat.div_lt_iff_lt_mul (by omega)]
    unfold lastSlot address at hk
    rw [add_mul,one_mul,mul_comm d]
    omega
  have hkr : Nat.mod k (n+1) ≤ n := Nat.lt_succ_iff.mp (Nat.mod_lt k (by omega))
  unfold item partPrice
  apply lt_of_le_of_lt _ hh
  split
  · exact (hb _ hkr).trans (le_mul_of_one_le_left ha (by omega))
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  refine mul_le_mul ?_ (hs _ hkr _ hir) (abs_nonneg _) (by omega)
  have hv : L.count (k/(n+1)) ≤ m := (List.count_le_length ..).trans hl
  omega

end Screen
end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid
namespace Screen

structure Ready (n d m : ℕ) (H A : ℤ) (D : Support) (P : ℕ → Bank) (t : Book) : Prop where
  bound : Capped n d A D P
  nonneg : 0 ≤ A
  bits : ((m:ℤ)+1)*(2^m*A) < H
  layout : Book.sound D d m [] t
  price : ∀ U ∈ D, Book.entry U t = encode n d H U (fun r => P r U)

def unpack (n d : ℕ) (H : ℤ) (t : Book) (L : List ℕ) (r : ℕ) : Plane :=
  let a := Book.weight L t + pad H (lastSlot n d)
  ⟨digit H (address n r 0) a,fun i => digit H (address n r i) a / (L.count i:ℤ)⟩

structure Within (n : ℕ) (L : List ℕ) (R R' : ℕ → Plane) : Prop where
  base : ∀ r ≤ n, (R r).base = (R' r).base
  slope : ∀ i ∈ L, ∀ r ≤ n, (R r).slope i = (R' r).slope i

variable {D : Support} {P : ℕ → Bank} {t : Book} {n d m : ℕ} {H A : ℤ} {L : List ℕ}

lemma Ready.code (h : Ready n d m H A D P t) (hl : L.length ≤ m)
    (hd : ∀ i ∈ L, i ≤ d) {f : ℕ → ℕ} {U : Parts} (he : key f U = L) :
    Book.weight L t = encode n d H L (combined D P L) := by
  have hg : ∀ T ∈ D, Book.entry T t = encode n d H T (fun r => limited D (P r) T) := by
    intro T hT
    simp only [h.price T hT,limited,ite_eq_left hT]
  rw [Book.weight_valid h.layout hl hd hg (fun _ ht => encode_outside n d H ht)]
  subst L
  exact fold_encode n d H f U (fun r => limited D (P r))

lemma Ready.unpack_eq (h : Ready n d m H A D P t) (hl : L.length ≤ m)
    (hd : ∀ i ∈ L, i ≤ d) (hj : ∀ i ∈ L, 0 < i)
    {f : ℕ → ℕ} {U : Parts} (he : key f U = L) :
    Within n L (unpack n d H t L) (combined D P L) := by
  have hb := h.bound.bound h.nonneg hl
  have hsafe : safe H (lastSlot n d) (item n L (combined D P L)) :=
    safe_item (mul_nonneg (by positivity) h.nonneg) hl (hb.base L (by simp)) (hb.slope L (by simp)) h.bits
  have heq := h.code hl hd he
  constructor
  · intro r hr
    simp only [unpack,heq,read_price hsafe hr (Nat.zero_le d),partPrice,ite_true]
  intro i hi r hr
  have hc : L.count i ≠ 0 := (List.count_pos_iff.mpr hi).ne'
  have hc' : (L.count i:ℤ) ≠ 0 := by exact_mod_cast hc
  simp only [unpack,heq,read_price hsafe hr (hd i hi),partPrice,ite_eq_right (hj i hi).ne',
    Int.mul_ediv_cancel_left _ hc']

lemma Within.price {R R' : ℕ → Plane} (h : Within n L R R') {u : UnitLen} {X : ℕ} {U : Parts}
    (he : profileKey u X U = L) (z : ℝ) :
    priceAt n R u X U z = priceAt n R' u X U z := by
  unfold priceAt intercept rate
  congr 1
  · refine sum_congr rfl fun r hr => ?_
    rw [h.base r (Nat.lt_succ_iff.mp (mem_range.mp hr))]
  refine sum_congr rfl fun p hp => ?_
  congr 1
  have hi : label u (score X p) ∈ L := by
    rw [←he,profileKey]
    exact (key_mem _ _ _).mpr ⟨p,hp,rfl⟩
  refine sum_congr rfl fun r hr => ?_
  rw [h.slope _ hi r (Nat.lt_succ_iff.mp (mem_range.mp hr))]

end Screen
end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid
namespace Screen

def focus (R : ℕ → Plane) (L : List ℕ) (i : ℕ) (r : ℕ) :=
  if i ∈ L then (R r).slope i else 0

def run (n j J Q : ℕ) (H : ℤ) (R : ℕ → Plane) (L : List ℕ) (a b i : ℕ) :=
  passes H (n+2) (value n H ((J:ℤ)*j) a b
    ((↑(depth L J Q-a):ℤ)*j) ((↑(depth L J Q-b):ℤ)*j) R (focus R L i) L)

def sheet (n j J Q : ℕ) (H : ℤ) (R : ℕ → Plane) (L : List ℕ) :
    ℕ → List (ℕ × ℕ) → Bool
  | a,[] => decide (a = depth L J Q)
  | a,(b,i)::p => decide (a ≤ b ∧ b ≤ depth L J Q) &&
      run n j J Q H R L a b i && (if p.isEmpty then decide (b = depth L J Q) else
        sheet n j J Q H R L b p)

def speed (n j J Q : ℕ) (H : ℤ) (R : ℕ → Plane) (L : List ℕ) (p : List (ℕ × ℕ)) :=
  !p.isEmpty && sheet n j J Q H R L (depth L J Q - J*L.length) p

def digits (n m j Q : ℕ) (A : ℤ) :=
  let K := 2*(Q:ℤ)*j
  ((m:ℤ)+1)*(2*spreadCost n K A) + K^(n+1)

variable {n m j J Q : ℕ} {H A : ℤ} {L : List ℕ} {R : ℕ → Plane}

lemma room {a b : ℕ} (hj : 0 < j) (hJ : J ≤ Q) (h : a ≤ b) (hb : b ≤ depth L J Q) :
    Scope ((J:ℤ)*j) a b ((↑(depth L J Q-a):ℤ)*j) ((↑(depth L J Q-b):ℤ)*j) (2*(Q:ℤ)*j) := by
  have hd : depth L J Q ≤ Q := Nat.sub_le _ _
  have hp : (J:ℤ) ≤ Q := by exact_mod_cast hJ
  have hq : (depth L J Q:ℤ) ≤ Q := by exact_mod_cast hd
  have ha' : ((depth L J Q-a:ℕ):ℤ) ≤ Q := by omega
  have hb' : ((depth L J Q-b:ℕ):ℤ) ≤ Q := by omega
  have hj' : (1:ℤ) ≤ j := by omega
  constructor
  · rw [abs_of_nonneg (by positivity)]
    nlinarith
  · rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    have hu : (a:ℤ)+b ≤ 2*Q := by omega
    nlinarith
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  nlinarith

theorem sheet_sound (hj : 0 < j) (hJ : 0 < J) (hJQ : J ≤ Q)
    (ha : 0 ≤ A) (hf : ∀ i, Small n A R (focus R L i) L)
    (hb : digits n m j Q A < H) (hm : L.length ≤ m)
    {a : ℕ} {p : List (ℕ × ℕ)} (hp : p ≠ []) (ht : sheet n j J Q H R L a p) :
    slab n j J Q R L a (depth L J Q) := by
  have hs : 0 ≤ 2*spreadCost n (2*(Q:ℤ)*j) A := by unfold spreadCost; positivity
  have hmag : digits n L.length j Q A < H := lt_of_le_of_lt
    (add_le_add_left (mul_le_mul_of_nonneg_right (by omega : (L.length:ℤ)+1 ≤ (m:ℤ)+1) hs) _) hb
  induction p generalizing a with
  | nil => contradiction
  | cons w p ih =>
    obtain ⟨b,i⟩ := w
    rw [sheet,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨hab,hb'⟩,hv⟩,hr⟩ := ht
    have h₁ := slab_sufficient hj hJ hb'
      (clear_of_passes (room hj hJQ hab hb') ha (hf i) hmag hv)
    cases p with
    | nil =>
      simp only [List.isEmpty_nil,ite_true,decide_eq_true_eq] at hr
      rw [hr] at h₁
      exact h₁
    | cons x xs =>
      apply slab_join h₁
      exact ih (by simp) (by simpa using hr)

theorem speed_sound (hj : 0 < j) (hJ : 0 < J) (hJQ : J ≤ Q)
    (ha : 0 ≤ A) (hf : ∀ i, Small n A R (focus R L i) L)
    (hb : digits n m j Q A < H) (hm : L.length ≤ m)
    {p : List (ℕ × ℕ)} (ht : speed n j J Q H R L p) :
    Strict n j (Q/(J:ℝ)) L R := by
  rw [speed,Bool.and_eq_true] at ht
  exact slab_strict hJ (sheet_sound hj hJ hJQ ha hf hb hm (by
    intro h; subst p; exact Bool.false_ne_true ht.1) ht.2)

end Screen
end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid
namespace Screen

abbrev Plan := List (ℕ × ℕ)

def fits (n d m j J Q s : ℕ) (H V : ℤ) (t : Book) (L : List ℕ) (p : Plan) :=
  let R := unpack n d H t L
  decide (L.length ≤ m) && (L.all fun i => decide (0 < i ∧ i ≤ d)) &&
  (if p.isEmpty then faces n j J s Q L R else speed n j J Q V R L p)

def inspectAll (n d m j J Q s : ℕ) (H V : ℤ) (t : Book) (A : List (List ℕ × Plan)) :=
  A.all fun p => fits n d m j J Q s H V t p.1 p.2

def allClear (n j J Q : ℕ) (D : Support) (P : ℕ → Bank) (L : Support) : Prop :=
  ∀ M ∈ L, Strict n j (Q/(J:ℝ)) M (combined D P M)

variable {D : Support} {P : ℕ → Bank} {t : Book} {n d m j J Q s : ℕ} {H V A : ℤ}

structure Frame (n d m j J Q s : ℕ) (H V A : ℤ) (D : Support) (P : ℕ → Bank) (t : Book) : Prop
    extends Ready n d m H A D P t where
  grainPos : 0 < j
  gridPos : 0 < J
  intervals : 0 < s
  length : J ≤ Q
  boundDigits : digits n m j Q (2^m*A) < V

theorem fits_sound (h : Frame n d m j J Q s H V A D P t)
    {L : List ℕ} {p : Plan} (ht : fits n d m j J Q s H V t L p) :
    Strict n j (Q/(J:ℝ)) L (combined D P L) := by
  intro u X U he z hz ha
  let R := unpack n d H t L
  rw [fits] at ht
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hm,hL⟩,hb⟩ := ht
  have hi (i : ℕ) (hi : i ∈ L) : 0 < i ∧ i ≤ d := of_decide_eq_true (List.all_eq_true.mp hL i hi)
  have hw : Within n L R (combined D P L) :=
    h.toReady.unpack_eq hm (fun i hg => (hi i hg).2) (fun i hg => (hi i hg).1)
      (f := fun q => label u (score X q)) he
  rw [←hw.price he]
  suffices Strict n j (Q/(J:ℝ)) L R from this u X U he z hz ha
  split at hb
  · exact faces_sound h.grainPos h.gridPos h.intervals hb
  have cap := h.bound.bound h.nonneg hm
  have hA : 0 ≤ 2^m*A := mul_nonneg (by positivity) h.nonneg
  refine speed_sound h.grainPos h.gridPos h.length hA ?_ h.boundDigits hm hb
  intro i
  constructor
  · intro r hr
    rw [hw.base r hr]
    exact cap.base L (by simp) r hr
  · intro r hr
    rw [focus]
    split
    · rw [hw.slope _ ‹_› r hr]
      exact cap.slope L (by simp) r hr _ (hi _ ‹_›).2
    simpa using hA
  intro i hi' r hr
  rw [hw.slope _ hi' r hr]
  exact cap.slope L (by simp) r hr _ (hi _ hi').2

theorem inspect_sound (h : Frame n d m j J Q s H V A D P t)
    {B : List (List ℕ × Plan)} (ht : inspectAll n d m j J Q s H V t B) :
    allClear n j J Q D P (B.map Prod.fst) := by
  intro L hL
  obtain ⟨⟨M,p⟩,hm,rfl⟩ := List.mem_map.mp hL
  exact fits_sound h (List.all_eq_true.mp ht (M,p) hm)

theorem allClear_append {B C : Support}
    (hb : allClear n j J Q D P B) (hc : allClear n j J Q D P C) :
    allClear n j J Q D P (B++C) := by
  intro L hL
  exact (List.mem_append.mp hL).elim (hb L) (hc L)

end Screen
end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
