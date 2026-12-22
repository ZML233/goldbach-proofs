import Mathlib
import Main
import Conjectures.Goldbach.AlpogeWangPrimeBoxGrhSingleMellinMainTerm
import Conjectures.Goldbach.AlpogeWangShortSideProductSeparator

/- We use AlpogeWangPrimeBoxGrhSingleMellinMainTerm with the approved
GRH module on dyadic intervals, then sum by parts. Removing a prime
factor at its first occurrence preserves the weight in that slot.
AlpogeWangShortSideProductSeparator imposes the product bound at the end. -/

section
noncomputable section
namespace MT
open Finset Real
open scoped Classical
def E (t x : ℝ) := Complex.exp (((-t * Real.log x : ℝ) : ℂ) * Complex.I)
def G (N : ℕ) (t : ℝ) := Real.log ((N : ℝ) * (3 + |t|))
def B (N v : ℕ) (l u : ℝ) (S : Finset ℕ) := (Finset.Icc 2 N).filter (fun p : ℕ =>
  Nat.Prime p ∧ p.Coprime v ∧ p ∉ S ∧ l ≤ (p : ℝ) ∧ (p : ℝ) ≤ u)
def W (N j p : ℕ) := ((Real.log p / Real.log N) ^ (1+j) : ℝ)
def z {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) :=
  χ (p : ZMod q) * E t p / (Real.sqrt p : ℂ)
def m {k : ℕ} (p : Fin k → ℕ) := ∏ i, p i
def wf {k : ℕ} (w : Fin k → ℕ → ℝ) (p : Fin k → ℕ) := ∏ i, w i (p i)
end MT
end
end

section
noncomputable section
namespace MT
open Finset Real
open scoped Classical

lemma g_pair {N : ℕ} (t : ℝ) (hN : 16 ≤ N) : 1 ≤ log (N:ℝ) ∧ log N ≤ G N t := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2^4) (by norm_num; exact hN : (2:ℝ)^4 ≤ N)
    rw [log_pow] at hlog
    norm_num at hlog
    linarith [log_two_gt_d9]
  · exact log_le_log (by positivity) (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t]))

lemma wsmall {N p : ℕ} (j : ℕ) (hpr : p.Prime) (hle : p ≤ N) : |W N j p| ≤ 1 := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
  have hp : (0:ℝ) < p := by linarith
  have h2 : (p:ℝ) ≤ N := by exact_mod_cast hle
  have h3 := log_pos (h1.trans_le h2)
  have h4 := log_pos h1
  unfold W
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (by positivity) ((div_le_one h3).mpr (Real.log_le_log hp h2))

lemma zsmall {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    ‖z χ t p‖ ≤ 1 := by
  have hs : 1 ≤ √(p:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hp)
  rw [z, norm_div, norm_mul, E, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_one (by linarith)).mpr ((DirichletCharacter.norm_le_one χ _).trans hs)

lemma zprod {q k : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (p : Fin k → ℕ) :
    z χ t (m p) = ∏ i, z χ t (p i) := by
  by_cases h : ∃ i, p i = 0
  · obtain ⟨i,hi⟩ := h
    have hm : m p = 0 := prod_eq_zero (mem_univ i) hi
    rw [prod_eq_zero (mem_univ i) (show z χ t (p i) = 0 by simp [hi,z]), hm]
    simp [z]
  push Not at h
  have hp (i : Fin k) (_ : i ∈ (univ : Finset (Fin k))) : (p i : ℝ) ≠ 0 := by exact_mod_cast h i
  simp only [z, E, m, Nat.cast_prod, map_prod, Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _),
    Complex.ofReal_prod, Real.log_prod hp, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul,
    Complex.exp_sum, prod_div_distrib, prod_mul_distrib]

lemma zone {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) : z χ t 1 = 1 := by
  simp [z,E]

lemma shift {q d b : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a t : ℝ) (hd : 1 ≤ d) (hb : 1 ≤ b)
    (h : d ∣ b) (y : ℝ) :
    ((y:ℂ)*z χ t (b/d)) * E a b = E a d * ((y:ℂ)*z χ (t+a) (b/d)) := by
  have hg : 0 < b/d := Nat.div_pos (Nat.le_of_dvd hb h) hd
  have hd' : 0 < (d : ℝ) := by positivity
  have hq : 0 < ((b/d : ℕ) : ℝ) := by positivity
  have ht : Real.log b = Real.log d + Real.log ((b/d : ℕ) : ℝ) := by
    rw [← Real.log_mul hd'.ne' hq.ne', ← Nat.cast_mul, Nat.mul_div_cancel' h]
  have ht' : E t ((b/d:ℕ):ℝ) * E a b = E a d * E (t+a) ((b/d:ℕ):ℝ) := by
    rw [E,E,E,E,← Complex.exp_add,← Complex.exp_add,ht]
    congr 1
    push_cast
    ring
  unfold z
  linear_combination (y:ℂ)*χ ((b/d:ℕ):ZMod q) / (Real.sqrt ((b/d:ℕ):ℝ):ℂ) * ht'

lemma pf_card (N v : ℕ) (hv : 1 ≤ v) (hvN : v ≤ N) :
    (v.primeFactors.card:ℝ) ≤ 2 * log (N:ℝ) := by
  have hx : (2:ℕ)^v.primeFactors.card ≤ N := by
    rw [← Finset.prod_const]
    exact (Finset.prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le).trans
      ((Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd _)).trans hvN)
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^v.primeFactors.card)
    (by exact_mod_cast hx : (2:ℝ)^v.primeFactors.card ≤ N)
  rw [Real.log_pow] at hl
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) v.primeFactors.card]

end MT
end
end

section
noncomputable section
namespace MT
open Finset Real
open scoped Classical
lemma cuts {N v : ℕ} {l u : ℝ} (hl : 2 ≤ l) (hlu : l ≤ u) (hu : u ≤ N)
    (hv : 1 ≤ v) (S : Finset ℕ) :
    ∃ i j : ℕ, i ≤ j ∧ j ≤ N ∧
      B N v l u S = (Nat.primesLE j \ Nat.primesLE i) \ (v.primeFactors ∪ S) := by
  have hi : 1 < ⌈l⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
  have hj : ⌈l⌉₊-1 ≤ ⌊u⌋₊ := by
    apply Nat.le_floor
    exact (Nat.lt_ceil.mp (show ⌈l⌉₊-1 < ⌈l⌉₊ by omega)).le.trans hlu
  have hn : ⌊u⌋₊ ≤ N := by exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ u)).trans hu
  refine ⟨_,_,hj,hn,?_⟩
  ext p
  simp only [B,mem_filter,mem_Icc,mem_sdiff, Nat.mem_primesLE,mem_union,Nat.mem_primeFactors]
  constructor
  · rintro ⟨_,hp,hc,hs,h1,h2⟩
    exact ⟨⟨⟨Nat.le_floor h2,hp⟩,fun ht => by have := Nat.ceil_le.mpr h1; omega⟩,
      not_or.mpr ⟨fun hx => (hp.coprime_iff_not_dvd.mp hc) hx.2.1,hs⟩⟩
  rintro ⟨⟨⟨hj',hp⟩,hi'⟩,hs⟩
  have hl' : ⌈l⌉₊ ≤ p := by
    have h : ¬ p ≤ ⌈l⌉₊-1 := fun h => hi' ⟨h,hp⟩
    omega
  exact ⟨⟨hp.two_le, hj'.trans hn⟩,hp,hp.coprime_iff_not_dvd.mpr
    (fun hd => hs (.inl ⟨hp, hd, by omega⟩)),fun h => hs (.inr h),Nat.ceil_le.mp hl',
    (Nat.le_floor_iff (by linarith : 0 ≤ u)).mp hj'⟩

theorem single_of_pre (k : ℕ) (hp : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), 16 ≤ N → q ≤ N → χ ≠ 1 → ∀ (t : ℝ) (j n : ℕ), n ≤ N →
    ‖∑ p ∈ Nat.primesLE n, (W N j p : ℂ)*z χ t p‖ ≤ C * G N t ^ 4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N q v : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    16 ≤ N → q ≤ N → 1 ≤ v → v ≤ N → χ ≠ 1 → ∀ (l u t : ℝ) (j : ℕ) (S : Finset ℕ),
    2 ≤ l → l ≤ u → u ≤ (N : ℝ) → S.card ≤ 2*k →
    ‖∑ p ∈ B N v l u S, (W N j p : ℂ)*z χ t p‖ ≤ C * G N t ^ 4 := by
  obtain ⟨C,hC,h⟩ := hp
  refine ⟨2*C+2+2*k, by linarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
  intro N q v _ χ hN hq hv hvN hχ l u t j S hl hlu hu hS
  obtain ⟨x,y,hxy,hy,he⟩ := cuts hl hlu hu hv S
  let R := Nat.primesLE y \ Nat.primesLE x
  let D := v.primeFactors ∪ S
  let f := fun p => (W N j p : ℂ)*z χ t p
  have hsub : Nat.primesLE x ⊆ Nat.primesLE y := by
    intro p hp
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h1.trans hxy,h2⟩
  have hr : ‖∑p∈R, f p‖ ≤ C*G N t^4+C*G N t^4 := by
    unfold R; rw [sum_sdiff_eq_sub hsub]
    exact (norm_sub_le _ _).trans (add_le_add (h N q χ hN hq hχ t j y hy)
      (h N q χ hN hq hχ t j x (hxy.trans hy)))
  have hd : ‖∑p∈R ∩ D, f p‖ ≤ 2*log N + 2*k := by
    calc
      _ ≤ ∑ _p∈R ∩ D, (1:ℝ) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp (mem_inter.mp hp).1).1
        unfold f; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (wsmall j hpr (hle.trans hy))).trans (zsmall _ _ hpr.one_lt.le)
      _ = ((R ∩ D).card:ℝ) := by simp
      _ ≤ (v.primeFactors.card : ℝ) + (S.card:ℝ) := by
        exact_mod_cast (card_le_card (inter_subset_right (s₁ := R) (s₂ := D))).trans (card_union_le _ _)
      _ ≤ _ := add_le_add (pf_card N v hv hvN) (by exact_mod_cast hS)
  rw [he]
  change ‖∑p∈R \ D, f p‖ ≤ _
  rw [show R \ D = R \ (R ∩ D) by ext p; simp, sum_sdiff_eq_sub inter_subset_left]
  apply ((norm_sub_le _ _).trans (add_le_add hr hd)).trans
  obtain ⟨hL,hG⟩ := g_pair t hN
  have hg := le_self_pow₀ (hL.trans hG) (by decide : (4:ℕ) ≠ 0)
  nlinarith [mul_le_mul_of_nonneg_left (hL.trans (hG.trans hg)) (Nat.cast_nonneg (α := ℝ) k)]
end MT
end
end

section
noncomputable section
namespace MT.Peel
open Finset Function
open scoped Classical
variable {k : ℕ} (B : Fin k → Finset ℕ) (w : Fin k → ℕ → ℝ)

def box (d : ℕ) := (Fintype.piFinset B).filter (fun x ↦ d ∣ m x)
def first (q : ℕ) (r : Fin k) (x : Fin k → ℕ) := x r = q ∧ ∀ i, i < r → x i ≠ q
-- Choose the first occurrence of the extracted prime. Its slot becomes
-- 1 with its old weight, while earlier slots exclude this prime.
def cut (q : ℕ) (r i : Fin k) : Finset ℕ :=
  if i = r then {1} else if i < r then (B i).erase q else B i
def fixW (q : ℕ) (r i : Fin k) (p : ℕ) := if i = r then w r q else w i p
def boxSum (z : ℕ → ℂ) (d : ℕ) :=
  ∑ x ∈ box B d, (wf w x : ℂ) * z (m x / d)

lemma pick {q d : ℕ} (hq : q.Prime) (hqd : q ∣ d)
    (hb : ∀ i, ∀ p ∈ B i, (Nat.Prime p ∨ p = 1) ∧ |w i p| ≤ 1)
    {x : Fin k → ℕ} (hx : x ∈ box B d) : ∃! r, first q r x := by
  obtain ⟨hpi,hm⟩ := mem_filter.mp hx
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff x).mp (dvd_trans hqd hm)
  have hiq : x i = q := by
    rcases (hb i (x i) (Fintype.mem_piFinset.mp hpi i)).1 with hp | hp
    · exact ((Nat.dvd_prime hp).mp hi |>.resolve_left hq.ne_one).symm
    rw [hp] at hi
    exact (hq.ne_one (Nat.eq_one_of_dvd_one hi)).elim
  let S := univ.filter (fun i ↦ x i = q)
  have hS : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hiq⟩⟩
  have hmin (j) (hj : x j = q) : S.min' hS ≤ j :=
    min'_le S j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  have htop := (mem_filter.mp (min'_mem S hS)).2
  refine ⟨S.min' hS, ⟨htop,fun j hj h ↦ hj.not_ge (hmin j h)⟩, ?_⟩
  intro j hj
  exact le_antisymm (le_of_not_gt fun h ↦ hj.2 _ h htop) (hmin j hj.1)

lemma decompose {q d : ℕ} (hq : q.Prime) (hqd : q ∣ d)
    (hb : ∀ i, ∀ p ∈ B i, (Nat.Prime p ∨ p = 1) ∧ |w i p| ≤ 1)
    (f : (Fin k → ℕ) → ℂ) :
    (∑ x ∈ box B d, f x) = ∑ r, ∑ x ∈ (box B d).filter (first q r), f x := by
  simp only [sum_filter (s := box B d)]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun x hx ↦ ?_
  obtain ⟨r,hr,hu⟩ := pick B w hq hqd hb hx
  rw [sum_eq_single r, ite_eq_left hr]
  · intro i _ hi
    exact ite_eq_right (fun h ↦ hi (hu _ h))
  · simp

lemma m_change (x : Fin k → ℕ) (r : Fin k) (q : ℕ) :
    m (update x r q) = q * m (update x r 1) := by
  have h (p : ℕ) : m (update x r p) = p * ∏ i ∈ univ.erase r, x i := by
    rw [m, ← prod_erase_mul _ _ (mem_univ r), update_self, mul_comm]
    exact congrArg (p * ·) (prod_congr rfl fun _ hi ↦ update_of_ne (mem_erase.mp hi).1 p x)
  rw [h, h, one_mul]

lemma in_cut {q d : ℕ} {r : Fin k} {x : Fin k → ℕ} (hq : q.Prime)
    (hx : x ∈ (box B (q*d)).filter (first q r)) :
    update x r 1 ∈ box (cut B q r) d := by
  obtain ⟨hx, he, hf⟩ := mem_filter.mp hx
  obtain ⟨hpi, hm⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
  · by_cases hi : i = r
    · simp [hi, cut]
    have hh := Fintype.mem_piFinset.mp hpi i
    rw [update_of_ne hi, cut, ite_eq_right hi]
    split
    · next h => exact mem_erase.mpr ⟨hf i h, hh⟩
    · exact hh
  · have eq : m x = q * m (update x r 1) := by
      simpa only [← he, update_eq_self] using m_change x r q
    rw [eq] at hm
    exact Nat.dvd_of_mul_dvd_mul_left hq.pos hm

lemma old_box {q d : ℕ} {r : Fin k} {x : Fin k → ℕ} (hqr : q ∈ B r)
    (hx : x ∈ box (cut B q r) d) :
    update x r q ∈ (box B (q*d)).filter (first q r) ∧ x r = 1 := by
  obtain ⟨hpi,hm⟩ := mem_filter.mp hx
  have hmem := Fintype.mem_piFinset.mp hpi
  have h1 : x r = 1 := by simpa [cut] using hmem r
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩,
    update_self r q x, ?_⟩, h1⟩
  · by_cases hi : i = r
    · simpa [hi] using hqr
    rw [update_of_ne hi]
    have h := hmem i
    rw [cut, ite_eq_right hi] at h
    split at h
    · exact (mem_erase.mp h).2
    · exact h
  · have eq : update x r 1 = x := by rw [← h1, update_eq_self]
    rw [m_change, eq]
    exact Nat.mul_dvd_mul_left q hm
  · intro i hi
    have h := hmem i
    rw [cut, ite_eq_right hi.ne, ite_eq_left hi] at h
    rw [update_of_ne hi.ne]
    exact (mem_erase.mp h).1

lemma peel_sum (z : ℕ → ℂ) {q d : ℕ} (hq : q.Prime) (r : Fin k) (hqr : q ∈ B r) :
    (∑ x ∈ (box B (q*d)).filter (first q r), (wf w x : ℂ) * z (m x / (q*d))) =
      boxSum (cut B q r) (fixW w q r) z d := by
  unfold boxSum
  refine sum_bij' (fun x _ ↦ update x r 1) (fun x _ ↦ update x r q)
    (fun _ hx ↦ in_cut B hq hx) (fun _ hx ↦ (old_box B hqr hx).1) ?_ ?_ ?_
  · intro x hx
    rw [update_idem, ← (mem_filter.mp hx).2.1, update_eq_self]
  · intro x hx
    rw [update_idem, ← (old_box B hqr hx).2, update_eq_self]
  · intro x hx
    have hxr := (mem_filter.mp hx).2.1
    have hm : m x = q * m (update x r 1) := by
      simpa only [← hxr, update_eq_self] using m_change x r q
    have hw : wf w x = wf (fixW w q r) (update x r 1) := by
      refine prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = r
      · simp [fixW, hi, hxr]
      · simp [fixW, hi]
    rw [hm, Nat.mul_div_mul_left _ _ hq.pos, hw]

end MT.Peel
end
end

section
noncomputable section
namespace MT
open Finset Function
open scoped Classical
namespace Peel
variable {k : ℕ} (B : Fin k → Finset ℕ) (w : Fin k → ℕ → ℝ)

def live := univ.filter (fun i ↦ ∃ p ∈ B i, p ≠ 1)

lemma cut_sub {r i : Fin k} {q p : ℕ} (hi : i ≠ r) (hp : p ∈ cut B q r i) :
    p ∈ B i := by
  rw [cut, ite_eq_right hi] at hp
  split at hp
  · exact (mem_erase.mp hp).2
  · exact hp

lemma live_lt {q : ℕ} (hq : q.Prime) {r : Fin k} (hqr : q ∈ B r) :
    (live (cut B q r)).card < (live B).card := by
  have hr : r ∈ live B := mem_filter.mpr ⟨mem_univ _,q,hqr,hq.ne_one⟩
  have sub : live (cut B q r) ⊆ (live B).erase r := by
    intro i hi
    obtain ⟨_,p,hp,hne⟩ := mem_filter.mp hi
    have h : i ≠ r := by
      intro he
      subst i
      exact hne (by simpa [cut] using hp)
    exact mem_erase.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,p,cut_sub B h hp,hne⟩⟩
  exact (card_le_card sub).trans_lt (card_erase_lt_of_mem hr)

lemma bound_one (z : ℕ → ℂ) {R : ℝ}
    (hz : ∀ p : Fin k → ℕ, z (m p) = ∏ i, z (p i))
    (hs : ∀ i, ‖∑ p ∈ B i, (w i p : ℂ) * z p‖ ≤ R) :
    ‖boxSum B w z 1‖ ≤ R^k := by
  let f (i : Fin k) (p : ℕ) := (w i p : ℂ) * z p
  have he : boxSum B w z 1 = ∏ i, ∑ p ∈ B i, f i p := by
    rw [prod_univ_sum B f]
    simp only [boxSum, box, one_dvd, filter_true, Nat.div_one, hz, wf,
      Complex.ofReal_prod, f, prod_mul_distrib]
  rw [he, norm_prod]
  refine (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hs i)).trans_eq ?_
  simp

lemma next_bound (z : ℕ → ℂ) {n : ℕ} {R : ℝ}
    (hz1 : z 1 = 1) (hR : 1 ≤ R)
    (hb : ∀ i, ∀ p ∈ B i, (Nat.Prime p ∨ p = 1) ∧ |w i p| ≤ 1)
    (hs : ∀ i, ∀ S : Finset ℕ, S.card ≤ n+1 → ‖∑p ∈ (B i \ S), (w i p : ℂ)*z p‖ ≤ R)
    {q : ℕ} {r : Fin k} (hqr : q ∈ B r)
    (i : Fin k) (S : Finset ℕ) (hS : S.card ≤ n) :
    ‖∑ p ∈ cut B q r i \ S, (fixW w q r i p : ℂ)*z p‖ ≤ R := by
  by_cases hi : i = r
  · subst i
    have hw := (hb r q hqr).2.trans hR
    by_cases h1 : 1 ∈ S
    · have he : ({1} : Finset ℕ) \ S = ∅ := by ext; simp; rintro rfl; exact h1
      simp [cut, he, zero_le_one.trans hR]
    · have he : ({1} : Finset ℕ) \ S = {1} := by ext; simp; rintro rfl; exact h1
      simpa [cut, he, fixW, hz1, Complex.norm_real, Real.norm_eq_abs] using hw
  simp only [cut, fixW, hi, ite_false]
  split
  · have he : (B i).erase q \ S = B i \ insert q S := by
      ext x
      simp only [mem_sdiff, mem_erase, mem_insert]
      tauto
    rw [he]
    exact hs i _ ((card_insert_le _ _).trans (by omega))
  · exact hs i S (by omega)

-- Each extraction reduces the number of live slots. At most one extra
-- prime is excluded from each surviving slot in a single step.
theorem recurse (hk : 1 ≤ k) (z : ℕ → ℂ) {R : ℝ} (hR : 1 ≤ R)
    (hz : ∀ p : Fin k → ℕ, z (m p) = ∏ i, z (p i)) (hz1 : z 1 = 1)
    (n : ℕ) (d : ℕ) (hd : 1 ≤ d)
    (hb : ∀ i, ∀ p ∈ B i, (Nat.Prime p ∨ p = 1) ∧ |w i p| ≤ 1)
    (hl : (live B).card ≤ n)
    (hs : ∀ i, ∀ S : Finset ℕ, S.card ≤ n → ‖∑p ∈ (B i \ S), (w i p : ℂ)*z p‖ ≤ R) :
    ‖boxSum B w z d‖ ≤ (k : ℝ)^n * R^k := by
  induction n using Nat.strong_induction_on generalizing B w d with
  | ind n ih =>
    have hR0 := zero_le_one.trans hR
    by_cases h1 : d = 1
    · subst d
      have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      exact (bound_one B w z hz (fun i ↦ by simpa using hs i ∅ (by simp))).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hk1))
    obtain ⟨q,hq,hdiv⟩ : ∃ q, Nat.Prime q ∧ q ∣ d :=
      ⟨d.minFac,Nat.minFac_prime h1,Nat.minFac_dvd d⟩
    obtain ⟨d,rfl⟩ := hdiv
    have he : 1 ≤ d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
    by_cases hne : (box B (q*d)).Nonempty
    · obtain ⟨x,hx⟩ := hne
      obtain ⟨r,hr,_⟩ := pick B w hq (dvd_mul_right q d) hb hx
      have hrq : q ∈ B r := hr.1 ▸ Fintype.mem_piFinset.mp (mem_filter.mp hx).1 r
      have hl' := (live_lt B hq hrq).trans_le hl
      cases n with
      | zero => omega
      | succ n =>
        unfold boxSum
        rw [decompose B w hq (dvd_mul_right q d) hb]
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _i : Fin k, (k:ℝ)^n * R^k := by
            refine sum_le_sum fun i _ ↦ ?_
            by_cases hi : q ∈ B i
            · rw [peel_sum B w z hq i hi]
              refine ih n (Nat.lt_succ_self n) (cut B q i) (fixW w q i) d he ?_
                (Nat.le_of_lt_succ ((live_lt B hq hi).trans_le hl))
                (next_bound B w z hz1 hR hb hs hi)
              intro j p hp
              by_cases hj : j = i
              · subst j
                exact ⟨Or.inr (by simpa [cut] using hp), by simpa [fixW] using (hb i q hi).2⟩
              · simpa [fixW, hj] using (hb j p (cut_sub B hj hp))
            · have hzero : (box B (q*d)).filter (first q i) = ∅ := by
                refine eq_empty_of_forall_notMem fun p hp ↦ hi ?_
                obtain ⟨hp,hpi,_⟩ := mem_filter.mp hp
                exact hpi ▸ Fintype.mem_piFinset.mp (mem_filter.mp hp).1 i
              rw [hzero, sum_empty, norm_zero]
              positivity
          _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]; ring
    · rw [boxSum, not_nonempty_iff_eq_empty.mp hne, sum_empty, norm_zero]
      positivity
end Peel

theorem extract {k : ℕ} (hk : 1 ≤ k) (B : Fin k → Finset ℕ) (w : Fin k → ℕ → ℝ)
    (z : ℕ → ℂ) (d : ℕ) (R : ℝ) (hd : 1 ≤ d) (hR : 1 ≤ R)
    (hB : ∀ i, ∀ p ∈ B i, Nat.Prime p ∧ |w i p| ≤ 1)
    (hz : ∀ p : Fin k → ℕ, z (m p) = ∏ i, z (p i)) (hz1 : z 1 = 1)
    (h : ∀ i, ∀ S : Finset ℕ, S.card ≤ k → ‖∑p ∈ (B i \ S), (w i p : ℂ)*z p‖ ≤ R) :
    ‖∑ p ∈ (Fintype.piFinset B).filter (fun p => d ∣ m p),
      (wf w p : ℂ) * z (m p / d)‖ ≤ (k : ℝ)^k * R^k :=
  Peel.recurse B w hk z hR hz hz1 k d hd
    (fun i p hp ↦ ⟨Or.inl (hB i p hp).1,(hB i p hp).2⟩)
    ((card_filter_le _ _).trans (by simp)) h

end MT
end
end

section
noncomputable section
namespace MT
open Finset Real
open scoped Classical
namespace Single

private lemma abel_id (f : ℕ → ℂ) (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Ioc a b, f i * (g i:ℂ)) =
      (∑ i ∈ Ioc a b, f i) * (g b:ℂ) -
      ∑ i ∈ Ico a b, (∑ n ∈ Ioc a i, f n) * ((g (i+1) - g i : ℝ):ℂ) := by
  induction b, hab using Nat.le_induction with
  | base => rw [Finset.Ioc_self]; simp
  | succ b h ih =>
    rw [sum_Ioc_succ_top h, sum_Ioc_succ_top h, sum_Ico_succ_top h, ih,Complex.ofReal_sub]
    ring

lemma abel (f : ℕ → ℂ) (g : ℕ → ℝ) {a b : ℕ} {D R : ℝ} (hab : a ≤ b)
    (hd : 0 ≤ D) (hf : ∀ i ∈ Icc a b, ‖∑ n ∈ Ioc a i, f n‖ ≤ D)
    (hg : ∀ i ∈ Icc a b, 0 ≤ g i ∧ g i ≤ R)
    (hm : MonotoneOn g (Set.Icc a b) ∨ AntitoneOn g (Set.Icc a b)) :
    ‖∑ i ∈ Ioc a b, f i * (g i:ℂ)‖ ≤ 2*D*R := by
  have ha := hg a (mem_Icc.mpr ⟨le_rfl,hab⟩)
  have hb := hg b (mem_Icc.mpr ⟨hab,le_rfl⟩)
  have hvar : (∑ i ∈ Ico a b, |g (i+1) - g i|) ≤ R := by
    rcases hm with hm|hm
    · refine le_trans (sum_le_sum (g := fun i => g (i+1) - g i) ?_) ?_
      · intro i hi
        obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
        exact (abs_of_nonneg (sub_nonneg.mpr
          (hm ⟨hi,hi'.le⟩ ⟨by omega,hi'⟩ (Nat.le_succ i)))).le
      · rw [sum_Ico_sub g hab]
        exact (sub_le_self _ ha.1).trans hb.2
    · refine le_trans (sum_le_sum (g := fun i => -(g (i+1) - g i)) ?_) ?_
      · intro i hi
        obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
        exact (abs_of_nonpos (sub_nonpos.mpr
          (hm ⟨hi,hi'.le⟩ ⟨by omega,hi'⟩ (Nat.le_succ i)))).le
      · rw [sum_neg_distrib,sum_Ico_sub g hab, neg_sub]
        exact (sub_le_self _ hb.1).trans ha.2
  rw [abel_id _ _ hab, two_mul, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.1]
    exact mul_le_mul (hf b (mem_Icc.mpr ⟨hab,le_rfl⟩)) hb.2 hb.1 hd
  · refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hvar hd))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hf i (mem_Icc.mpr ⟨hi,hi'.le⟩)) (abs_nonneg _)

def f {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (i : ℕ) : ℂ :=
  if i.Prime then χ (i : ZMod q) * E t i else 0

lemma w_bounds {N i : ℕ} (hN : 16 ≤ N) (j : ℕ) (hi : i ∈ Icc 1 N) :
    0 ≤ W N j i ∧ W N j i ≤ 1 := by
  obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1 < N by omega))
  have he : 0 ≤ log i / log N := div_nonneg (log_natCast_nonneg i) hl.le
  exact ⟨pow_nonneg he _,pow_le_one₀ he ((div_le_one hl).mpr
    (log_le_log (by positivity) (by exact_mod_cast hi')))⟩

lemma w_mono (N j n : ℕ) : MonotoneOn (W N j) (Set.Icc 1 n) := by
  intro i hi m _ h
  have hi' := hi.1
  exact pow_le_pow_left₀ (div_nonneg (log_natCast_nonneg i) (log_natCast_nonneg N))
    (div_le_div_of_nonneg_right (log_le_log (by positivity) (by exact_mod_cast h))
      (log_natCast_nonneg N)) _

lemma plain {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {a b : ℕ} (hab : a ≤ b) (ha : 2 ≤ a) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ i ∈ Icc a b, ‖∑ n ∈ Ioc a i, f χ t n‖ ≤ D * Real.sqrt a) :
    ‖∑ n ∈ Ioc a b, (if n.Prime then z χ t n else 0)‖ ≤ 2*D := by
  let g (i : ℕ) := (Real.sqrt i)⁻¹
  have hg : AntitoneOn g (Set.Icc a b) := by
    intro i hi j _ hij
    have ha' := ha.trans hi.1
    exact inv_anti₀ (by positivity) (sqrt_le_sqrt (by exact_mod_cast hij))
  have hR (i : ℕ) (hi : i ∈ Icc a b) : 0 ≤ g i ∧ g i ≤ (Real.sqrt a)⁻¹ := by
    obtain ⟨hi,hb⟩ := mem_Icc.mp hi
    exact ⟨by unfold g; positivity, hg ⟨le_rfl,hab⟩ ⟨hi,hb⟩ hi⟩
  have he (n : ℕ) : (if n.Prime then z χ t n else 0) = f χ t n * (g n:ℂ) := by
    simp [g,f,z,div_eq_mul_inv,ite_mul]
  simp_rw [he]
  refine (abel _ g hab (by positivity) hf hR (.inr hg)).trans ?_
  have hsa : 0 < Real.sqrt a := by positivity
  exact le_of_eq (by field_simp)
end Single
end MT
end
end

section
noncomputable section
namespace MT
open Finset Real
open scoped Classical
namespace Single

def Raw (C : ℝ) : Prop :=
  ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 16 ≤ N → q ≤ N → χ ≠ 1 →
    ∀ (t : ℝ) (a n : ℕ), 2 ≤ a → a ≤ n → n ≤ 2*a → n ≤ N →
      ‖∑ i ∈ Ioc a n, f χ t i‖ ≤ C * G N t^3 * Real.sqrt a

lemma one_G {N : ℕ} (hN : 16 ≤ N) (t : ℝ) : 1 ≤ G N t := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hx : (3:ℝ) ≤ (N:ℝ)*(3+|t|) := by nlinarith [abs_nonneg t]
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])

lemma prefix_lemma {N q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hN : 16 ≤ N)
    (hq : q ≤ N) (hχ : χ ≠ 1) (t : ℝ) {C : ℝ} (hc : 0 < C) (h : Raw C)
    (d n : ℕ) (hn : n ≤ N) (hd : n ≤ 2^(d+1)) :
    ‖∑ i ∈ Ioc 1 n, (if i.Prime then z χ t i else 0)‖ ≤
      1 + d * (2 * (C * G N t^3)) := by
  have hg := one_G hN t
  induction d generalizing n with
  | zero =>
    norm_num at hd
    interval_cases n
    · rw [Finset.Ioc_eq_empty (by decide)]; simp
    · rw [Finset.Ioc_self]; simp
    · have he : Ioc (1:ℕ) 2 = {2} := by decide
      simp only [he,sum_singleton,Nat.prime_two,ite_true,Nat.cast_zero,zero_mul,add_zero]
      rw [z,norm_div,norm_mul,show ‖E t ((2:ℕ):ℝ)‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
        mul_one, Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
      exact (div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))).trans
        (χ.norm_le_one _)
  | succ d ih =>
    let a := 2^(d+1)
    have ha : 2 ≤ a := le_self_pow₀ (by decide) (by omega)
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    by_cases hna : n ≤ a
    · exact (ih n hn hna).trans (le_add_of_nonneg_right (by positivity))
    have han : a ≤ n := by omega
    rw [← sum_Ioc_consecutive _ (show 1 ≤ a by omega) han]
    refine (norm_add_le _ _).trans (add_le_add (ih a (han.trans hn) le_rfl) ?_)
    refine plain χ t han ha (by positivity) ?_
    intro i hi
    obtain ⟨hi,hin⟩ := mem_Icc.mp hi
    have hna' : n ≤ 2*a := by simpa only [pow_succ, a, mul_comm] using hd
    exact h N q χ hN hq hχ t a i ha hi (hin.trans hna') (hin.trans hn)

lemma ind_depth {N : ℕ} (hN : 16 ≤ N) (t : ℝ) :
    N ≤ 2^(⌈2*G N t⌉₊+1) ∧ (⌈2*G N t⌉₊:ℝ) ≤ 3*G N t := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hg := one_G hN t
  have hng : Real.log (N:ℝ) ≤ G N t :=
    Real.log_le_log (by positivity) (le_mul_of_one_le_right (by positivity)
      (by linarith [abs_nonneg t]))
  have h := Nat.le_ceil (2*G N t)
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
    push_cast
    nlinarith [Real.log_two_gt_d9]
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*G N t from by positivity)]

end Single
open Single in
lemma pre_of_raw (h : ∃ C : ℝ, 0 < C ∧ Raw C) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      16 ≤ N → q ≤ N → χ ≠ 1 → ∀ (t : ℝ) (j n : ℕ), n ≤ N →
        ‖∑ p ∈ Nat.primesLE n, (W N j p : ℂ)*z χ t p‖ ≤ C * G N t ^ 4 := by
  obtain ⟨C,hc,hc'⟩ := h
  refine ⟨2*(1+6*C),by linarith,?_⟩
  intro N q _ χ hN hq hχ t j n hn
  have hg := one_G hN t
  obtain ⟨hd,hd'⟩ := ind_depth hN t
  by_cases hn1 : 1 ≤ n
  · let b (i : ℕ) := if i.Prime then z χ t i else 0
    have hh (i : ℕ) (hi : i ∈ Icc 1 n) :
        ‖∑ m ∈ Ioc 1 i, b m‖ ≤ (1+6*C)*G N t^4 := by
      have hiN := (mem_Icc.mp hi).2.trans hn
      refine (prefix_lemma χ hN hq hχ t hc hc' _ i hiN (hiN.trans hd)).trans ?_
      calc
        _ ≤ G N t^4 + (3*G N t)*(2*(C*G N t^3)) :=
          by exact add_le_add (one_le_pow₀ hg) (mul_le_mul_of_nonneg_right hd' (by positivity))
        _ = _ := by ring
    have he : Nat.primesLE n = (Ioc 1 n).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primesLE,mem_filter,mem_Ioc]
      exact ⟨fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    rw [he,sum_filter]
    have hm : ∀ i, (if i.Prime then (W N j i:ℂ)*z χ t i else 0) = b i * (W N j i:ℂ) := by
      intro i
      simp [b,mul_comm]
    simp_rw [hm]
    refine (abel b (W N j) hn1 (by positivity) hh (R := 1)
      (fun i hi => w_bounds hN j (mem_Icc.mpr
        ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hn⟩)) (.inl (w_mono N j n))).trans ?_
    exact le_of_eq (by ring)
  · have he : Nat.primesLE n = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨hp,hp'⟩ := Nat.mem_primesLE.mp hp
      have := hp'.two_le
      omega
    rw [he,sum_empty,norm_zero]
    positivity
end MT
end
end

section
noncomputable section
namespace MT
open Finset Real
open scoped Classical
namespace Single

lemma raw_of_dyadic (h :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X Y l u t : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        2 ≤ X → 2 ≤ Y → Y ≤ 2*X → Y ≤ l → l ≤ u → u ≤ 2*Y →
        (q : ℝ) ≤ X → |t| ≤ 8*X^3 →
        let P := (Finset.Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime
        let model := if χ = 1 then
          ∫ y in Set.Ioc l u, E t y / (Real.log y : ℂ)
        else 0
        ‖(∑ p ∈ P, χ (p : ZMod q)*E t (p : ℝ)) - model‖ ≤
          C * Real.sqrt Y * (1+Real.log (2*X))^3) :
    ∃ C : ℝ, 0 < C ∧ Raw C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨27*C,by positivity,?_⟩
  intro N q _ χ hN hq hχ t a n ha han hna hn
  let X := (N:ℝ)*(3+|t|)
  have hN' : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hNX : (N:ℝ) ≤ X := le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t])
  have hX : 2 ≤ X := by linarith
  have hY : (2:ℝ) ≤ a := by exact_mod_cast ha
  have han' : (a:ℝ) ≤ n := by exact_mod_cast han
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
  have hna' : (n:ℝ) ≤ 2*a := by exact_mod_cast hna
  have hq' : (q:ℝ) ≤ N := by exact_mod_cast hq
  have ht : |t| ≤ 8*X^3 := by
    have hx : |t| ≤ X := (show |t| ≤ 3+|t| by linarith).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
    linarith [le_self_pow₀ (show 1 ≤ X by linarith) (show (3:ℕ) ≠ 0 by decide)]
  have hb := h X a a n t q χ hX hY (by linarith) le_rfl han' hna' (hq'.trans hNX) ht
  simp only [ite_false,hχ,Nat.floor_natCast,sub_zero, sum_filter] at hb
  have hg : 1 ≤ Real.log X := one_G hN t
  have h0 : 0 ≤ 1 + Real.log (2*X) := by
    have := Real.log_nonneg (show 1 ≤ 2*X by linarith)
    linarith
  have h3 : 1 + Real.log (2*X) ≤ 3 * G N t := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    change 1 + (Real.log 2 + Real.log X) ≤ 3 * Real.log X
    linarith [Real.log_two_lt_d9]
  refine hb.trans ?_
  calc
    _ ≤ C * Real.sqrt a * (3*G N t)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h3 3) (by positivity)
    _ = _ := by ring
end Single
end MT
end
end

section
namespace MT
theorem pre :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      16 ≤ N → q ≤ N → χ ≠ 1 → ∀ (t : ℝ) (j n : ℕ), n ≤ N →
        ‖∑ p ∈ Nat.primesLE n, (W N j p : ℂ)*z χ t p‖ ≤ C * G N t ^ 4 :=
  by
    apply pre_of_raw
    apply Single.raw_of_dyadic
    obtain ⟨C,hC,h⟩ :=
      Conjectures.Goldbach.AlpogeWangPrimeBoxGrhSingleMellinMainTerm LFunction_eq_zero_re
    refine ⟨C,hC,?_⟩
    intro X Y l u t q _ χ hX hY hYX hYl hlu huY hq ht
    by_cases he : χ = 1
    · simpa only [MT.E,he,ite_true] using h X Y l u t q χ hX hY hYX hYl hlu huY hq ht
    · simpa only [MT.E,he,ite_false] using h X Y l u t q χ hX hY hYX hYl hlu huY hq ht
end MT
end

section
noncomputable section
namespace MT
open Finset Real
open scoped Classical

theorem bare :
    ∀ k : ℕ, 1 ≤ k → ∃ D : ℝ, 1 ≤ D ∧ ∀ (N q v d : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), 16 ≤ N → q ≤ N → 1 ≤ v → v ≤ N → 1 ≤ d → χ ≠ 1 →
    ∀ (t : ℝ) (l u : Fin k → ℝ) (j : Fin k → ℕ) (S : Fin k → Finset ℕ),
    (∀ i, 2 ≤ l i ∧ l i ≤ u i ∧ u i ≤ (N : ℝ) ∧ (S i).card ≤ k) →
    ‖∑ p ∈ (Fintype.piFinset (fun i => B N v (l i) (u i) (S i))).filter (fun p => d ∣ m p),
      (wf (fun i => W N (j i)) p : ℂ) * z χ t (m p/d)‖ ≤ D * G N t ^ (4*k) := by
  intro k hk
  obtain ⟨C,hC,hc⟩ := single_of_pre k pre
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨(k:ℝ)^k * C^k,one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk') (one_le_pow₀ hC),?_⟩
  intro N q v d _ χ hN hq hv hvN hd hχ t l u j S h
  have hg : 1 ≤ G N t := (g_pair t hN).1.trans (g_pair t hN).2
  rw [pow_mul, mul_assoc, ← mul_pow]
  refine extract hk _ _ _ d (C * G N t^4) hd
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hg)) ?_ (zprod χ t) (zone χ t) ?_
  · intro i p hpi
    obtain ⟨hp,hp',_⟩ := mem_filter.mp hpi
    exact ⟨hp',wsmall (j i) hp' (mem_Icc.mp hp).2⟩
  · intro i T hT
    obtain ⟨hl,hlu,hu,hS⟩ := h i
    have he : B N v (l i) (u i) (S i) \ T = B N v (l i) (u i) (S i ∪ T) := by
      ext p
      simp only [B, mem_sdiff, mem_filter, mem_union]
      tauto
    rw [he]
    exact hc N q v χ hN hq hv hvN hχ _ _ t (j i) _ hl hlu hu
      ((card_union_le _ _).trans (by omega))
end MT
end
end

section
noncomputable section
namespace MT
open Finset Real MeasureTheory
open scoped Classical

namespace Sep

lemma integral_bound {k : ℕ} (T : Finset (Fin k → ℕ)) (f : (Fin k → ℕ) → ℂ)
    (A : ℝ → ℂ) (hA : Integrable A) (Z R : ℝ)
    (hs : Function.support A ⊆ Set.Icc (-(Z^3)) (Z^3))
    (hb : ∀ a : ℝ, |a| ≤ Z^3 → ‖∑ p ∈ T, f p * E a (m p)‖ ≤ R) :
    ‖∑ p ∈ T, f p * ∫ t : ℝ, A t * E (-t) (m p)‖ ≤ (∫ t : ℝ, ‖A t‖) * R := by
  let g (p : Fin k → ℕ) (t : ℝ) := f p * (A t * E (-t) (m p))
  have hi (p : Fin k → ℕ) (_ : p ∈ T) : Integrable (g p) := by
    have hc : Continuous (fun t => E (-t) (m p)) := by unfold E; fun_prop
    exact (hA.mul_bdd (c := 1) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (Complex.norm_exp_ofReal_mul_I _).le)).const_mul _
  have he : (∑ p ∈ T, f p * ∫ t : ℝ, A t * E (-t) (m p)) =
      ∫ t : ℝ, A t * ∑ p ∈ T, f p * E (-t) (m p) := by
    calc
      _ = ∑ p ∈ T, ∫ t : ℝ, g p t := by simp only [g, integral_const_mul]
      _ = _ := by
        rw [← integral_finsetSum T hi]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [mul_sum, g]
        exact sum_congr rfl fun p _ => mul_left_comm _ _ _
  rw [he, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hA.norm.mul_const R) (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  by_cases ht : A t = 0
  · simp [ht]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply hb
  rw [abs_neg, abs_le]
  exact hs ht

lemma logn {N : ℕ} (hN : 16 ≤ N) : 1 ≤ log N := by
  have h := log_le_log (by norm_num : 0 < (2:ℝ)^2)
    (show (2:ℝ)^2 ≤ N by exact_mod_cast (show 2^2 ≤ N by omega))
  rw [log_pow, Nat.cast_ofNat] at h
  linarith [log_two_gt_d9]

end Sep

set_option maxHeartbeats 600000 in
theorem separate (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 16 ≤ N → ∀ (T : Finset (Fin k → ℕ))
      (f : (Fin k → ℕ) → ℂ) (X R : ℝ), 2 ≤ X → X ≤ (N:ℝ) →
      (T.card : ℝ) ≤ (N:ℝ)^k → (∀ p ∈ T, 1 ≤ m p ∧ m p ≤ N^k ∧ ‖f p‖ ≤ 1) → 1 ≤ R →
      (∀ a : ℝ, |a| ≤ ((N : ℝ)^k)^3 → ‖∑ p ∈ T, f p * E a (m p)‖ ≤ R) →
      ‖∑ p ∈ T.filter (fun p => (m p : ℝ) ≤ X), f p‖ ≤ C * Real.log N * R := by
  obtain ⟨C,hC,hker⟩ := Conjectures.Goldbach.AlpogeWangShortSideProductSeparator
  refine ⟨C * ((k:ℝ)+2), by positivity, ?_⟩
  intro N hN T f X R hX hXN hT hf hR hb
  have hNk : N ≤ N^k := Nat.le_self_pow (by omega) _
  have hhi := (Nat.floor_le_of_le hXN).trans hNk
  have hlo : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr (by linarith)
  obtain ⟨A,hi,hs,hm,h⟩ := hker (N^k) 1 ⌊X⌋₊ (by omega) le_rfl hlo (by omega)
  simp only [Nat.cast_pow] at hs hm h
  let B := fun p : Fin k → ℕ => ∫ t : ℝ, A t * E (-t) (m p)
  have hL := Sep.logn hN
  have hx0 : 0 ≤ X := by linarith
  have hz : 1 ≤ (N:ℝ)^k := by exact_mod_cast (show 1 ≤ N^k by omega)
  have he (p : Fin k → ℕ) (hp : p ∈ T) :
      ‖(if (m p:ℝ) ≤ X then f p else 0) - f p * B p‖ ≤ C / ((N:ℝ)^k)^2 := by
    obtain ⟨h1,h2,h3⟩ := hf p hp
    have h4 := h (m p) h1 (by omega)
    have h5 : ‖B p - (if (m p:ℝ) ≤ X then 1 else 0)‖ ≤ C / ((N:ℝ)^k)^2 := by
      simpa only [B, E, neg_neg, h1, true_and, Nat.le_floor_iff hx0] using h4
    rw [norm_sub_rev, show (if (m p:ℝ) ≤ X then f p else 0) =
      f p * (if (m p:ℝ) ≤ X then 1 else 0) by simp [mul_ite], ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans h5
  rw [sum_filter]
  refine (norm_le_norm_sub_add _ (∑ p ∈ T, f p * B p)).trans ?_
  rw [← sum_sub_distrib]
  have hmass : log (2*(N:ℝ)^k) ≤ ((k:ℝ)+1) * log N := by
    rw [Real.log_mul (by norm_num) (by positivity), log_pow]
    have h2 : log 2 ≤ log N :=
      log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ N by omega))
    linarith
  have herr : (∑ _p ∈ T, C / ((N:ℝ)^k)^2) ≤ C := by
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (hT.trans (le_self_pow₀ hz (by decide))) hC.le
  have hm' := mul_le_mul_of_nonneg_right
    (hm.trans (mul_le_mul_of_nonneg_left hmass hC.le)) (zero_le_one.trans hR)
  refine (add_le_add ((norm_sum_le _ _).trans ((sum_le_sum he).trans herr))
    ((Sep.integral_bound T f A hi _ R hs hb).trans hm')).trans ?_
  have h1 : C ≤ C * log N * R :=
    (le_mul_of_one_le_right hC.le hL).trans (le_mul_of_one_le_right (by positivity) hR)
  linarith

end MT
end
end

section
noncomputable section
namespace MT
open Finset Real
open scoped Classical

theorem scale (k : ℕ) (_hk : 1 ≤ k) (N : ℕ) (hN : 16 ≤ N) (t a : ℝ)
    (ha : |a| ≤ ((N:ℝ)^k)^3) : G N (t+a) ≤ (3*(k:ℝ)+2) * G N t := by
  have h2 : 2 ≤ (N:ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hn : 1 ≤ (N:ℝ) := by linarith
  have hn' := zero_lt_one.trans_le hn
  have hu : 1 ≤ ((N:ℝ)^k)^3 := one_le_pow₀ (one_le_pow₀ hn)
  have ht : 1 ≤ 3 + |t| := by linarith [abs_nonneg t]
  have hG : log (N:ℝ) ≤ G N t :=
    log_le_log hn' (le_mul_of_one_le_right hn'.le ht)
  have hx : 3 + |t+a| ≤ (3+|t|) * (N:ℝ) * ((N:ℝ)^k)^3 := by
    have hlarge : 2 * (3+|t|) * ((N:ℝ)^k)^3 ≤ (3+|t|) * (N:ℝ) * ((N:ℝ)^k)^3 := by
      rw [mul_comm (2:ℝ)]
      gcongr
    refine le_trans ?_ hlarge
    linarith only [abs_add_le t a, ha, le_mul_of_one_le_right (zero_le_one.trans ht) hu,
      le_mul_of_one_le_left (zero_le_one.trans hu) ht]
  calc
    _ ≤ log ((N:ℝ) * ((3+|t|) * (N:ℝ) * ((N:ℝ)^k)^3)) :=
      log_le_log (by positivity) (mul_le_mul_of_nonneg_left hx hn'.le)
    _ = G N t + (1 + 3*(k:ℝ)) * log N := by
      rw [← mul_assoc, ← mul_assoc, log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_pow, log_pow, Nat.cast_ofNat]
      unfold G
      ring
    _ ≤ G N t + (1 + 3*(k:ℝ)) * G N t :=
      by exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hG (by positivity))
    _ = _ := by ring

theorem m_bounds {N k : ℕ} (b : Fin k → Finset ℕ) (hb : ∀ i, b i ⊆ Icc 2 N) :
    ((Fintype.piFinset b).card : ℝ) ≤ (N:ℝ)^k ∧
      ∀ p ∈ Fintype.piFinset b, 1 ≤ m p ∧ m p ≤ N^k := by
  constructor
  · have hcard : (Fintype.piFinset b).card ≤ N^k := by
      rw [Fintype.card_piFinset]
      calc
        _ ≤ ∏ _i : Fin k, N := by
          refine prod_le_prod fun i _ => ?_
          exact (card_le_card (hb i)).trans (by rw [Nat.card_Icc]; omega)
        _ = _ := by simp
    exact_mod_cast hcard
  intro p hp
  have h (i : Fin k) : 2 ≤ p i ∧ p i ≤ N :=
    mem_Icc.mp (hb i (Fintype.mem_piFinset.mp hp i))
  refine ⟨one_le_prod₀ (fun i _ => le_trans (by decide : 1 ≤ (2:ℕ)) (h i).1), ?_⟩
  calc
    _ ≤ ∏ _i : Fin k, N := prod_le_prod (fun i _ => (h i).2)
    _ = _ := by simp

end MT
end
end

section
noncomputable section
namespace MT
open Finset Real
open scoped Classical

theorem cut_bound (k : ℕ) (hk : 1 ≤ k) (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N q d : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      16 ≤ N → 1 ≤ d → ∀ (X t : ℝ) (b : Fin k → Finset ℕ) (w : Fin k → ℕ → ℝ),
      2 ≤ X → X ≤ (N:ℝ) → (∀ i, b i ⊆ Icc 2 N) →
      (∀ i, ∀ p ∈ b i, |w i p| ≤ 1) →
      (∀ u : ℝ, ‖∑ p ∈ (Fintype.piFinset b).filter (fun p => d ∣ m p),
        (wf w p : ℂ) * z χ u (m p / d)‖ ≤ D * G N u ^ (4*k)) →
      ‖∑ p ∈ (Fintype.piFinset b).filter (fun p => d ∣ m p ∧ (m p : ℝ) ≤ X),
         (wf w p : ℂ) * z χ t (m p / d)‖ ≤ C * G N t ^ (4*k+1) := by
  obtain ⟨C,hC,sep⟩ := separate k hk
  let K : ℝ := (3*(k:ℝ)+2)
  have hK : 1 ≤ K := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨C*((D+1)*K^(4*k)), by positivity, ?_⟩
  intro N q d _ χ hN hd X t b w hX hXN hb hw hbare
  let T := (Fintype.piFinset b).filter (fun p => d ∣ m p)
  let f := fun p => (wf w p : ℂ) * z χ t (m p/d)
  let R := (D+1) * (K * G N t)^(4*k)
  have hl := g_pair t hN
  have hG := hl.1.trans hl.2
  have hG0 := zero_lt_one.trans_le hG
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hK hG))
  obtain ⟨hcard,hb₁⟩ := m_bounds b hb
  have hsize : (T.card:ℝ) ≤ (N:ℝ)^k :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hcard
  have hmem (p : Fin k → ℕ) (hp : p ∈ T) : 1 ≤ m p ∧ m p ≤ N^k ∧ ‖f p‖ ≤ 1 := by
    obtain ⟨hp,hpd⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := hb₁ p hp
    refine ⟨h1,h2,?_⟩
    unfold f
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, wf, abs_prod]
    have hw' : (∏ i, |w i (p i)|) ≤ 1 := by
      calc
        _ ≤ ∏ _i : Fin k, (1:ℝ) := prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun i _ => hw i _ (Fintype.mem_piFinset.mp hp i))
        _ = 1 := by simp
    exact (mul_le_of_le_one_left (norm_nonneg _) hw').trans
      (zsmall χ t (Nat.div_pos (Nat.le_of_dvd h1 hpd) hd))
  have hbnd (a : ℝ) (ha : |a| ≤ ((N:ℝ)^k)^3) : ‖∑ p ∈ T, f p * E a (m p)‖ ≤ R := by
    have he : (∑ p ∈ T, f p * E a (m p)) =
        E a d * ∑ p ∈ T, (wf w p : ℂ) * z χ (t+a) (m p / d) := by
      rw [mul_sum]
      exact sum_congr rfl fun p hp => shift χ a t hd (hmem p hp).1 (mem_filter.mp hp).2 _
    rw [he, norm_mul, E, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (hbare (t+a)).trans ?_
    have h₀ := (g_pair (t+a) hN).2
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (zero_le_one.trans (hl.1.trans h₀))
      (scale k hk N hN t a ha) _) (pow_nonneg (zero_le_one.trans (hl.1.trans h₀)) _) (by positivity)
  have hcut := sep N hN T f X R hX hXN hsize hmem hR hbnd
  rw [show T.filter (fun p => (m p:ℝ) ≤ X) =
    (Fintype.piFinset b).filter (fun p => d ∣ m p ∧ (m p : ℝ) ≤ X) by unfold T; rw [filter_filter]] at hcut
  refine hcut.trans ?_
  calc
    _ ≤ C * G N t * R := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl.2 hC.le)
      (zero_le_one.trans hR)
    _ = _ := by unfold R; rw [mul_pow, pow_succ]; ring

end MT
end

open MT in
set_option maxHeartbeats 500000 in
theorem Conjectures.Goldbach.RoughMellinPrimeTuplesAfterDivisorExtraction : (by
  classical
  exact
    let E := fun (t x : ℝ) =>
      Complex.exp (((-t * Real.log x : ℝ) : ℂ) * Complex.I)
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ (N q v d : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      16 ≤ N → q ≤ N → 1 ≤ v → v ≤ N → 1 ≤ d → d ≤ N → χ ≠ 1 →
      ∀ (X t : ℝ) (l u : Fin k → ℝ) (j : Fin k → ℕ) (S : Fin k → Finset ℕ),
      2 ≤ X → X ≤ (N : ℝ) →
      (∀ i, 2 ≤ l i ∧ l i ≤ u i ∧ u i ≤ (N : ℝ) ∧ (S i).card ≤ k) →
      let L := Real.log N
      let B := fun i : Fin k => (Finset.Icc 2 N).filter (fun p : ℕ =>
        Nat.Prime p ∧ p.Coprime v ∧ p ∉ S i ∧ l i ≤ (p : ℝ) ∧ (p : ℝ) ≤ u i)
      let m := fun p : Fin k → ℕ => ∏ i, p i
      let h := fun p : Fin k → ℕ => m p / d
      let T := (Fintype.piFinset B).filter (fun p : Fin k → ℕ =>
        d ∣ m p ∧ (m p : ℝ) ≤ X)
      ‖∑ p ∈ T, χ (h p : ZMod q) *
        ((∏ i, (Real.log (p i) / L) ^ (1 + j i) : ℝ) : ℂ) *
        E t (h p : ℝ) / (Real.sqrt (h p : ℝ) : ℂ)‖ ≤
        C * Real.log ((N : ℝ) * (3 + |t|)) ^ (4 * k + 1)) := by
  intro E₁ k hk
  obtain ⟨D,hD,hd⟩ := MT.bare k hk
  obtain ⟨C,hC,hcut⟩ := cut_bound k hk D (zero_lt_one.trans_le hD)
  refine ⟨C,hC,?_⟩
  intro N q v d _ χ hN hq hv hv' hd₁ _ hχ X t l u j S hX hXN hB L₁ B₁ m₁ h₁ T
  let w := fun i => W N (j i)
  have hsub (i : Fin k) : B₁ i ⊆ Finset.Icc 2 N := Finset.filter_subset _ _
  have hw (i : Fin k) (p : ℕ) (hp : p ∈ B₁ i) : |w i p| ≤ 1 :=
    wsmall _ (Finset.mem_filter.mp hp).2.1 (Finset.mem_Icc.mp (hsub i hp)).2
  have h := hcut N q d χ hN hd₁ X t B₁ w hX hXN hsub hw
    (fun v' => hd N q v d χ hN hq hv hv' hd₁ hχ v' l u j S hB)
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  refine Finset.sum_congr rfl fun p _ => ?_
  change χ ((m p/d:ℕ) : ZMod q) * (wf w p:ℂ) * E t (m p/d:ℕ) /
      (Real.sqrt (m p/d:ℕ):ℂ) = (wf w p:ℂ) * z χ t (m p/d)
  unfold z
  ring
end
