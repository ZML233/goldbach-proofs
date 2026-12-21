import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Squarefree
import Mathlib
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Count.Basic -/
section
namespace SpectralChen

def Partner (m : ℕ) : Prop := m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * r

def Represents (N : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p < N ∧ Partner (N - p)

def EventuallyChen : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → Represents N

def GlobalChen : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even N → Represents N

theorem represents_iff {N : ℕ} : Represents N ↔
    ∃ p : ℕ, p.Prime ∧ ((∃ q : ℕ, q.Prime ∧ N = p + q) ∨
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ N = p + q * r) := by
  constructor
  · rintro ⟨p, hp, hpn, h | ⟨q, r, hq, hr, h⟩⟩
    · exact ⟨p, hp, .inl ⟨_, h, by omega⟩⟩
    · exact ⟨p, hp, .inr ⟨q, r, hq, hr, by omega⟩⟩
  · rintro ⟨p, hp, ⟨q, hq, h⟩ | ⟨q, r, hq, hr, h⟩⟩
    · exact ⟨p, hp, by have := hq.pos; omega, .inl (by simpa [h] using hq)⟩
    · have hpos := Nat.mul_pos hq.pos hr.pos
      exact ⟨p, hp, by omega, .inr ⟨q, r, hq, hr, by omega⟩⟩

end SpectralChen
end

/- SpectralChen.Count.FactorCount -/
section
namespace SpectralChen

theorem prime_iff_length {n : ℕ} : n.Prime ↔ n.primeFactorsList.length = 1 := by
  refine ⟨fun hp => by simp [Nat.primeFactorsList_prime hp], fun h => ?_⟩
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have hp' := Nat.prime_of_mem_primeFactorsList (n := n) (p := p) (by simp [hp])
  have he : p = n := by simpa [hp] using Nat.prod_primeFactorsList hn
  exact he ▸ hp'

theorem semiprime_iff_length {n : ℕ} :
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n = q * r) ↔ n.primeFactorsList.length = 2 := by
  constructor
  · rintro ⟨q, r, hq, hr, rfl⟩
    simpa [Nat.primeFactorsList_prime hq, Nat.primeFactorsList_prime hr] using
      (Nat.perm_primeFactorsList_mul hq.ne_zero hr.ne_zero).length_eq
  · intro h
    have hn : n ≠ 0 := by rintro rfl; simp at h
    obtain ⟨q, r, he⟩ : ∃ q r, n.primeFactorsList = [q, r] :=
      ⟨_, _, List.eq_getElem_of_length_eq_two n.primeFactorsList h⟩
    exact ⟨q, r, Nat.prime_of_mem_primeFactorsList (n := n) (by simp [he]),
      Nat.prime_of_mem_primeFactorsList (n := n) (by simp [he]),
      by simpa [he] using (Nat.prod_primeFactorsList hn).symm⟩

theorem partner_iff_length {n : ℕ} (hn : 1 < n) :
    Partner n ↔ n.primeFactorsList.length ≤ 2 := by
  rw [Partner, prime_iff_length, semiprime_iff_length]
  have he := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil n).mpr hn)
  omega

end SpectralChen
end

/- SpectralChen.Count.Intervals -/
section
noncomputable section
namespace SpectralChen.Intervals
open Finset

theorem step {s i D U V W : ℝ} (hs : 0 ≤ s) (hi : 0 ≤ i)
    (hd : D ≤ s) (hu : s ≤ U) (hv : V ≤ s) (hw : s ≤ W) :
    D - i*W ≤ s*(1-i) ∧ s*(1-i) ≤ U - i*V ∧ s*(1-i) ≤ U := by
  have h₁ := mul_le_mul_of_nonneg_left hw hi
  have h₂ := mul_le_mul_of_nonneg_left hv hi
  have h₃ := mul_nonneg hi hs
  constructor
  · linarith only [hd,h₁]
  constructor
  · linarith only [hu,h₂]
  · linarith only [hu,h₃]

theorem compensate {s t D U P J : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ P) (hj : 0 ≤ J)
    (hd : D ≤ s) (hu : s ≤ U) (ht : P-J ≤ t) (ht' : t ≤ P) :
    D*P-U*J ≤ s*t ∧ s*t ≤ U*P := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hd hp, mul_le_mul_of_nonneg_right hu hj,
      mul_le_mul_of_nonneg_left ht hs]
  · exact (mul_le_mul_of_nonneg_left ht' hs).trans (mul_le_mul_of_nonneg_right hu hp)

theorem delete_pair {x y a b v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hb : v*a ≤ b) :
    v*a*|x-y| ≤ a*|x| + b*|y| := by
  calc
    _ ≤ v*a*(|x|+|y|) := mul_le_mul_of_nonneg_left (abs_sub x y) (mul_nonneg hv ha)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ha hv') (abs_nonneg x))
        (mul_le_mul_of_nonneg_right hb (abs_nonneg y))

def medium (y : ℝ) : List ℕ → ℕ
  | [] => 0
  | p :: rest => if (p : ℝ) ≤ y then medium y rest + 1 else medium y rest

private theorem lower_product {z y : ℝ} (hz : 1 ≤ z) (hy : z ≤ y)
    (l : List ℕ) (hr : ∀ p ∈ l, z ≤ (p : ℝ)) :
    medium y l ≤ l.length ∧
    z ^ medium y l * y ^ (l.length - medium y l) ≤ (l.prod : ℝ) := by
  have hz0 : 0 ≤ z := by linarith
  have hy0 : 0 ≤ y := hz0.trans hy
  induction l with
  | nil => simp [medium]
  | cons p l ih =>
    obtain ⟨hl,hp⟩ := ih (fun q h => hr q (by simp [h]))
    have hs := hr p (by simp)
    simp only [medium, List.length_cons, List.prod_cons, Nat.cast_mul]
    split
    · refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_add_right, pow_succ]
      calc
        _ = z*(z^medium y l * y^(l.length-medium y l)) := by ring
        _ ≤ _ := mul_le_mul hs hp (by positivity) (by positivity)
    · rename_i h
      refine ⟨by omega, ?_⟩
      rw [show l.length + 1 - medium y l = l.length - medium y l + 1 by omega, pow_succ]
      calc
        _ = y*(z^medium y l * y^(l.length-medium y l)) := by ring
        _ ≤ _ := mul_le_mul (le_of_not_ge h) hp (by positivity) (by positivity)

theorem four_factors {m : ℕ} {z y : ℝ} (hz : 1 ≤ z) (hy : z ≤ y)
    (hm : 1 < m) (hcut : (m : ℝ) < z * y^3)
    (hr : ∀ p ∈ m.primeFactorsList, z ≤ (p : ℝ))
    (hl : 4 ≤ m.primeFactorsList.length) : 2 ≤ medium y m.primeFactorsList := by
  obtain ⟨_,hp⟩ := lower_product hz hy _ hr
  rw [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at hp
  have hy1 := hz.trans hy
  by_contra! h
  apply hcut.not_ge
  refine le_trans ?_ hp
  by_cases h0 : medium y m.primeFactorsList = 0
  · rw [h0, pow_zero, one_mul, Nat.sub_zero]
    calc
      _ ≤ y*y^3 := mul_le_mul_of_nonneg_right hy (by positivity)
      _ = y^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hy1 hl
  · rw [show medium y m.primeFactorsList = 1 by omega, pow_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by omega)) (by positivity)

structure Sample (N : ℕ) where
  rows : Finset ℕ
  wt : ℕ → ℝ
  ordinary : ℕ → ℕ
  extra : ℕ → ℕ
  primes : ∀ t ∈ rows, t.Prime ∧ t < N
  wt_nonneg : ∀ t ∈ rows, 0 ≤ wt t
  z : ℝ
  y : ℝ
  cutoffs : 1 ≤ z ∧ z ≤ y ∧ (N : ℝ) ≤ z*y^3
  rough : ∀ t ∈ rows, 2 ≤ extra t ∨
    (1 < N-t ∧ ∀ p ∈ (N-t).primeFactorsList, z ≤ (p : ℝ))
  marked : ∀ t ∈ rows, ordinary t + extra t < 2 →
    medium y (N-t).primeFactorsList ≤ ordinary t
  triples : ∀ t ∈ rows, (N-t).primeFactorsList.length = 3 → 2 ≤ ordinary t + extra t

namespace Sample
variable {N : ℕ} (s : Sample N)

def mass := ∑ t ∈ s.rows, s.wt t
def debit := ∑ t ∈ s.rows, s.wt t * s.ordinary t / 2
def charge := ∑ t ∈ s.rows, s.wt t * s.extra t / 2

theorem represents (h : s.debit + s.charge < s.mass) : Represents N := by
  by_contra hn
  apply h.not_ge
  unfold mass debit charge
  rw [← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have hbad : ¬Partner (N-t) := fun hm =>
    hn ⟨t, (s.primes t ht).1, (s.primes t ht).2, hm⟩
  have hi : 2 ≤ s.ordinary t + s.extra t := by
    by_contra! hlow
    obtain hh | ⟨hm,hr⟩ := s.rough t ht
    · omega
    rw [partner_iff_length hm] at hbad
    have hthree := s.triples t ht
    have hfour : 4 ≤ (N-t).primeFactorsList.length := by omega
    obtain ⟨hz,hy,hsize⟩ := s.cutoffs
    have ht0 := (s.primes t ht).1.pos
    have hcut : ((N-t : ℕ) : ℝ) < s.z*s.y^3 :=
      lt_of_lt_of_le (by exact_mod_cast (show N-t < N by omega)) hsize
    have hmany := four_factors hz hy hm hcut hr hfour
    have hmark := s.marked t ht hlow
    omega
  have hr : (2 : ℝ) ≤ (s.ordinary t : ℝ) + s.extra t := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_left hr (s.wt_nonneg t ht)]

end Sample
end SpectralChen.Intervals
end
end

/- SpectralChen.Count.GlobalRows -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows

open Finset

inductive Window where
  | first | quadratic | triangular | tail
  deriving DecidableEq

variable {N m t p : ℕ} {z y : ℝ} {w : Window}

def rows (w : Window) (N : ℕ) (z : ℝ) : Finset ℕ :=
  (range N).filter fun t => t.Prime ∧ t.Coprime N ∧
    (w = .first → 53 < t) ∧ (w ≠ .tail → 1 < N-t) ∧
    ∀ p ∈ (N-t).primeFactors, z < (p : ℝ)

theorem mem_rows : t ∈ rows w N z ↔ t < N ∧ t.Prime ∧ t.Coprime N ∧
    (w = .first → 53 < t) ∧ (w ≠ .tail → 1 < N-t) ∧
    ∀ p ∈ (N-t).primeFactors, z < (p : ℝ) := by
  simp only [rows, mem_filter, mem_range]

def weight (w : Window) (N t : ℕ) : ℝ :=
  match w with
  | .first | .quadratic => Real.log t * ((t : ℝ)/N) * (1 - (t : ℝ)/N)
  | .triangular => Real.log t * (1 - (t : ℝ)/N)
  | .tail => 1

theorem weight_nonneg (h : t ∈ rows w N z) : 0 ≤ weight w N t := by
  obtain ⟨ht, hp, -⟩ := mem_rows.mp h
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ t)
  have hu : 0 ≤ 1 - (t : ℝ)/N := sub_nonneg.mpr
    ((div_le_one hn).mpr (by exact_mod_cast ht.le))
  cases w <;> simp only [weight] <;> positivity

def outer (N : ℕ) (z : ℝ) :=
  (range N).filter fun p : ℕ => p.Prime ∧ z < (p : ℝ)

def band (N : ℕ) (z y : ℝ) :=
  (outer N z).filter fun p : ℕ => (p : ℝ) ≤ y

def hits (s : Finset ℕ) (d : ℕ → ℕ) (m : ℕ) :=
  (s.filter fun p : ℕ => d p ∣ m).card

def sq (p : ℕ) := p^2

def ordinary (w : Window) (N : ℕ) (z y : ℝ) (m : ℕ) :=
  hits (band N z y) id m +
    match w with
    | .first => hits (band N z y) sq m + 2 * hits (outer N y) sq m
    | .quadratic | .triangular => 2 * hits (outer N z) sq m
    | .tail => 0

def triples (y : ℝ) (m : ℕ) : ℕ :=
  if Squarefree m ∧ m.primeFactorsList.length = 3
    then 2 - medium y m.primeFactorsList else 0

def loss (w : Window) (m : ℕ) : ℕ :=
  if w = .tail ∧ (m = 1 ∨ ¬ Squarefree m) then 2 else 0

def extra (w : Window) (y : ℝ) (m : ℕ) := triples y m + loss w m

private theorem card_medium (l : List ℕ) (hl : l.Nodup) :
    (l.toFinset.filter fun p : ℕ => (p : ℝ) ≤ y).card = medium y l := by
  induction l with
  | nil => simp [medium]
  | cons p l ih =>
    obtain ⟨hn, hl⟩ := List.nodup_cons.mp hl
    have hn' : p ∉ l.toFinset.filter (fun q : ℕ => (q : ℝ) ≤ y) := by simp [hn]
    by_cases hp : (p : ℝ) ≤ y
    · simp only [List.toFinset_cons, filter_insert, hp, ite_true, card_insert_of_notMem hn',
        medium, ih hl]
    · simp only [List.toFinset_cons, filter_insert, hp, ite_false, medium, ih hl]

theorem count_medium (h : t ∈ rows w N z) (hs : Squarefree (N-t)) :
    hits (band N z y) id (N-t) = medium y (N-t).primeFactorsList := by
  obtain ⟨ht, hp, _, _, _, hr⟩ := mem_rows.mp h
  rw [← card_medium _ hs.nodup_primeFactorsList, Nat.toFinset_factors]
  unfold hits
  congr 1
  ext p
  simp only [band, outer, mem_filter, mem_range, id_eq]
  constructor
  · rintro ⟨⟨⟨-, hq, -⟩, hy⟩, hd⟩
    exact ⟨hq.mem_primeFactors hd (by omega), hy⟩
  · rintro ⟨hm, hy⟩
    have hp' := hp.pos
    exact ⟨⟨⟨lt_of_le_of_lt (Nat.le_of_mem_primeFactors hm) (by omega),
      Nat.prime_of_mem_primeFactors hm, hr p hm⟩, hy⟩, Nat.dvd_of_mem_primeFactors hm⟩

private theorem hit_pos {s : Finset ℕ} {d : ℕ → ℕ} (hp : p ∈ s) (hd : d p ∣ m) :
    0 < hits s d m := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hd⟩⟩

theorem repeated (h : t ∈ rows w N z) (hs : ¬ Squarefree (N-t)) :
    2 ≤ ordinary w N z y (N-t) + extra w y (N-t) := by
  obtain ⟨ht, hp, _, _, _, hr⟩ := mem_rows.mp h
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p, hq, hd⟩ := hs
  have hm := hq.mem_primeFactors (dvd_trans (dvd_mul_right p p) hd) (by omega : N-t ≠ 0)
  have ht' := hp.pos
  have hlt : p < N := lt_of_le_of_lt (Nat.le_of_mem_primeFactors hm) (by omega)
  have ho : p ∈ outer N z := mem_filter.mpr ⟨mem_range.mpr hlt, hq, hr p hm⟩
  have hs : sq p ∣ N-t := by simpa [sq, pow_two] using hd
  have h1 := hit_pos ho hs
  unfold ordinary extra loss
  cases w with
  | first =>
    by_cases hy : (p : ℝ) ≤ y
    · have hb : p ∈ band N z y := mem_filter.mpr ⟨ho, hy⟩
      have h2 := hit_pos hb hs
      have h3 := hit_pos (d := id) hb (Nat.dvd_of_mem_primeFactors hm)
      simp only
      omega
    · have h2 := hit_pos (show p ∈ outer N y from
        mem_filter.mpr ⟨mem_range.mpr hlt, hq, not_le.mp hy⟩) hs
      simp only
      omega
  | quadratic | triangular => simp only; omega
  | tail =>
    have bad : ¬ Squarefree (N-t) :=
      fun hsf => Nat.squarefree_iff_prime_squarefree.mp hsf p hq hd
    simp [bad]
    omega

theorem admissible (h : t ∈ rows w N z)
    (hl : ordinary w N z y (N-t) + extra w y (N-t) < 2) :
    1 < N-t ∧ Squarefree (N-t) ∧
      medium y (N-t).primeFactorsList ≤ ordinary w N z y (N-t) := by
  have hs : Squarefree (N-t) := by
    by_contra hc
    exact hl.not_ge (repeated h hc)
  refine ⟨?_, hs, ?_⟩
  · by_cases hw : w = .tail
    · have h1 : N-t ≠ 1 := by
        intro h1
        simp [extra, loss, hw, h1] at hl
        omega
      have := (mem_rows.mp h).1
      omega
    · exact (mem_rows.mp h).2.2.2.2.1 hw
  · rw [← count_medium h hs]
    exact Nat.le_add_right _ _

theorem three (h : t ∈ rows w N z) (h3 : (N-t).primeFactorsList.length = 3) :
    2 ≤ ordinary w N z y (N-t) + extra w y (N-t) := by
  by_contra! hbad
  obtain ⟨-, hs, hc⟩ := admissible h hbad
  rw [extra, triples, ite_eq_left ⟨hs,h3⟩] at hbad
  omega

def sample (w : Window) (N : ℕ) (z y : ℝ)
    (cutoffs : 1 ≤ z ∧ z ≤ y ∧ (N : ℝ) ≤ z*y^3) : Sample N where
  rows := rows w N z
  wt := weight w N
  ordinary := fun t => ordinary w N z y (N-t)
  extra := fun t => extra w y (N-t)
  primes := fun _ ht => ⟨(mem_rows.mp ht).2.1, (mem_rows.mp ht).1⟩
  wt_nonneg := fun _ ht => weight_nonneg ht
  z := z
  y := y
  cutoffs := cutoffs
  rough := by
    intro t ht
    obtain ⟨h, _, _, _, hn, hr⟩ := mem_rows.mp ht
    by_cases hm : 1 < N-t
    · exact Or.inr ⟨hm, fun p hp => (hr p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)).le⟩
    · have hw : w = .tail := by by_contra h'; exact hm (hn h')
      have he : N-t = 1 := by omega
      left
      simp [extra, loss, hw, he]
  marked := fun _ ht h => (admissible ht h).2.2
  triples := fun _ ht => three ht

def good (m : ℕ) := Partner m ∧ Squarefree m

theorem positive_row (hc : 1 ≤ z ∧ z ≤ y ∧ (N : ℝ) ≤ z*y^3)
    (h : t ∈ rows w N z) (hl : ordinary w N z y (N-t) + extra w y (N-t) < 2) :
    good (N-t) := by
  obtain ⟨hm, hs, hd⟩ := admissible h hl
  obtain ⟨ht, hp, _, _, _, hr⟩ := mem_rows.mp h
  refine ⟨(partner_iff_length hm).mpr ?_, hs⟩
  have h3 : (N-t).primeFactorsList.length ≠ 3 := fun he => hl.not_ge (three h he)
  by_contra! hx
  have ht' := hp.pos
  have hm' : ((N-t : ℕ) : ℝ) < z*y^3 :=
    lt_of_lt_of_le (by exact_mod_cast (show N-t < N by omega)) hc.2.2
  have h4 := four_factors hc.1 hc.2.1 hm hm'
    (fun p hp => (hr p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)).le)
    (by omega)
  omega

open scoped Classical in
def representationWeight (w : Window) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ t ∈ rows w N z, if good (N-t) then weight w N t else 0

theorem quantitative (hc : 1 ≤ z ∧ z ≤ y ∧ (N : ℝ) ≤ z*y^3) :
    (sample w N z y hc).mass - (sample w N z y hc).debit -
      (sample w N z y hc).charge ≤ representationWeight w N z := by
  classical
  simp only [Sample.mass, Sample.debit, Sample.charge, representationWeight, sample,
    ← sum_sub_distrib]
  refine sum_le_sum fun t ht => ?_
  have h := weight_nonneg ht
  split
  · exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
  · rename_i hbad
    have h2 : 2 ≤ ordinary w N z y (N-t) + extra w y (N-t) :=
      le_of_not_gt fun hx => hbad (positive_row hc ht hx)
    have he : (2 : ℝ) ≤ (ordinary w N z y (N-t) : ℝ) + extra w y (N-t) := by
      exact_mod_cast h2
    linarith only [mul_le_mul_of_nonneg_left he h]

def S (w : Window) (N : ℕ) (z : ℝ) (d : ℕ) : ℝ :=
  ∑ t ∈ rows w N z, if d ∣ N-t then weight w N t else 0

def debit (w : Window) (N : ℕ) (z y : ℝ) : ℝ :=
  (∑ q ∈ band N z y, S w N z q) / 2 +
    match w with
    | .first => (∑ q ∈ band N z y, S w N z (sq q)) / 2 +
        ∑ q ∈ outer N y, S w N z (sq q)
    | .quadratic | .triangular => ∑ q ∈ outer N z, S w N z (sq q)
    | .tail => 0

def tripleWeight (w : Window) (N : ℕ) (z y : ℝ) : ℝ :=
  ∑ t ∈ rows w N z, weight w N t * triples y (N-t) / 2

def exceptions (N : ℕ) (z : ℝ) : ℕ :=
  ((rows .tail N z).filter (fun t => N-t = 1 ∨ ¬ Squarefree (N-t))).card

def correction (w : Window) (N : ℕ) (z y : ℝ) : ℝ :=
  tripleWeight w N z y + if w = .tail then (exceptions N z : ℝ) else 0

theorem sum_S (w : Window) (N : ℕ) (z : ℝ) (s : Finset ℕ) (d : ℕ → ℕ) :
    (∑ q ∈ s, S w N z (d q)) =
    ∑ t ∈ rows w N z, weight w N t * hits s d (N-t) := by
  unfold S hits
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_boole, mul_sum]
  simp

variable (hc : 1 ≤ z ∧ z ≤ y ∧ (N : ℝ) ≤ z*y^3)

theorem mass_eq : (sample w N z y hc).mass = S w N z 1 := by
  simp [sample, Sample.mass, S]

theorem debit_eq : (sample w N z y hc).debit = debit w N z y := by
  have h1 := sum_S w N z (band N z y) id
  simp only [id_eq] at h1
  unfold Sample.debit debit
  rw [h1]
  cases w <;>
    simp only [sample, ordinary, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      sum_S, add_zero, div_eq_mul_inv, sum_mul, ← sum_add_distrib] <;>
    refine sum_congr rfl (fun t _ => ?_) <;> ring

theorem charge_eq : (sample w N z y hc).charge = correction w N z y := by
  simp only [sample, Sample.charge, correction, extra, Nat.cast_add, mul_add, add_div,
    sum_add_distrib, tripleWeight]
  congr 1
  by_cases h : w = .tail
  · subst w
    unfold exceptions
    rw [ite_eq_left rfl, ← sum_boole]
    refine sum_congr rfl fun t _ => ?_
    simp only [weight, loss, true_and, one_mul]
    split <;> norm_num
  · simp [loss, h]

theorem comparison (hc : 1 ≤ z ∧ z ≤ y ∧ (N : ℝ) ≤ z*y^3) :
    S w N z 1 - debit w N z y - correction w N z y ≤ representationWeight w N z := by
  simpa only [mass_eq, debit_eq, charge_eq] using quantitative (w := w) hc

theorem good_imp (h : good m) :
    m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q*r := by
  obtain ⟨hp | ⟨q,r,hq,hr,hm⟩, hs⟩ := h
  · exact Or.inl hp
  · refine Or.inr ⟨q,r,hq,hr,?_,hm⟩
    rintro rfl
    exact Nat.squarefree_iff_prime_squarefree.mp hs q hq (dvd_of_eq hm.symm)

theorem exists_good (h : 0 < representationWeight w N z) :
    ∃ t ∈ rows w N z, good (N-t) := by
  classical
  by_contra! hn
  have hz : representationWeight w N z = 0 :=
    sum_eq_zero fun t ht => ite_eq_right (hn t ht)
  exact h.ne hz.symm

end SpectralChen.Intervals.Rows
end
end

/- SpectralChen.Count.GlobalCoverage -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows

open Finset
variable {N : ℕ} {w : Window} {z y : ℝ}

def V (N : ℕ) (z : ℝ) : ℝ :=
  ∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N),
    (1 - 1 / ((p : ℝ) - 1))

theorem V_pos (N : ℕ) (z : ℝ) : 0 < V N z := by
  refine prod_pos fun p hp => ?_
  have h : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.2.1
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p - 1)).mpr (by linarith))

def primeRows (N : ℕ) := (range N).filter (fun p => p.Prime ∧ p.Coprime N)

theorem primeRows_pos (hn : 4 ≤ N) : 0 < (primeRows N).card := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : N-1 ≠ 1)
  have hl := Nat.le_of_dvd (by omega : 0 < N-1) hd
  have hc : (N-1).Coprime N :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ N)).mpr (Nat.coprime_one_left _)
  exact card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hc.of_dvd_left hd⟩⟩

def B (w : Window) (N : ℕ) (z : ℝ) : ℝ :=
  match w with
  | .first | .quadratic => (N : ℝ) * V N z / 6
  | .triangular => (N : ℝ) * V N z / 2
  | .tail => (primeRows N).card * V N z

theorem B_pos (hn : 4 ≤ N) (w : Window) (z : ℝ) : 0 < B w N z := by
  have h : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp := primeRows_pos hn
  have hv := V_pos N z
  cases w <;> simp only [B] <;> positivity

theorem cutoffs_of_log {u v : ℝ} (hn : 4 ≤ N) (hu : 0 ≤ u) (hv : u ≤ v)
    (hl : Real.log N ≤ u + 3*v) :
    1 ≤ Real.exp u ∧ Real.exp u ≤ Real.exp v ∧
      (N : ℝ) ≤ Real.exp u * Real.exp v ^ 3 := by
  refine ⟨Real.one_le_exp_iff.mpr hu, Real.exp_le_exp.mpr hv, ?_⟩
  have h := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (by exact_mod_cast (show 0 < N by omega)), Real.exp_add,
    show (3:ℝ)*v = (↑(3:ℕ) : ℝ)*v by norm_num, Real.exp_nat_mul] at h
  exact h

def firstZ := Real.exp (65/16)
def firstY := Real.exp (243/16)
def tailZ (N : ℕ) := Real.exp (0.089 * Real.log N)
def tailY (N : ℕ) := Real.exp (Real.log N / 3)

theorem cut_first (hn : 4 ≤ N) (h : Real.log N ≤ 43) :
    1 ≤ firstZ ∧ firstZ ≤ firstY ∧ (N : ℝ) ≤ firstZ * firstY ^ 3 :=
  cutoffs_of_log hn (by norm_num) (by norm_num) (by linarith)

theorem cut_tail (hn : 4 ≤ N) :
    1 ≤ tailZ N ∧ tailZ N ≤ tailY N ∧ (N : ℝ) ≤ tailZ N * tailY N ^ 3 := by
  have h := Real.log_natCast_nonneg N
  exact cutoffs_of_log hn (by linarith) (by linarith) (by linarith)

end SpectralChen.Intervals.Rows
end
end

/- SpectralChen.Count.GlobalTriples -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows

open Finset
open scoped Classical

variable {m q r s N t : ℕ} {y z : ℝ} {w : Window}

def OrderedTriple (m q r s : ℕ) : Prop :=
  q.Prime ∧ r.Prime ∧ s.Prime ∧ q < r ∧ r < s ∧ m = q*r*s

theorem OrderedTriple.factors (h : OrderedTriple m q r s) :
    m.primeFactorsList = [q,r,s] := by
  obtain ⟨hq,hr,hs,hqr,hrs,he⟩ := h
  have hp : List.Perm [q,r,s] m.primeFactorsList := by
    apply Nat.primeFactorsList_unique
    · simp [he,mul_assoc]
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl | rfl <;> assumption
  exact (hp.eq_of_pairwise'
    (by simp [hqr.le, hrs.le, (hqr.trans hrs).le])
    (Nat.primeFactorsList_sorted m).pairwise).symm

theorem triple_iff :
    Squarefree m ∧ m.primeFactorsList.length = 3 ↔ ∃ q r s, OrderedTriple m q r s := by
  constructor
  · rintro ⟨hs,h3⟩
    obtain ⟨q,r,s,he⟩ : ∃ q r s, m.primeFactorsList = [q,r,s] := by
      generalize m.primeFactorsList = l at *
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | l⟩⟩⟩ <;> simp_all
    have hsort := ((Nat.primeFactorsList_sorted m).sortedLT_of_nodup
      hs.nodup_primeFactorsList).pairwise
    rw [he] at hsort
    simp at hsort
    exact ⟨q,r,s, Nat.prime_of_mem_primeFactorsList (n := m) (by simp [he]),
      Nat.prime_of_mem_primeFactorsList (n := m) (by simp [he]),
      Nat.prime_of_mem_primeFactorsList (n := m) (by simp [he]), by tauto, by tauto,
      by simpa [he,mul_assoc] using (Nat.prod_primeFactorsList hs.ne_zero).symm⟩
  · rintro ⟨q,r,s,h⟩
    have he := h.factors
    have hm : m ≠ 0 := by rintro rfl; simp at he
    obtain ⟨-, -, -, hqr, hrs, -⟩ := h
    rw [Nat.squarefree_iff_nodup_primeFactorsList hm, he]
    simp [hqr.ne, hrs.ne, (hqr.trans hrs).ne]

def NoMedium (m : ℕ) (y : ℝ) : Prop :=
  ∃ q r s, OrderedTriple m q r s ∧ y < q

def OneMedium (m : ℕ) (y : ℝ) : Prop :=
  ∃ q r s, OrderedTriple m q r s ∧ (q : ℝ) ≤ y ∧ y < r

private theorem medium_three (h : OrderedTriple m q r s) (y : ℝ) :
    (medium y m.primeFactorsList = 0 ↔ y < q) ∧
    (medium y m.primeFactorsList = 1 ↔ (q : ℝ) ≤ y ∧ y < r) := by
  rw [h.factors]
  obtain ⟨-, -, -, hqr, hrs, -⟩ := h
  have hqr' : (q : ℝ) < r := by exact_mod_cast hqr
  have hrs' : (r : ℝ) < s := by exact_mod_cast hrs
  by_cases hq : (q : ℝ) ≤ y
  · by_cases hr : (r : ℝ) ≤ y
    · by_cases hs : (s : ℝ) ≤ y <;> simp [medium,hq,hr,hs,not_lt.mpr hq,not_lt.mpr hr]
    · simp [medium, hq, hr, not_lt.mpr hq, not_le.mp hr,
        not_le.mpr ((not_le.mp hr).trans hrs')]
  · simp [medium, hq, not_le.mp hq, not_le.mpr ((not_le.mp hq).trans hqr'),
      not_le.mpr (((not_le.mp hq).trans hqr').trans hrs')]

theorem triples_eq (m : ℕ) (y : ℝ) :
    triples y m = (if NoMedium m y then 2 else 0) + (if OneMedium m y then 1 else 0) := by
  have ha : NoMedium m y ↔
      (Squarefree m ∧ m.primeFactorsList.length = 3) ∧ medium y m.primeFactorsList = 0 := by
    constructor
    · rintro ⟨q,r,s,h,hy⟩
      exact ⟨triple_iff.mpr ⟨q,r,s,h⟩, (medium_three h y).1.mpr hy⟩
    · rintro ⟨hm, hy⟩
      obtain ⟨q,r,s,h⟩ := triple_iff.mp hm
      exact ⟨q,r,s,h,(medium_three h y).1.mp hy⟩
  have hb : OneMedium m y ↔
      (Squarefree m ∧ m.primeFactorsList.length = 3) ∧ medium y m.primeFactorsList = 1 := by
    constructor
    · rintro ⟨q,r,s,h,hy⟩
      exact ⟨triple_iff.mpr ⟨q,r,s,h⟩, (medium_three h y).2.mpr hy⟩
    · rintro ⟨hm, hy⟩
      obtain ⟨q,r,s,h⟩ := triple_iff.mp hm
      exact ⟨q,r,s,h,(medium_three h y).2.mp hy⟩
  by_cases h : Squarefree m ∧ m.primeFactorsList.length = 3
  · simp only [triples,ha,hb,h,true_and,ite_true]
    split_ifs <;> omega
  · simp [triples,ha,hb,h]

def T₀ (w : Window) (N : ℕ) (z y : ℝ) :=
  ∑ t ∈ (rows w N z).filter (fun t => NoMedium (N-t) y), weight w N t

def T₁ (w : Window) (N : ℕ) (z y : ℝ) :=
  ∑ t ∈ (rows w N z).filter (fun t => OneMedium (N-t) y), weight w N t

theorem tripleWeight_eq (w : Window) (N : ℕ) (z y : ℝ) :
    tripleWeight w N z y = T₀ w N z y + T₁ w N z y / 2 := by
  unfold tripleWeight T₀ T₁
  rw [sum_filter,sum_filter, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [triples_eq]
  split_ifs <;> push_cast <;> ring

theorem no_medium_empty (hy : 1 ≤ y) (hn : (N : ℝ) ≤ y^3) :
    T₀ w N z y = 0 := by
  apply sum_eq_zero
  intro t ht
  obtain ⟨h,q,r,s,htr,hq⟩ := mem_filter.mp ht
  obtain ⟨hlt, hp, -⟩ := mem_rows.mp h
  obtain ⟨-, -, -, hqr, hrs, hm⟩ := htr
  have hr : y ≤ (r : ℝ) := hq.le.trans (by exact_mod_cast hqr.le)
  have hs : y ≤ (s : ℝ) := hr.trans (by exact_mod_cast hrs.le)
  have h₀ : 0 ≤ y := le_trans zero_le_one hy
  have h₁ := hp.pos
  have hmn : N-t < N := by omega
  rw [hm] at hmn
  have hm' : (q : ℝ)*r*s < N := by exact_mod_cast hmn
  have hb : y^3 ≤ (q : ℝ)*r*s := by
    rw [show y^3 = y*y*y by ring]
    exact mul_le_mul (mul_le_mul hq.le hr h₀ (by positivity)) hs
      h₀ (by positivity)
  exact (hm'.not_ge (hn.trans hb)).elim

theorem triple_first (hn : 4 ≤ N) (hl : Real.log N ≤ 43) :
    tripleWeight .first N firstZ firstY = T₁ .first N firstZ firstY / 2 := by
  have hh : (N : ℝ) ≤ firstY^3 := by
    simpa [firstY] using (cutoffs_of_log (u := 0) (v := 243/16) hn
      (by norm_num) (by norm_num) (by linarith)).2.2
  rw [tripleWeight_eq, no_medium_empty ((cut_first hn hl).1.trans (cut_first hn hl).2.1) hh,zero_add]

theorem tail_cube (hn : 4 ≤ N) : tailY N ^ 3 = (N : ℝ) := by
  unfold tailY
  rw [← Real.exp_nat_mul, show (↑(3:ℕ) : ℝ)*(Real.log N/3) = Real.log N by norm_num; ring]
  exact Real.exp_log (by exact_mod_cast (show 0 < N by omega))

theorem triple_tail (hn : 4 ≤ N) :
    tripleWeight .tail N (tailZ N) (tailY N) = T₁ .tail N (tailZ N) (tailY N) / 2 := by
  rw [tripleWeight_eq, no_medium_empty ((cut_tail hn).1.trans (cut_tail hn).2.1)
    (tail_cube hn).ge, zero_add]

theorem tail_cutoff_ne (hn : 4 ≤ N) (hc : m.Coprime N)
    (hp : q.Prime) (hd : q ∣ m) :
    (q : ℝ) ≠ tailZ N ∧ (q : ℝ) ≠ tailY N := by
  have hq : ¬ q ∣ N := fun hd' => hp.ne_one ((hc.of_dvd_left hd).eq_one_of_dvd hd')
  constructor
  · intro he
    have e : q^1000 = N^89 := by
      suffices (q : ℝ)^1000 = (N : ℝ)^89 by exact_mod_cast this
      rw [he, tailZ, ← Real.exp_nat_mul,
        show (↑(1000:ℕ) : ℝ)*(0.089 * Real.log N) = (↑(89:ℕ) : ℝ)*Real.log N by norm_num; ring,
        Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (show 0 < N by omega))]
    apply hq
    apply hp.dvd_of_dvd_pow (n := 89)
    rw [← e]
    exact dvd_pow_self _ (by decide)
  · intro he
    have e : q^3 = N := by
      suffices (q : ℝ)^3 = (N : ℝ) by exact_mod_cast this
      rw [he,tail_cube hn]
    exact hq (e ▸ (dvd_pow_self q (by decide : 3 ≠ 0)))

theorem switched (hn : 4 ≤ N) (ht : t ∈ rows .tail N (tailZ N))
    (h : OneMedium (N-t) (tailY N)) (hl : tailY N ≤ t) :
    ∃ q r s : ℕ, OrderedTriple (N-t) q r s ∧
      tailZ N < q ∧ (q : ℝ) < tailY N ∧ tailY N < r ∧
      q*r*s < N ∧ (q*r*s).Coprime N ∧
      ∀ p : ℕ, p.Prime → p ∣ N-q*r*s → p ∣ N ∨ tailY N ≤ p := by
  obtain ⟨hlt,hp,hc,_,_,hr⟩ := mem_rows.mp ht
  obtain ⟨q,r,s,htr,hq,hlarge⟩ := h
  refine ⟨q,r,s,htr,?_⟩
  obtain ⟨hq',_,_,_,_,hm⟩ := htr
  have hq'' : q ∣ N-t := by rw [hm,mul_assoc]; exact dvd_mul_right _ _
  have hmc := (Nat.coprime_self_sub_left hlt.le).mpr hc
  have hz := hr _ (hq'.mem_primeFactors hq'' (by omega))
  have hstrict := lt_of_le_of_ne hq (tail_cutoff_ne hn hmc hq' hq'').2
  have hp0 := hp.pos
  refine ⟨hz,hstrict,hlarge,by omega,by rwa [← hm],?_⟩
  intro p hpr hd
  rw [show N-q*r*s=t by omega] at hd
  rw [(Nat.prime_dvd_prime_iff_eq hpr hp).mp hd]
  exact Or.inr hl

end SpectralChen.Intervals.Rows
end
end

/- Chen.Count.Quantitative -/
section
noncomputable section
namespace SignedReflection
def solution (N : ℕ) := ∃ p : ℕ, p.Prime ∧
  ((∃ q : ℕ, q.Prime ∧ N = p+q) ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ N = p+q*r)

def allEven : Prop := ∀ N : ℕ, 2 < N → Even N → solution N

namespace Packets.High
open SpectralChen.Intervals.Rows

def BoundsAt (N : ℕ) (u v loss cost : ℝ) : Prop :=
  (1-loss) * B .first N u ≤ S .first N u 1 ∧
  debit .first N u v + tripleWeight .first N u v ≤ cost * B .first N u

def halfZ (N : ℕ) := Real.exp (0.089 * Real.log N)
def halfY (N : ℕ) := Real.exp (Real.log N / 3)

end Packets.High

namespace Packets.Early
theorem above {N : ℕ} (h : 21 < Real.log N) : 100000 < N := by
  have hp : 0 < (N : ℝ) := by
    by_cases h0 : N = 0
    · norm_num [h0] at h
    · exact_mod_cast Nat.pos_of_ne_zero h0
  have hm : (100000:ℝ) < Real.exp 21 := by
    rw [show (21:ℝ) = ↑(21:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num : (100000:ℝ) < 2^21)
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 21)
  have ht := hm.trans ((Real.lt_log_iff_exp_lt hp).mp h)
  exact_mod_cast ht
end Packets.Early

namespace Packets.Quantitative
open SpectralChen.Intervals.Rows
open Finset

open scoped Classical in

def representations (N : ℕ) : Finset ℕ :=
  (range N).filter fun t => t.Prime ∧ ((N-t).Prime ∨
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ N-t = q*r)

def Rstar (N : ℕ) : ℕ := (representations N).card

variable {N t : ℕ} {u v : ℝ}

theorem counted (ht : t ∈ rows .first N u) (hg : good (N-t)) :
    t ∈ representations N := by
  classical
  obtain ⟨hlt, hp, -⟩ := mem_rows.mp ht
  refine mem_filter.mpr ⟨mem_range.mpr hlt, hp, ?_⟩
  rcases good_imp hg with h | ⟨q, r, hq, hr, hne, hm⟩
  · exact Or.inl h
  · right
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨q, r, hq, hr, h, hm⟩
    · exact ⟨r, q, hr, hq, h, hm.trans (Nat.mul_comm q r)⟩

theorem weight_le (ht : t ∈ rows .first N u) :
    weight .first N t ≤ Real.log N / 4 := by
  obtain ⟨hlt, hp, -⟩ := mem_rows.mp ht
  have hlog := Real.log_le_log (by exact_mod_cast hp.pos : (0 : ℝ) < t)
    (by exact_mod_cast hlt.le : (t : ℝ) ≤ N)
  have h₀ := Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ t)
  simp only [weight]
  linarith only [hlog, mul_nonneg h₀ (sq_nonneg ((t : ℝ)/N - 1/2))]

theorem weight_card (N : ℕ) (u : ℝ) :
    representationWeight .first N u ≤ (Rstar N : ℝ) * (Real.log N / 4) := by
  classical
  let s := (rows .first N u).filter fun t => good (N-t)
  have hsub : s ⊆ representations N := by
    intro t ht
    obtain ⟨hr, hg⟩ := mem_filter.mp ht
    exact counted hr hg
  have hcard : (s.card : ℝ) ≤ Rstar N := by
    unfold Rstar
    exact_mod_cast card_le_card hsub
  rw [representationWeight, ← sum_filter]
  calc
    (∑ t ∈ s, weight .first N t) ≤ ∑ _t ∈ s, Real.log N / 4 :=
      sum_le_sum fun _t ht => weight_le (mem_filter.mp ht).1
    _ = (s.card : ℝ) * (Real.log N / 4) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (div_nonneg (Real.log_natCast_nonneg N)
      (by norm_num))

theorem numerical {n L density count : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hv : 42.28 / 25 ≤ density * L)
    (hw : 0.000970388 * (n * density / 6) ≤ count * (L / 4)) :
    n / (1000 * L^2) < count := by
  apply (div_lt_iff₀ (by positivity : 0 < 1000 * L^2)).mpr
  linarith only [hn, mul_le_mul_of_nonneg_right hw hL.le, mul_le_mul_of_nonneg_left hv hn.le]

end Packets.Quantitative
end SignedReflection
end
end

/- Chen.Count.OmegaCount -/
section
namespace SignedReflection
open Packets.Quantitative Finset
noncomputable section
open scoped Classical

def omegaLayer (N j : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ 2 ≤ N-p ∧ (N-p).primeFactorsList.length = j

def Rj (N j : ℕ) := (omegaLayer N j).card

def squarePartners (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ ∃ q : ℕ, q.Prime ∧ N-p = q^2

private theorem omega_one {n : ℕ} :
    (2 ≤ n ∧ n.primeFactorsList.length = 1) ↔ n.Prime := by
  constructor
  · rintro ⟨hn,hl⟩
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp hl
    have hq := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
    rw [hp,List.prod_singleton] at hq
    exact Nat.prime_of_mem_primeFactorsList (n:=n) (by rw [hp,hq]; simp)
  · intro hp
    exact ⟨hp.two_le,by rw [Nat.primeFactorsList_prime hp]; rfl⟩

private theorem omega_two {n : ℕ} :
    (2 ≤ n ∧ n.primeFactorsList.length = 2) ↔
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n = q*r := by
  constructor
  · rintro ⟨hn,hl⟩
    obtain ⟨q,r,he⟩ := List.length_eq_two.mp hl
    refine ⟨q,r,Nat.prime_of_mem_primeFactorsList (n:=n) (by rw [he];simp),
        Nat.prime_of_mem_primeFactorsList (n:=n) (by rw [he];simp),?_⟩
    have ht := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
    simpa [he] using ht.symm
  · rintro ⟨q,r,hq,hr,rfl⟩
    have hl := (Nat.perm_primeFactorsList_mul hq.ne_zero hr.ne_zero).length_eq
    refine ⟨hq.two_le.trans (Nat.le_mul_of_pos_right q hr.pos),?_⟩
    simpa [Nat.primeFactorsList_prime hq,Nat.primeFactorsList_prime hr] using hl

theorem omega_split (N : ℕ) :
    omegaLayer N 1 ∪ omegaLayer N 2 = representations N ∪ squarePartners N := by
  ext p
  simp only [omegaLayer,representations,squarePartners,mem_union,mem_filter,omega_one,omega_two]
  constructor
  · rintro (⟨hlt,hp,hs⟩|⟨hlt,hp,q,r,hq,hr,hqr⟩)
    · exact Or.inl ⟨hlt,hp,Or.inl hs⟩
    rcases lt_trichotomy q r with h|h|h
    · exact Or.inl ⟨hlt,hp,Or.inr ⟨q,r,hq,hr,h,hqr⟩⟩
    · exact Or.inr ⟨hlt,hp,r,hr,by rw [hqr,h,sq]⟩
    · exact Or.inl ⟨hlt,hp,Or.inr ⟨r,q,hr,hq,h,hqr.trans (Nat.mul_comm q r)⟩⟩
  · rintro (⟨hlt,hp,hs|⟨q,r,hq,hr,_,hqr⟩⟩|⟨hlt,hp,q,hq,hs⟩)
    · exact Or.inl ⟨hlt,hp,hs⟩
    · exact Or.inr ⟨hlt,hp,q,r,hq,hr,hqr⟩
    · exact Or.inr ⟨hlt,hp,q,q,hq,hq,by rw [hs,sq]⟩

theorem square_separate (N : ℕ) : Disjoint (representations N) (squarePartners N) := by
  apply disjoint_left.mpr
  intro p h h'
  obtain ⟨_,_,q,hq,hs⟩ := mem_filter.mp h'
  have h2 := (omega_two.mpr ⟨q,q,hq,hq,hs.trans (sq q)⟩).2
  rcases (mem_filter.mp h).2.2 with hp|⟨a,b,ha,hb,hab,he⟩
  · have h1 := (omega_one.mpr hp).2
    omega
  have ha' : a ∣ q^2 := by rw [←hs,he]; exact dvd_mul_right _ _
  have hb' : b ∣ q^2 := by rw [←hs,he]; exact dvd_mul_left _ _
  have ea := (Nat.prime_dvd_prime_iff_eq ha hq).mp (ha.dvd_of_dvd_pow ha')
  have eb := (Nat.prime_dvd_prime_iff_eq hb hq).mp (hb.dvd_of_dvd_pow hb')
  omega

theorem counts_exact (N : ℕ) :
    Rj N 1 + Rj N 2 = Rstar N + (squarePartners N).card := by
  have hd : Disjoint (omegaLayer N 1) (omegaLayer N 2) := by
    apply disjoint_left.mpr
    intro p hp hq
    have h1 := (mem_filter.mp hp).2.2.2
    have h2 := (mem_filter.mp hq).2.2.2
    omega
  unfold Rj Rstar
  rw [←card_union_of_disjoint hd,omega_split,card_union_of_disjoint (square_separate N)]

end
end SignedReflection
end

/- Chen.GRH.CriticalStrip -/
section
noncomputable section
namespace SignedReflection.Targets

def OnLine (F : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → F s = 0 → s.re = 1/2

def GRH : Prop :=
  OnLine riemannZeta ∧
    ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      χ.IsPrimitive → χ ≠ 1 → OnLine (DirichletCharacter.LFunction χ)

end SignedReflection.Targets
end
end

/- SpectralChen.Reflection.GlobalOrderedWindow -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered
open Finset Real

structure Cell where
  Z : ℝ
  Y : ℝ
  b : ℝ
  h : ℝ
  hpos : 0 < h
  bmin : 25 / 12 < b
  zy : Z ≤ Y

namespace Cell
variable (c : Cell)

def z := exp c.Z
def y := exp c.Y
def U := c.b - c.Z - c.Y
def Q := ⌊exp (c.b - 2*c.Y)⌋₊

def G (v : ℝ) : ℝ :=
  max 0 (min 1 (min ((v-c.Y+c.h)/c.h) ((c.U-v+c.h)/c.h)))

theorem G_bounds (v : ℝ) : 0 ≤ c.G v ∧ c.G v ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem plateau {v : ℝ} (hv : c.Y ≤ v) (hu : v ≤ c.U) : c.G v = 1 := by
  refine le_antisymm (c.G_bounds _).2 (le_max_of_le_right (le_min le_rfl (le_min ?_ ?_)))
  all_goals exact (le_div_iff₀ c.hpos).mpr (by linarith)

theorem bpos : 0 < c.b := by linarith [c.bmin]

def correction (x : ℝ) := x + x^2/2 + x^3/3 + x^4/4

def w (x : ℝ) := if 0 ≤ x ∧ x ≤ 1 then x*(1-x) else 0

def W (x : ℝ) := w x * (1 - correction x / c.b)

theorem W_bounds (x : ℝ) : 0 ≤ c.W x ∧ c.W x ≤ w x := by
  unfold W w
  split
  · rename_i hx
    obtain ⟨h0,h1⟩ := hx
    have hb : correction x ≤ c.b := by
      unfold correction
      linarith [pow_le_one₀ h0 h1 (n := 2), pow_le_one₀ h0 h1 (n := 3),
        pow_le_one₀ h0 h1 (n := 4), c.bmin]
    have hp : 0 ≤ x * (1-x) := mul_nonneg h0 (sub_nonneg.mpr h1)
    have hn : 0 ≤ correction x := by unfold correction; positivity
    exact ⟨mul_nonneg hp (sub_nonneg.mpr ((div_le_one c.bpos).mpr hb)),
      mul_le_of_le_one_right hp (sub_le_self _ (div_nonneg hn c.bpos.le))⟩
  simp

theorem log_four {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    correction x ≤ -log (1-x) := by
  have ht := hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg h0).trans_lt h1)
  rw [← ht.tsum_eq]
  apply le_trans _ (Summable.sum_le_tsum (range 4) (fun n _ => by positivity) ht.summable)
  norm_num [sum_range_succ,correction]

theorem weight_le {N t : ℕ} (hl : log N ≤ c.b) (ht : t < N) (hp : t.Prime) :
    weight .first N t ≤ c.b * c.W ((↑(N-t : ℕ) : ℝ) / N) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have htp : 0 < (t:ℝ) := by exact_mod_cast hp.pos
  let x : ℝ := (↑(N-t : ℕ) : ℝ) / N
  have h0 : 0 ≤ x := by unfold x; positivity
  have h1 : x < 1 := (div_lt_one hn).mpr (by
    exact_mod_cast (show N-t < N by have := hp.pos; omega))
  have he : 1-x = (t:ℝ)/N := by
    unfold x
    rw [Nat.cast_sub ht.le]
    field_simp
    ring
  have hlog := log_four h0 h1
  rw [he, log_div htp.ne' hn.ne'] at hlog
  have hx : 0 ≤ x*(1-x) := mul_nonneg h0 (sub_nonneg.mpr h1.le)
  have hh := mul_le_mul_of_nonneg_right
    (show log t ≤ c.b - correction x by linarith) hx
  change log t * ((t:ℝ)/N) * (1 - (t:ℝ)/N) ≤ c.b * c.W x
  rw [← he, W, w, ite_eq_left ⟨h0,h1.le⟩]
  convert hh using 1
  · ring
  · have := c.bpos
    field_simp

theorem weight_small {N t : ℕ} (hl : log N ≤ c.b) (ht : t < N) (hp : t.Prime) :
    weight .first N t ≤ c.b := by
  refine (c.weight_le hl ht hp).trans (mul_le_of_le_one_right c.bpos.le
    ((c.W_bounds _).2.trans ?_))
  unfold w
  split
  · rename_i h
    nlinarith [sq_nonneg ((↑(N-t : ℕ) : ℝ) / N)]
  exact zero_le_one

def short (N : ℕ) := (range (c.Q+1)).filter fun q : ℕ =>
  q.Prime ∧ c.z < q ∧ ¬ q ∣ N

def long := (range (⌊exp (c.U+c.h)⌋₊+1)).filter fun r : ℕ =>
  r.Prime ∧ c.Y-c.h < log r ∧ log r < c.U+c.h

abbrev Triple := ℕ × ℕ × ℕ
def sample (N : ℕ) := c.short N ×ˢ (c.long ×ˢ c.long)
def prod (i : Triple) := i.1 * i.2.1 * i.2.2

theorem long_plateau {r : ℕ} (hp : r.Prime) (hl : c.Y ≤ log r) (hu : log r ≤ c.U) :
    r ∈ c.long ∧ c.G (log r) = 1 := by
  have hr : log r < c.U+c.h := by linarith [c.hpos]
  have hv : (r:ℝ) < exp (c.U+c.h) := (log_lt_iff_lt_exp
    (by exact_mod_cast hp.pos : 0 < (r:ℝ))).mp hr
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hv.le)),
    hp, by linarith [c.hpos], hr⟩,c.plateau hl hu⟩

end Cell
end SpectralChen.Intervals.Rows.Ordered
end
end

/- SpectralChen.Reflection.GlobalOrderedCover -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real

variable (c : Cell) {N t q r s : ℕ}

def Covers (N t : ℕ) (i : Triple) : Prop :=
  i ∈ c.sample N ∧ prod i = N-t ∧ c.G (log i.2.1) = 1 ∧ c.G (log i.2.2) = 1

theorem cover (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hprod : N-t = q*r*s) (hrl : c.y < r) (hsl : c.y < s) :
    c.Covers N t (q,r,s) := by
  obtain ⟨hlt, hp, hc, _, _, hz⟩ := mem_rows.mp ht
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast hs.pos
  have hdiv : q ∣ N-t := by rw [hprod,mul_assoc]; exact dvd_mul_right _ _
  have hcop := ((Nat.coprime_self_sub_left hlt.le).mpr hc).of_dvd_left hdiv
  have hn : ¬ q ∣ N := fun h => hq.ne_one (hcop.eq_one_of_dvd h)
  have hqz := hz q (hq.mem_primeFactors hdiv (by omega))
  have hZ := (lt_log_iff_exp_lt hq0).mpr hqz
  have hR := (lt_log_iff_exp_lt hr0).mpr hrl
  have hS := (lt_log_iff_exp_lt hs0).mpr hsl
  have hub : log q + log r + log s ≤ c.b := by
    rw [← log_mul hq0.ne' hr0.ne', ← log_mul (by positivity) hs0.ne']
    refine (log_le_log (by positivity) ?_).trans hl
    exact_mod_cast (show q*r*s ≤ N by omega)
  have hQ : q ≤ c.Q := Nat.le_floor ((log_le_iff_le_exp hq0).mp (by linarith))
  have hqr := c.long_plateau hr hR.le (by unfold U; linarith)
  have hqs := c.long_plateau hs hS.le (by unfold U; linarith)
  exact ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hQ),hq,hqz,hn⟩,
    mem_product.mpr ⟨hqr.1,hqs.1⟩⟩,hprod.symm,hqr.2,hqs.2⟩

def pair (q r s : ℕ) : Finset Triple := {(q,r,s),(q,s,r)}

def six (q r s : ℕ) := pair q r s ∪ pair r q s ∪ pair s q r

theorem pair_card (hrs : r < s) (q : ℕ) : (pair q r s).card = 2 := by
  simp [pair, hrs.ne]

theorem six_card (hqr : q < r) (hrs : r < s) : (six q r s).card = 6 := by
  simp [six, pair, hqr.ne, hrs.ne, (hqr.trans hrs).ne, Ne.symm hqr.ne, Ne.symm hrs.ne,
    Ne.symm (hqr.trans hrs).ne]

theorem pair_cover (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (he : N-t = q*r*s) (hrl : c.y < r) (hsl : c.y < s) :
    ∀ i ∈ pair q r s, c.Covers N t i := by
  intro i hi
  simp only [pair,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact c.cover hl ht hq hr hs he hrl hsl
  exact c.cover hl ht hq hs hr (by rw [he]; ac_rfl) hsl hrl

theorem two_orders (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    (h : OneMedium (N-t) c.y) :
    ∃ I : Finset Triple, I.card = 2 ∧ ∀ i ∈ I, c.Covers N t i := by
  obtain ⟨q,r,s,⟨hq,hr,hs,_,hrs,he⟩,_,hrl⟩ := h
  exact ⟨pair q r s,pair_card hrs _,c.pair_cover hl ht hq hr hs he hrl
    (hrl.trans (by exact_mod_cast hrs))⟩

theorem six_orders (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    (h : NoMedium (N-t) c.y) :
    ∃ I : Finset Triple, I.card = 6 ∧ ∀ i ∈ I, c.Covers N t i := by
  obtain ⟨q,r,s,⟨hq,hr,hs,hqr,hrs,he⟩,hql⟩ := h
  have hrl : c.y < r := hql.trans (by exact_mod_cast hqr)
  have hsl : c.y < s := hrl.trans (by exact_mod_cast hrs)
  refine ⟨six q r s,six_card hqr hrs,?_⟩
  intro i hi
  simp only [six,mem_union] at hi
  rcases hi with (hi | hi) | hi
  · exact c.pair_cover hl ht hq hr hs he hrl hsl i hi
  · exact c.pair_cover hl ht hr hq hs (by rw [he]; ac_rfl) hql hsl i hi
  exact c.pair_cover hl ht hs hq hr (by rw [he]; ac_rfl) hql hrl i hi

theorem exclusive {n : ℕ} (h : NoMedium n c.y) : ¬ OneMedium n c.y := by
  obtain ⟨q,r,s,ho,hy⟩ := h
  rintro ⟨a,b,d,ho',ha,_⟩
  have he := ho.factors.symm.trans ho'.factors
  simp at he
  exact hy.not_ge (he.1.symm ▸ ha)

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedInfinite -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell

def infinite (L : ℝ) (hl : 4600 ≤ L) : Cell :=
  ⟨0.089 * L,L/3,L,1,by norm_num,by linarith,by linarith⟩

theorem infinite_Q (L : ℝ) (hl : 4600 ≤ L) :
    (infinite L hl).Q = ⌊Real.exp (L/3)⌋₊ := by
  simp only [Q,infinite,show L-2*(L/3)=L/3 by ring]

theorem infinite_z (L : ℝ) (hl : 4600 ≤ L) : 2 ≤ (infinite L hl).z :=
  le_trans (by linarith [Real.add_one_le_exp (1:ℝ)] : (2:ℝ) ≤ Real.exp 1)
    (Real.exp_le_exp.mpr (by simp only [infinite]; linarith))

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedReflection -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real
open scoped Classical
variable (c : Cell) {N t : ℕ} {D : ℝ} {F : ℕ → ℝ}

def density (N : ℕ) (i : Triple) : ℝ :=
  c.b / 4 * c.G (log i.2.1) * c.G (log i.2.2) * c.W ((prod i:ℝ)/N)

def L (N : ℕ) (F : ℕ → ℝ) : ℝ := ∑ i ∈ c.sample N, c.density N i * F (prod i)

theorem L_eq (N : ℕ) (F : ℕ → ℝ) :
    c.L N F = c.b / 4 * ∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long,
      c.G (log r) * c.G (log s) * c.W ((↑(q*r*s : ℕ):ℝ)/N) * F (q*r*s) := by
  simp only [L, sample, sum_product, density, prod, mul_sum, mul_assoc]

theorem density_nonneg (N : ℕ) (i : Triple) : 0 ≤ c.density N i :=
  mul_nonneg (mul_nonneg (mul_nonneg (by have := c.bpos; positivity) (c.G_bounds _).1)
    (c.G_bounds _).1) (c.W_bounds _).1

theorem density_le (N : ℕ) (i : Triple) :
    c.density N i ≤ c.b / 4 * w ((prod i:ℝ)/N) := by
  have hp : 0 ≤ c.b / 4 := by have := c.bpos; positivity
  exact mul_le_mul ((mul_le_of_le_one_right (mul_nonneg hp (c.G_bounds _).1)
    (c.G_bounds _).2).trans (mul_le_of_le_one_right hp (c.G_bounds _).2))
    (c.W_bounds _).2 (c.W_bounds _).1 hp

def fiber (N u : ℕ) := (c.sample N).filter fun i => prod i = u

def mass (N u : ℕ) := ∑ i ∈ c.fiber N u, c.density N i

theorem mass_nonneg (N u : ℕ) : 0 ≤ c.mass N u :=
  sum_nonneg fun i _ => c.density_nonneg N i

theorem covered_mass (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    {I : Finset Triple} (hi : ∀ i ∈ I, c.Covers N t i) :
    I.card * (weight .first N t / 4) ≤ c.mass N (N-t) := by
  obtain ⟨ht',hp,_⟩ := mem_rows.mp ht
  have hs : I ⊆ c.fiber N (N-t) := fun i h =>
    mem_filter.mpr ⟨(hi i h).1,(hi i h).2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (f := c.density N) (fun i _ _ => c.density_nonneg _ _))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i h => ?_
  obtain ⟨_,he,hr,hs⟩ := hi i h
  rw [density,hr,hs,he]
  linarith [c.weight_le hl ht' hp]

def charge (N t : ℕ) : ℝ := weight .first N t * triples c.y (N-t) / 2

theorem charge_le (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z) :
    c.charge N t ≤ c.mass N (N-t) := by
  unfold charge
  rw [triples_eq]
  by_cases h : NoMedium (N-t) c.y
  · obtain ⟨I,he,hi⟩ := c.six_orders hl ht h
    have hm := c.covered_mass hl ht hi
    rw [he] at hm
    simp only [ite_eq_left h,ite_eq_right (c.exclusive h),add_zero]
    norm_num at hm ⊢
    linarith [weight_nonneg ht]
  rw [ite_eq_right h,zero_add]
  by_cases h1 : OneMedium (N-t) c.y
  · obtain ⟨I,he,hi⟩ := c.two_orders hl ht h1
    have hm := c.covered_mass hl ht hi
    rw [he] at hm
    rw [ite_eq_left h1]
    norm_num at hm ⊢
    linarith
  simpa [h1] using c.mass_nonneg N (N-t)

theorem charge_small (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z) :
    c.charge N t ≤ c.b := by
  obtain ⟨ht',hp,_⟩ := mem_rows.mp ht
  have hh : (triples c.y (N-t):ℝ) ≤ 2 := by
    exact_mod_cast (show triples c.y (N-t) ≤ 2 by unfold triples; split <;> omega)
  unfold charge
  linarith [mul_le_mul_of_nonneg_left hh (weight_nonneg ht), c.weight_small hl ht' hp]

theorem small_rows (hD : 0 ≤ D) (N : ℕ) :
    (∑ t ∈ rows .first N c.z, if (t:ℝ) ≤ D then c.b else 0) ≤ c.b * D := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (Nat.floor_le hD)) c.bpos.le
  have hs : ((rows .first N c.z).filter fun t : ℕ => (t:ℝ) ≤ D) ⊆ Icc 1 ⌊D⌋₊ := by
    intro t ht
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    exact mem_Icc.mpr ⟨(mem_rows.mp h).2.1.pos,Nat.le_floor h'⟩
  exact_mod_cast (show _ ≤ ⌊D⌋₊ from (card_le_card hs).trans (by simp))

theorem sum_mass (hF : ∀ u, 0 ≤ F u) (N : ℕ) :
    (∑ t ∈ rows .first N c.z, c.mass N (N-t) * F (N-t)) ≤ c.L N F := by
  let R := rows .first N c.z
  let U := R.image (fun t => N-t)
  have he : (∑ u ∈ U, c.mass N u * F u) =
      ∑ t ∈ R, c.mass N (N-t) * F (N-t) := by
    refine sum_image ?_
    intro a ha b hb he
    have ha' := (mem_rows.mp ha).1
    have hb' := (mem_rows.mp hb).1
    dsimp at he
    omega
  rw [← he]
  let A := (c.sample N).filter fun i => prod i ∈ U
  have ha : ∀ i ∈ A, prod i ∈ U := fun _ hi => (mem_filter.mp hi).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show A ⊆ c.sample N from filter_subset _ _)
    (f := fun i => c.density N i * F (prod i))
    (fun i _ _ => mul_nonneg (c.density_nonneg N i) (hF _)))
  rw [← sum_fiberwise_of_maps_to ha]
  refine sum_le_sum fun u hu => ?_
  have hf : A.filter (fun i => prod i = u) = c.fiber N u := by
    ext i
    simp only [A,fiber,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hu⟩,h.2⟩⟩
  rw [hf,mass,sum_mul]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- SpectralChen.Reflection.GlobalOrderedMultiplicity -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real
variable (c : Cell) {N q r s a d e u : ℕ}

theorem prime_orders (ha : a.Prime) (hd : d.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (he : a*d*e = q*r*s) :
    (a,d,e) ∈ six q r s := by
  have hp : a ∣ q*r*s := by rw [← he,mul_assoc]; exact dvd_mul_right _ _
  rw [ha.dvd_mul,ha.dvd_mul,Nat.prime_dvd_prime_iff_eq ha hq,
    Nat.prime_dvd_prime_iff_eq ha hr,Nat.prime_dvd_prime_iff_eq ha hs] at hp
  have aux {v w : ℕ} (hv : v.Prime) (hw : w.Prime) (h : a*d*e = a*v*w) :
      (a,d,e) ∈ pair a v w := by
    rw [mul_assoc,mul_assoc] at h
    have h' := Nat.eq_of_mul_eq_mul_left ha.pos h
    have hdiv : d ∣ v*w := by rw [← h']; exact dvd_mul_right _ _
    rw [hd.dvd_mul,Nat.prime_dvd_prime_iff_eq hd hv,Nat.prime_dvd_prime_iff_eq hd hw] at hdiv
    rcases hdiv with rfl | rfl
    · simp [pair,Nat.eq_of_mul_eq_mul_left hd.pos h']
    rw [mul_comm v d] at h'
    simp [pair,Nat.eq_of_mul_eq_mul_left hd.pos h']
  rcases hp with (rfl|rfl)|rfl
  · exact mem_union_left _ (mem_union_left _ (aux hr hs he))
  · exact mem_union_left _ (mem_union_right _ (aux hq hs (by rw [he]; ac_rfl)))
  exact mem_union_right _ (aux hq hr (by rw [he]; ac_rfl))

theorem fiber_primes (hi : (q,r,s) ∈ c.fiber N u) :
    q.Prime ∧ r.Prime ∧ s.Prime ∧ q*r*s=u := by
  obtain ⟨h,he⟩ := mem_filter.mp hi
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  obtain ⟨h₃,h₄⟩ := mem_product.mp h₂
  exact ⟨(mem_filter.mp h₁).2.1,(mem_filter.mp h₃).2.1,(mem_filter.mp h₄).2.1,he⟩

theorem fiber_subset (hi : (q,r,s) ∈ c.fiber N u) : c.fiber N u ⊆ six q r s := by
  obtain ⟨hq,hr,hs,he⟩ := c.fiber_primes hi
  rintro ⟨a,d,e⟩ h
  obtain ⟨ha,hd,_,he'⟩ := c.fiber_primes h
  exact prime_orders ha hd hq hr hs (he'.trans he.symm)

theorem pair_le (q r s : ℕ) : (pair q r s).card ≤ 2 := by
  unfold pair
  exact (card_insert_le _ _).trans (by simp)

theorem fiber_six (N u : ℕ) : (c.fiber N u).card ≤ 6 := by
  rcases (c.fiber N u).eq_empty_or_nonempty with h|⟨⟨q,r,s⟩,hi⟩
  · simp [h]
  refine (card_le_card (c.fiber_subset hi)).trans ?_
  unfold six
  exact (card_union_le _ _).trans (add_le_add
    ((card_union_le _ _).trans (add_le_add (pair_le _ _ _) (pair_le _ _ _))) (pair_le _ _ _))

theorem separated (h : c.b - 2*c.Y ≤ c.Y-c.h) (hi : (q,r,s) ∈ c.fiber N u) :
    q < r ∧ q < s := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hi).1
  have hq : q ≤ c.Q := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp h₁).1)
  have hq' : (q:ℝ) ≤ exp (c.Y-c.h) :=
    ((Nat.le_floor_iff (exp_pos _).le).mp hq).trans (exp_le_exp.mpr h)
  have aux (p : ℕ) (hp : p ∈ c.long) : q < p := by
    obtain ⟨_,hpr,hl,_⟩ := mem_filter.mp hp
    have he := (lt_log_iff_exp_lt (by exact_mod_cast hpr.pos : 0 < (p:ℝ))).mp hl
    exact_mod_cast hq'.trans_lt he
  exact ⟨aux _ (mem_product.mp h₂).1,aux _ (mem_product.mp h₂).2⟩

theorem fiber_two (h : c.b - 2*c.Y ≤ c.Y-c.h) (N u : ℕ) :
    (c.fiber N u).card ≤ 2 := by
  rcases (c.fiber N u).eq_empty_or_nonempty with he|⟨⟨q,r,s⟩,hi⟩
  · simp [he]
  refine le_trans (card_le_card ?_) (pair_le q r s)
  rintro ⟨a,d,e⟩ hj
  have hj' := c.fiber_subset hi hj
  obtain ⟨hqr,hqs⟩ := c.separated h hi
  obtain ⟨had,hae⟩ := c.separated h hj
  simp only [six,pair,mem_union,mem_insert,mem_singleton,Prod.mk.injEq] at hj' ⊢
  rcases hj' with (hj'|hj')|hj'
  · exact hj'
  all_goals rcases hj' with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> omega

end SpectralChen.Intervals.Rows.Ordered.Cell
end
end

/- Chen.Estimates.Early.ReciprocalMicroPeak -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro
open Finset Real SpectralChen.Intervals.Rows.Ordered
variable {x y b : ℝ} {i n m k t : ℕ}

set_option maxHeartbeats 1600000 in
def hump (x : ℝ) := x^2*(1-x)

set_option maxHeartbeats 1600000 in
lemma rise (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 3*y ≤ 2) : hump x ≤ hump y := by
  have h : 0 ≤ x+y-(x^2+x*y+y^2) := by
    nlinarith only [sq_nonneg (x-y),mul_nonneg (show 0 ≤ 2-3*x by linarith) hx,
      mul_nonneg (show 0 ≤ 2-3*y by linarith) (hx.trans hxy)]
  unfold hump
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) h]

set_option maxHeartbeats 1600000 in
lemma fall (hx : 2 ≤ 3*x) (hxy : x ≤ y) : hump y ≤ hump x := by
  have h : x+y ≤ x^2+x*y+y^2 := by
    nlinarith only [sq_nonneg (x-y),mul_nonneg (show 0 ≤ 3*x-2 by linarith) (by linarith : 0 ≤ x),
      mul_nonneg (show 0 ≤ 3*y-2 by linarith) (by linarith : 0 ≤ y),
      mul_nonneg (show 0 ≤ 3*x-2 by linarith) (by linarith : 0 ≤ y),
      mul_nonneg (show 0 ≤ 3*y-2 by linarith) (by linarith : 0 ≤ x)]
  unfold hump
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h)]

set_option maxHeartbeats 1600000 in
lemma top (hx : 0 ≤ x) : hump x ≤ 4/27 := by
  unfold hump
  linarith only [mul_nonneg (add_nonneg hx (by norm_num : (0:ℝ)≤1/3)) (sq_nonneg (x-2/3))]

set_option maxHeartbeats 1600000 in
lemma correction_mono (hx : 0 ≤ x) (hy : x ≤ y) : Cell.correction x ≤ Cell.correction y := by
  unfold Cell.correction
  gcongr

set_option maxHeartbeats 1600000 in
lemma core_bound {d : Cell} {u : ℝ} (hb : d.b ≤ b) (hx : 0 ≤ x) (hy : x ≤ y)
    (hy' : y ≤ 1) (hu : hump y ≤ u) :
    y * d.W y ≤ u*(1-Cell.correction x/b) := by
  have hy₀ := hx.trans hy
  have hc := d.bpos
  have h₀ : 0 ≤ Cell.correction x := by unfold Cell.correction; positivity
  have h₁ : 0 ≤ 1-Cell.correction x/b := by
    rw [sub_nonneg,div_le_one (hc.trans_le hb)]
    exact (correction_mono hx (hy.trans hy')).trans
      (by norm_num [Cell.correction];linarith [d.bmin])
  have h₂ : Cell.correction x/b ≤ Cell.correction y/d.b :=
    div_le_div₀ (by unfold Cell.correction; positivity) (correction_mono hx hy) hc hb
  rw [Cell.W,Cell.w,ite_eq_left ⟨hy₀,hy'⟩,←mul_assoc,
    show y*(y*(1-y))=hump y by unfold hump;ring]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ 1)
    (by unfold hump;exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hy'))).trans
    (mul_le_mul_of_nonneg_right hu h₁)
end SignedReflection.Reciprocal.Micro
end
end

/- Chen.Estimates.Early.ReciprocalMicroScore -/
section
namespace SignedReflection.Reciprocal.Micro

def score (N : ℕ) : ℕ :=
  (if N % 3 = 0 then 2 else 1) * (if N % 5 = 0 then 4 else 3) * (if N % 7 = 0 then 6 else 5)
def pass (N t : ℕ) : Bool := decide (N % 3 ≠ t % 3 ∧ N % 5 ≠ t % 5 ∧ N % 7 ≠ t % 7)

lemma score_range (N : ℕ) : 15 ≤ score N ∧ score N ≤ 48 := by
  unfold score
  split_ifs <;> decide

end SignedReflection.Reciprocal.Micro
end
