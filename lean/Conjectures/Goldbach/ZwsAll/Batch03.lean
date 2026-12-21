import Conjectures.Goldbach.ZwsAll.Batch01
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.RootsOfUnity.Complex

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Samples.GlobalRecursion -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows

open Finset
variable {N p d t k j : ℕ} {z y : ℝ} {s : Finset ℕ}

def active (N : ℕ) (z : ℝ) :=
  (range (⌊z⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N)

theorem mem_active : p ∈ active N z ↔
    (p : ℝ) ≤ z ∧ p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N := by
  simp only [active,mem_filter,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨hl,hp,h3,hnd⟩
    have hz : 0 ≤ z := by
      by_contra! h
      rw [Nat.floor_of_nonpos h.le] at hl
      omega
    exact ⟨(Nat.le_floor_iff hz).mp hl,hp,h3,hnd⟩
  · rintro ⟨hl,hp,h3,hnd⟩
    exact ⟨Nat.le_floor hl,hp,h3,hnd⟩

def selected (N : ℕ) (s : Finset ℕ) :=
  (rows .quadratic N 0).filter (fun t => ∀ p ∈ s, ¬ p ∣ N-t)

theorem prime_rows (he : Even N) (z : ℝ) :
    selected N (active N z) = rows .quadratic N z := by
  ext t
  simp only [selected, mem_filter, mem_rows]
  constructor
  · rintro ⟨⟨ht,hp,hc,hf,hu,_⟩,h⟩
    refine ⟨ht,hp,hc,hf,hu,?_⟩
    intro p hpm
    obtain ⟨hp,hd,-⟩ := Nat.mem_primeFactors.mp hpm
    have hc' : p.Coprime N :=
      ((Nat.coprime_self_sub_left ht.le).mpr hc).of_dvd_left hd
    have hnd : ¬ p ∣ N := fun hd' => hp.ne_one (hc'.eq_one_of_dvd hd')
    have hp3 : 3 ≤ p := by
      have h2 := hp.two_le
      have hn : p ≠ 2 := fun h => hnd (h.symm ▸ even_iff_two_dvd.mp he)
      omega
    exact lt_of_not_ge fun hl => h p (mem_active.mpr ⟨hl,hp,hp3,hnd⟩) hd
  · rintro ⟨ht,hp,hc,hf,hu,hr⟩
    refine ⟨⟨ht,hp,hc,hf,hu,fun p hpm => by exact_mod_cast Nat.pos_of_mem_primeFactors hpm⟩,?_⟩
    intro p hpm hd
    obtain ⟨hl,hp',-⟩ := mem_active.mp hpm
    exact (hr p (hp'.mem_primeFactors hd (by omega))).not_ge hl

def progression (N : ℕ) (s : Finset ℕ) (d : ℕ) :=
  ∑ t ∈ selected N s, if d ∣ N-t then weight .quadratic N t else 0

theorem progression_full (he : Even N) (z : ℝ) (d : ℕ) :
    progression N (active N z) d = S .quadratic N z d := by
  rw [progression,prime_rows he,S]

theorem progression_insert (N : ℕ) (s : Finset ℕ) (h : d.Coprime p) :
    progression N (insert p s) d = progression N s d - progression N s (d*p) := by
  have hsel : selected N (insert p s) = (selected N s).filter (fun t => ¬ p ∣ N-t) := by
    ext t
    simp [selected,and_left_comm,and_comm]
  unfold progression
  rw [hsel,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  have hiff : d*p ∣ N-t ↔ d ∣ N-t ∧ p ∣ N-t :=
    ⟨fun hd => ⟨dvd_trans (dvd_mul_right d p) hd,dvd_trans (dvd_mul_left p d) hd⟩,
      fun hd => h.mul_dvd_of_dvd_of_dvd hd.1 hd.2⟩
  by_cases hp : p ∣ N-t <;> simp [hiff,hp]

def main (N : ℕ) (s : Finset ℕ) : ℝ :=
  (N : ℝ) * (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))) / 6

def observed (N : ℕ) (s : Finset ℕ) (d : ℕ) :=
  (d.totient : ℝ) * progression N s d

theorem main_full (N : ℕ) (z : ℝ) : main N (active N z) = B .quadratic N z := rfl

theorem main_pos (hn : 0 < N) (hs : ∀ p ∈ s, 3 ≤ p) : 0 < main N s := by
  unfold main
  have hprod : 0 < ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1)) := by
    refine prod_pos fun p hp => ?_
    have h : (3 : ℝ) ≤ p := by exact_mod_cast hs p hp
    exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < p-1)).mpr (by linarith))
  positivity

theorem observed_nonneg (N d : ℕ) (s : Finset ℕ) : 0 ≤ observed N s d := by
  refine mul_nonneg (by positivity) (sum_nonneg fun t ht => ?_)
  split
  · exact weight_nonneg (mem_filter.mp ht).1
  · exact le_rfl

theorem main_insert (N : ℕ) (hp : 3 ≤ p) (hs : p ∉ s) :
    ((p:ℝ)-1) * main N (insert p s) = ((p:ℝ)-2) * main N s := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (p : ℝ)-1 ≠ 0 := by linarith
  rw [main,main,prod_insert hs]
  field_simp
  ring

theorem observed_insert (N : ℕ) (s : Finset ℕ) (hp : p.Prime) (hd : d.Coprime p) :
    ((p:ℝ)-1) * observed N (insert p s) d =
      ((p:ℝ)-1) * observed N s d - observed N s (d*p) := by
  simp only [observed,progression_insert N s hd,Nat.totient_mul hd,Nat.totient_prime hp,
    Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  ring

def Within (N : ℕ) (s : Finset ℕ) (d : ℕ) (U D : ℝ) : Prop :=
  observed N s d ≤ (1+U)*main N s ∧ (1-D)*main N s ≤ observed N s d

def advance (p : ℕ) (x y : ℝ) := x + (x+y)/((p : ℝ)-2)

variable {U D U' D' : ℝ}

theorem Within.upper (h : Within N s d U D)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hs : p ∉ s) (hd : d.Coprime p)
    (hl : (1-D')*main N s ≤ observed N s (d*p)) :
    observed N (insert p s) d ≤ (1+advance p U D')*main N (insert p s) := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have h1 : 0 < (p : ℝ)-1 := by linarith
  have h2 : (p : ℝ)-2 ≠ 0 := by linarith
  apply (mul_le_mul_iff_right₀ h1).mp
  rw [observed_insert N s hp hd, mul_left_comm _ (1 + _), main_insert N hp3 hs]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left h.1 h1.le) hl).trans_eq ?_
  unfold advance
  field_simp
  ring

theorem Within.lower (h : Within N s d U D)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hs : p ∉ s) (hd : d.Coprime p)
    (hu : observed N s (d*p) ≤ (1+U')*main N s) :
    (1-advance p D U')*main N (insert p s) ≤ observed N (insert p s) d := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have h1 : 0 < (p : ℝ)-1 := by linarith
  have h2 : (p : ℝ)-2 ≠ 0 := by linarith
  apply (mul_le_mul_iff_right₀ h1).mp
  rw [observed_insert N s hp hd, mul_left_comm _ (1 - _), main_insert N hp3 hs]
  refine le_trans (le_of_eq ?_) (sub_le_sub (mul_le_mul_of_nonneg_left h.2 h1.le) hu)
  unfold advance
  field_simp
  ring

theorem Within.step (h : Within N s d U D)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hs : p ∉ s) (hd : d.Coprime p)
    (h' : Within N s (d*p) U' D') :
    Within N (insert p s) d (advance p U D') (min 1 (advance p D U')) := by
  refine ⟨h.upper hp hp3 hs hd h'.2, ?_⟩
  rcases le_total 1 (advance p D U') with h1 | h1
  · rw [min_eq_left h1, sub_self, zero_mul]
    exact observed_nonneg _ _ _
  · rw [min_eq_right h1]
    exact h.lower hp hp3 hs hd h'.1

theorem Within.stop (h : Within N s d U D)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hs : p ∉ s) (hd : d.Coprime p) :
    Within N (insert p s) d (advance p U 1) 1 := by
  refine ⟨h.upper hp hp3 hs hd ?_, ?_⟩ <;>
    rw [sub_self, zero_mul] <;> exact observed_nonneg _ _ _

theorem Within.weaken (h : Within N s d U D) (hm : 0 ≤ main N s)
    (hu : U ≤ U') (hl : D ≤ D') : Within N s d U' D' :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right (by linarith) hm),
    (mul_le_mul_of_nonneg_right (by linarith) hm).trans h.2⟩

theorem Within.meet (h : Within N s d U D) (h' : Within N s d U' D') :
    Within N s d (min U U') (min D D') := by
  constructor
  · rcases le_total U U' with h1 | h1
    · rw [min_eq_left h1]; exact h.1
    · rw [min_eq_right h1]; exact h'.1
  · rcases le_total D D' with h1 | h1
    · rw [min_eq_left h1]; exact h.2
    · rw [min_eq_right h1]; exact h'.2

def Fits (N d k : ℕ) (h c : ℝ) : Prop :=
  (d : ℝ) * Real.exp (k*h+c) < Real.exp (Real.log N/2)

variable {h c c' : ℝ}

theorem Fits.unshift (fit : Fits N d k h c') (hc : c ≤ c') : Fits N d k h c := by
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (add_le_add_right hc _)) (Nat.cast_nonneg d)) fit

theorem Fits.shift (fit : Fits N d k h c') (hjk : j ≤ k)
    (hcost : (p:ℝ) * Real.exp c ≤ Real.exp (j*h+c')) :
    Fits N (d*p) (k-j) h c := by
  unfold Fits
  rw [Nat.cast_mul,Nat.cast_sub hjk]
  calc
    _ = (d : ℝ) * Real.exp (((k:ℝ)-j)*h) * ((p:ℝ)*Real.exp c) := by
      rw [Real.exp_add]; ring
    _ ≤ (d : ℝ) * Real.exp (((k:ℝ)-j)*h) * Real.exp (j*h+c') :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = (d : ℝ) * Real.exp (k*h+c') := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ < _ := fit

theorem Fits.strict (fit : Fits N d k h c) (hh : 0 ≤ h) (hc : 0 ≤ c) :
    (d : ℝ) < Real.exp (Real.log N/2) :=
  lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg d)
    (Real.one_le_exp_iff.mpr (by positivity))) fit

theorem Fits.square (fit : Fits N d k h c) (hn : 0 < N)
    (hh : 0 ≤ h) (hc : 0 ≤ c) : d^2 < N := by
  have hlt := fit.strict hh hc
  have hsq : (d : ℝ)^2 < (Real.exp (Real.log N/2))^2 := by gcongr
  rw [← Real.exp_nat_mul,
    show (↑(2:ℕ) : ℝ) * (Real.log N / 2) = Real.log N by norm_num; ring,
    Real.exp_log (by exact_mod_cast hn)] at hsq
  exact_mod_cast hsq

structure Bounds where
  upper : ℕ → ℝ
  lower : ℕ → ℝ

def Bounds.next (v : Bounds) (p j : ℕ) : Bounds where
  upper k := advance p (v.upper k) (if j ≤ k then v.lower (k-j) else 1)
  lower k := if j ≤ k then min 1 (advance p (v.lower k) (v.upper (k-j))) else 1

def Valid (N : ℕ) (s : Finset ℕ) (h c : ℝ) (v : Bounds) : Prop :=
  ∀ d k : ℕ, 0 < d → d.Coprime N → (∀ p ∈ s, d.Coprime p) →
    Fits N d k h c → Within N s d (v.upper k) (v.lower k)

theorem Valid.next {v : Bounds} (hv : Valid N s h c v)
    (hs : ∀ q ∈ s, q.Prime) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpn : ¬ p ∣ N) (hps : p ∉ s)
    (hc : c ≤ c') (hcost : (p:ℝ) * Real.exp c ≤ Real.exp (j*h+c')) :
    Valid N (insert p s) h c' (v.next p j) := by
  intro d k hd hn hdv hfit
  have hd' : d.Coprime p := hdv _ (mem_insert_self _ _)
  have ha : ∀ q ∈ s, d.Coprime q := fun q hq => hdv q (mem_insert_of_mem hq)
  have base := hv d k hd hn ha (hfit.unshift hc)
  by_cases hj : j ≤ k
  · have hb : ∀ q ∈ s, (d*p).Coprime q := by
      intro q hq
      exact Nat.coprime_mul_iff_left.mpr ⟨ha q hq, (Nat.coprime_primes hp (hs q hq)).mpr
        (fun e => hps (e.symm ▸ hq))⟩
    have hchild := hv (d*p) (k-j) (Nat.mul_pos hd hp.pos)
      (Nat.coprime_mul_iff_left.mpr ⟨hn, hp.coprime_iff_not_dvd.mpr hpn⟩)
      hb (hfit.shift hj hcost)
    simpa only [Bounds.next,hj,ite_true] using base.step hp hp3 hps hd' hchild
  · simpa only [Bounds.next,hj,ite_false] using base.stop hp hp3 hps hd'

theorem initial {E : ℝ} (hd : 0 < d)
    (he : |progression N ∅ d - main N ∅ / d.totient| ≤ E)
    (hu : (d.totient : ℝ)*E ≤ U * main N ∅) (hl : (d.totient : ℝ)*E ≤ D * main N ∅) :
    Within N ∅ d U D := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  have hp : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have h₃ := mul_le_mul_of_nonneg_left h₁ hp.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hp.le
  rw [mul_sub, mul_div_cancel₀ _ hp.ne'] at h₃ h₄
  unfold Within observed
  constructor <;> linarith only [h₃,h₄,hu,hl]

structure Projection where
  support : Finset ℕ
  coeff : ℕ → ℝ

namespace Projection

def test (f : Projection) (m : ℕ) :=
  ∑ r ∈ f.support, if r ∣ m then f.coeff r else 0

def principal (f : Projection) (N : ℕ) :=
  ∑ r ∈ f.support, f.coeff r * (main N ∅ / r.totient)

def error (f : Projection) (N : ℕ) :=
  ∑ r ∈ f.support, f.coeff r * (progression N ∅ r - main N ∅ / r.totient)

def supported (f : Projection) (N : ℕ) : Prop :=
  ∀ r ∈ f.support, 0 < r ∧ r.Coprime N ∧ r^2 < N

theorem expand (f : Projection) (N : ℕ) :
    (∑ t ∈ selected N ∅, weight .quadratic N t * f.test (N-t)) =
      f.principal N + f.error N := by
  simp only [test,principal,error,mul_sum,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_add, add_sub_cancel,progression,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  split <;> ring

def target (s : Finset ℕ) (d m : ℕ) : ℝ :=
  if (∀ p ∈ s, ¬ p ∣ m) ∧ d ∣ m then 1 else 0

theorem target_expand (N d : ℕ) (s : Finset ℕ) :
    (∑ t ∈ selected N ∅, weight .quadratic N t * target s d (N-t)) =
      progression N s d := by
  simp only [progression,selected,sum_filter,target,notMem_empty,IsEmpty.forall_iff,
    forall_const,ite_true]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : ∀ p ∈ s, ¬ p ∣ N-t
  · rw [ite_eq_left h]
    simp only [and_iff_right h]
    split <;> ring
  · rw [ite_eq_right h,ite_eq_right (fun h' => h h'.1),mul_zero]

def Local (N : ℕ) (s : Finset ℕ) (d : ℕ) (U D : ℝ) : Prop :=
  ∃ (f g : Projection) (a b : ℝ),
    f.supported N ∧ g.supported N ∧
    (∀ m : ℕ, g.test m ≤ target s d m ∧ target s d m ≤ f.test m) ∧
    |f.error N| ≤ a ∧ |g.error N| ≤ b ∧
    (d.totient : ℝ) * (f.principal N + a) ≤ (1+U)*main N s ∧
    (1-D)*main N s ≤ (d.totient : ℝ) * (g.principal N - b)

theorem Local.within (hl : Local N s d U D) : Within N s d U D := by
  obtain ⟨f,g,a,b,_,_,h,ha,hb,hu,hd⟩ := hl
  have ht : ∀ t ∈ selected N ∅, 0 ≤ weight .quadratic N t :=
    fun _ h => weight_nonneg (mem_filter.mp h).1
  have h1 := sum_le_sum (fun t h' => mul_le_mul_of_nonneg_left (h (N-t)).2 (ht t h'))
  have h2 := sum_le_sum (fun t h' => mul_le_mul_of_nonneg_left (h (N-t)).1 (ht t h'))
  rw [target_expand, expand] at h1 h2
  refine ⟨(mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d.totient)).trans hu,
    hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d.totient))⟩
  · exact h1.trans (add_le_add_right (abs_le.mp ha).2 _)
  · linarith only [h2,(abs_le.mp hb).1]

end Projection

inductive Plan (N : ℕ) (h : ℝ) : Finset ℕ → ℝ → Bounds → Prop
  | start (c : ℝ) (v : Bounds) (hn : 0 < N) (hh : 0 ≤ h) (hc : 0 ≤ c)
      (input : ∀ d k : ℕ, 0 < d → d.Coprime N → d^2 < N → Fits N d k h c → ∃ E : ℝ,
        |progression N ∅ d - main N ∅ / d.totient| ≤ E ∧
        (d.totient : ℝ)*E ≤ v.upper k * main N ∅ ∧
        (d.totient : ℝ)*E ≤ v.lower k * main N ∅) :
      Plan N h ∅ c v
  | head {s : Finset ℕ} {c : ℝ} {v : Bounds} (small : s.card ≤ 24)
      (hh : 0 ≤ h) (hc : 0 ≤ c)
      (input : ∀ d k : ℕ, 0 < d → d.Coprime N → (∀ p ∈ s, d.Coprime p) →
        Fits N d k h c → Projection.Local N s d (v.upper k) (v.lower k)) :
      Plan N h s c v
  | next {s : Finset ℕ} {c c' : ℝ} {v : Bounds} {p j : ℕ}
      (prev : Plan N h s c v)
      (primes : ∀ q ∈ s, q.Prime) (hp : p.Prime) (hp3 : 3 ≤ p)
      (hpn : ¬ p ∣ N) (hps : p ∉ s)
      (hc : c ≤ c') (hcost : (p:ℝ) * Real.exp c ≤ Real.exp (j*h+c')) :
      Plan N h (insert p s) c' (v.next p j)
  | merge {s : Finset ℕ} {c : ℝ} {v₁ v₂ : Bounds}
      (left : Plan N h s c v₁) (right : Plan N h s c v₂) :
      Plan N h s c ⟨fun k => min (v₁.upper k) (v₂.upper k),
        fun k => min (v₁.lower k) (v₂.lower k)⟩
  | relax {s : Finset ℕ} {c : ℝ} {v v' : Bounds} (prev : Plan N h s c v)
      (hn : 0 < N) (hs : ∀ p ∈ s, 3 ≤ p)
      (hu : ∀ k, v.upper k ≤ v'.upper k) (hl : ∀ k, v.lower k ≤ v'.lower k) :
      Plan N h s c v'

theorem Plan.valid {v : Bounds} (hp : Plan N h s c v) : Valid N s h c v := by
  induction hp with
  | start c v hN hh hc input =>
    intro d k hd hn _ hfit
    obtain ⟨_,he,hu,hl⟩ := input d k hd hn (hfit.square hN hh hc) hfit
    exact initial hd he hu hl
  | head _ _ _ input => exact fun d k hd hn hs hf => (input d k hd hn hs hf).within
  | next _ hs hp hp3 hpn hps hc hcost ih => exact ih.next hs hp hp3 hpn hps hc hcost
  | merge _ _ i₁ i₂ =>
    intro d k hd hn hc hf
    exact (i₁ d k hd hn hc hf).meet (i₂ d k hd hn hc hf)
  | relax _ hn hs hu hl ih =>
    intro d k hd hn' hc hf
    exact (ih d k hd hn' hc hf).weaken (main_pos hn hs).le (hu k) (hl k)

end SpectralChen.Intervals.Rows
end
end

/- SpectralChen.Prime.GlobalWindow -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic

open Finset ArithmeticFunction
open scoped Classical

def eta : ℝ := 50/193

def kernel (N n : ℕ) : ℝ := ((n:ℝ)/N)*(1-(n:ℝ)/N)

def vonWeight (N n : ℕ) : ℝ := Λ n * kernel N n

def Q {d : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ d) :=
  ∑ n ∈ range N, (vonWeight N n : ℂ) * χ n

def zero (t : ℝ) : ℂ := 1/2 + (t:ℂ) * Complex.I

def poisson (t : ℝ) : ℝ := 1.93 / (1.93^2 + t^2)

def residue (x t : ℝ) : ℂ :=
  (Real.sqrt x : ℂ) * Complex.exp (↑(Real.log x * t) * Complex.I) /
    ((zero t + 1)*(zero t + 2))

theorem denominator (t : ℝ) :
    1.93^2 + t^2 ≤ ‖(zero t + 1)*(zero t + 2)‖ := by
  have h1 : ‖zero t + 1‖^2 = t^2+9/4 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [zero]
    ring
  have h2 : ‖zero t + 2‖^2 = t^2+25/4 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [zero]
    ring
  have he : (1.93^2+t^2)^2 ≤ ‖(zero t + 1)*(zero t + 2)‖^2 := by
    rw [norm_mul,mul_pow,h1,h2]
    nlinarith only [sq_nonneg t]
  exact le_of_sq_le_sq he (norm_nonneg _)

theorem residue_le (x t : ℝ) :
    ‖residue x t‖ ≤ (Real.sqrt x / 1.93) * poisson t := by
  unfold residue poisson
  rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have he : Real.sqrt x / 1.93 * (1.93 / (1.93^2+t^2)) =
      Real.sqrt x / (1.93^2+t^2) := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ (by norm_num : (1.93:ℝ) ≠ 0)]
  rw [he]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (denominator t)

def archBound (s : ℝ) := Real.log (s/6.28)/2 - 1/(2*s)

private theorem log_cmp {x : ℝ} (hx : 0 < x) (n : ℕ) :
    n * Real.log 2 + 8 * Real.log x ≤ 2^n * x^8 - 1 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2^n * x^8)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  norm_num at h
  exact h

theorem gamma_even : archBound 2.43 < -0.680 := by
  have h := log_cmp (by norm_num : (0:ℝ) < 2.43/6.28) 11
  unfold archBound
  norm_num at h ⊢
  linarith only [h, Real.log_two_gt_d9]

theorem gamma_odd : archBound 3.43 < -0.447 := by
  have h := log_cmp (by norm_num : (0:ℝ) < 3.43/6.28) 7
  unfold archBound
  norm_num at h ⊢
  linarith only [h, Real.log_two_gt_d9]

def delta (f : ℕ) : ℝ := if f = 1 then 1 else 0

def centerTerm (N f : ℕ) : ℂ := ((delta f * ((N:ℝ)/6) : ℝ) : ℂ)

def residual (N f : ℕ) : ℝ :=
  1/2 + (Real.log f+20) / Real.sqrt N

def C (f : ℕ) : ℝ := eta * Real.log f - 1/16 + 0.60 * delta f

structure Spectrum (N f : ℕ) (χ : DirichletCharacter ℂ f) where
  ordinate : ℕ → ℝ
  A : ℝ
  D : ℝ
  atZero : ℂ
  vertical : ℂ
  formula : Q N χ = centerTerm N f - (∑' j, residue N (ordinate j)) + atZero + vertical
  origin : ‖atZero‖ ≤ 1/2
  contour : ‖vertical‖ ≤ (Real.log f+20)/Real.sqrt N
  identity : HasSum (fun j => poisson (ordinate j))
    (Real.log f / 2 + A + D + delta f * (1/2.43 + 1/1.43))
  binet : A ≤ archBound (if χ.Even then 2.43 else 3.43)

variable {N f : ℕ} {χ : DirichletCharacter ℂ f}

namespace Spectrum
variable (s : Spectrum N f χ)

def leading : ℝ :=
  (Real.log f / 2 + s.A + s.D + delta f * (1/2.43 + 1/1.43))/1.93

theorem sum_bound :
    ‖∑' j, residue N (s.ordinate j)‖ ≤ Real.sqrt N * s.leading := by
  have h := s.identity.summable.mul_left (Real.sqrt N / 1.93)
  have hl : ∀ j, ‖residue N (s.ordinate j)‖ ≤
      Real.sqrt N / 1.93 * poisson (s.ordinate j) := fun j => residue_le _ _
  have hn := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hl h
  apply (norm_tsum_le_tsum_norm hn).trans
  apply (hn.tsum_le_tsum hl h).trans_eq
  rw [tsum_mul_left, s.identity.tsum_eq]
  unfold leading
  ring

theorem direct : ‖Q N χ - centerTerm N f‖ ≤ Real.sqrt N * s.leading + residual N f := by
  rw [s.formula, show centerTerm N f - (∑' j, residue N (s.ordinate j)) +
      s.atZero + s.vertical - centerTerm N f =
      -(∑' j, residue N (s.ordinate j)) + (s.atZero + s.vertical) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans
    (add_le_add s.origin s.contour)))
  rw [norm_neg]
  exact s.sum_bound

theorem parity : s.A ≤ if χ.Even then -0.680 else -0.447 := by
  apply s.binet.trans
  split
  · exact gamma_even.le
  · exact gamma_odd.le

theorem leading_bound :
    s.leading ≤ eta * Real.log f + (s.A + s.D) / 1.93 + 0.60 * delta f := by
  unfold leading eta delta
  split <;> norm_num <;> linarith

def Euler : Prop := s.D ≤ if f = 1 then 0 else 0.318

theorem bound_A (hs : s.Euler) :
    ‖Q N χ - centerTerm N f‖ ≤ Real.sqrt N * C f + residual N f := by
  have ha : s.A ≤ -0.447 := s.parity.trans (by split <;> norm_num)
  have hb : s.leading ≤ C f := by
    unfold C leading eta delta
    unfold Euler at hs
    split_ifs at hs ⊢ <;> norm_num at hs ha ⊢ <;> linarith
  exact s.direct.trans (add_le_add_left (mul_le_mul_of_nonneg_left hb
    (Real.sqrt_nonneg _)) _)

end Spectrum

end SpectralChen.Intervals.Rows.Quadratic
end
end

/- SpectralChen.Prime.GlobalWindowProgression -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic

open Finset DirichletCharacter
open scoped Classical

variable {N d n : ℕ}

def transform (N : ℕ) (w : ℕ → ℝ) (χ : DirichletCharacter ℂ d) :=
  ∑ n ∈ range N, (w n : ℂ) * χ n

def ap (N d : ℕ) (w : ℕ → ℝ) :=
  ∑ n ∈ range N, if d ∣ N-n then w n else 0

def primeSample (N n : ℕ) : ℝ :=
  if n ∈ selected N ∅ then weight .quadratic N n else 0

theorem ap_prime (N d : ℕ) : ap N d (primeSample N) = progression N ∅ d := by
  have hsub : selected N ∅ ⊆ range N :=
    fun _ ht => mem_range.mpr (mem_rows.mp (mem_filter.mp ht).1).1
  unfold ap
  rw [← sum_subset hsub (fun n _ h => by simp [primeSample,h])]
  exact sum_congr rfl fun n hn => by simp [primeSample,hn]

def changeCost (N d : ℕ) (w : ℕ → ℝ) :=
  ∑ n ∈ range N, (|w n - vonWeight N n| + if n.Coprime d then 0 else |w n|)

theorem complex_roots (m : ℕ) [NeZero m] : HasEnoughRootsOfUnity ℂ m where
  prim := ⟨_,Complex.isPrimitiveRoot_exp m NeZero.out⟩
  cyc := rootsOfUnity.isCyclic ℂ m

local instance weiRootsGlobalWindowProgression (m : ℕ) [NeZero m] : HasEnoughRootsOfUnity ℂ m :=
  complex_roots m

variable [NeZero d]

theorem sum_orthogonal (hc : N.Coprime d) (w : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * transform N w χ) =
      (d.totient : ℂ) * ap N d w := by
  have hu := (ZMod.isUnit_iff_coprime N d).mpr hc
  unfold transform ap
  simp only [mul_sum, Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  simp_rw [mul_left_comm _ (w n : ℂ)]
  rw [← mul_sum, sum_char_inv_mul_char_eq ℂ hu]
  have hz : (N : ZMod d) = n ↔ d ∣ N-n := by
    rw [eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' (mem_range.mp hn).le]
  by_cases hd : d ∣ N-n <;> simp [hz,hd,mul_comm]

theorem sum_center (hc : N.Coprime d) :
    (∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * centerTerm N χ.conductor) =
      (main N ∅ : ℂ) := by
  have hu := (ZMod.isUnit_iff_coprime N d).mpr hc
  have hi : IsUnit (N : ZMod d)⁻¹ := by
    have h : IsUnit ((N:ℤ) : ZMod d) := by simpa using hu
    simpa using ZMod.isUnit_inv h
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · rw [MulChar.one_apply hi]
    simp [centerTerm,delta,main,conductor_one]
  · intro χ _ hn
    have hne := mt eq_one_iff_conductor_eq_one.mpr hn
    simp [centerTerm,delta,hne]

omit [NeZero d] in
theorem correction_le (N : ℕ) (w : ℕ → ℝ) (χ : DirichletCharacter ℂ d) :
    ‖transform N w χ - Q N χ.primitiveCharacter‖ ≤ changeCost N d w := by
  unfold transform Q changeCost
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  by_cases h : n.Coprime d
  · have hh : χ.primitiveCharacter n = χ n := by
      simpa using χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h)
    rw [hh,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      ite_eq_left h,add_zero]
    exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
  · have h' : ¬ IsUnit (n : ZMod d) := mt (ZMod.isUnit_iff_coprime n d).mp h
    rw [χ.map_nonunit h', mul_zero,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      ite_eq_right h]
    refine (mul_le_of_le_one_right (abs_nonneg _) (χ.primitiveCharacter.norm_le_one _)).trans ?_
    have he := abs_sub_abs_le_abs_sub (vonWeight N n) (w n)
    rw [abs_sub_comm (vonWeight N n)] at he
    linarith

theorem char_card (d : ℕ) [NeZero d] :
    Fintype.card (DirichletCharacter ℂ d) = d.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact card_eq_totient_of_hasEnoughRootsOfUnity ℂ d

theorem ap_error (hc : N.Coprime d) (w : ℕ → ℝ) :
    |ap N d w - main N ∅ / d.totient| ≤
      (∑ χ : DirichletCharacter ℂ d, ‖transform N w χ - centerTerm N χ.conductor‖) /
        (d.totient : ℝ) := by
  have ht : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  have he : (((d.totient:ℝ)*ap N d w - main N ∅ : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ *
        (transform N w χ - centerTerm N χ.conductor) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
      mul_sub,sum_sub_distrib,sum_orthogonal hc,sum_center hc]
  apply (le_div_iff₀ ht).mpr
  conv_lhs => rhs; rw [← abs_of_pos ht]
  rw [← abs_mul, sub_mul, div_mul_cancel₀ _ ht.ne',
    mul_comm _ (d.totient : ℝ), ← Real.norm_eq_abs, ← Complex.norm_real, he]
  exact (norm_sum_le _ _).trans (sum_le_sum fun χ _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))

abbrev Family (N d : ℕ) :=
  ∀ χ : DirichletCharacter ℂ d, Spectrum N χ.conductor χ.primitiveCharacter

def individual (N f : ℕ) := Real.sqrt N * C f + residual N f

def budget (N d : ℕ) (w : ℕ → ℝ) :=
  changeCost N d w + (∑ χ : DirichletCharacter ℂ d, individual N χ.conductor) /
    (d.totient : ℝ)

theorem ap_individual (hc : N.Coprime d) (w : ℕ → ℝ) (s : Family N d)
    (hs : ∀ χ, (s χ).Euler) :
    |ap N d w - main N ∅ / d.totient| ≤ budget N d w := by
  have hp : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  apply (ap_error hc w).trans
  rw [div_le_iff₀ hp,budget,add_mul,div_mul_cancel₀ _ hp.ne',mul_comm (changeCost _ _ _)]
  have h0 : (d.totient : ℝ) * changeCost N d w =
      ∑ _χ : DirichletCharacter ℂ d, changeCost N d w := by
    rw [sum_const,card_univ,char_card,nsmul_eq_mul]
  rw [h0,← sum_add_distrib]
  refine sum_le_sum fun χ _ => ?_
  have ht := dist_triangle (transform N w χ) (Q N χ.primitiveCharacter) (centerTerm N χ.conductor)
  simp only [dist_eq_norm] at ht
  exact ht.trans (add_le_add (correction_le N w χ) ((s χ).bound_A (hs χ)))

theorem progression_individual (hc : N.Coprime d) (s : Family N d)
    (hs : ∀ χ, (s χ).Euler) :
    |progression N ∅ d - main N ∅ / d.totient| ≤ budget N d (primeSample N) := by
  rw [← ap_prime]
  exact ap_individual hc _ s hs

theorem plan_start {h c : ℝ} (hn : 0 < N) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (v : Bounds)
    (source : ∀ d : ℕ, 0 < d → d.Coprime N → d^2 < N →
      ∃ s : Family N d, ∀ χ, (s χ).Euler)
    (prices : ∀ d k : ℕ, 0 < d → d.Coprime N → d^2 < N → Fits N d k h c →
      (d.totient : ℝ) * budget N d (primeSample N) ≤ v.upper k * main N ∅ ∧
      (d.totient : ℝ) * budget N d (primeSample N) ≤ v.lower k * main N ∅) :
    Plan N h ∅ c v := by
  apply Plan.start _ _ hn hh hc
  intro d k hd hdn hs hf
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨s,he⟩ := source d hd hdn hs
  exact ⟨_,progression_individual hdn.symm s he,prices d k hd hdn hs hf⟩

end SpectralChen.Intervals.Rows.Quadratic
end
end

/- SpectralChen.Prime.GlobalWindowAverage -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic

open Finset DirichletCharacter
open scoped Classical

local instance weiRootsGlobalWindowAverage (m : ℕ) [NeZero m] : HasEnoughRootsOfUnity ℂ m :=
  complex_roots m
variable {N d n : ℕ} [NeZero d]

theorem primitive_mul_apply (χ ψ : DirichletCharacter ℂ d)
    (hx : n.Coprime χ.conductor) (hy : n.Coprime ψ.conductor) :
    (χ * ψ).primitiveCharacter n = χ.primitiveCharacter n * ψ.primitiveCharacter n := by
  have h := Nat.lcm_dvd χ.conductor_dvd_level ψ.conductor_dvd_level
  have hl : n.Coprime (Nat.lcm χ.conductor ψ.conductor) :=
    (hx.mul_right hy).of_dvd_right (Nat.lcm_dvd_mul _ _)
  have h₁ : changeLevel h (χ.primitiveCharacter.mul ψ.primitiveCharacter) = χ*ψ := by
    rw [DirichletCharacter.mul,MonoidHom.map_mul,← changeLevel_trans,← changeLevel_trans,
      changeLevel_primitiveCharacter,changeLevel_primitiveCharacter]
  have h₂ := primitiveCharacter_changeLevel_apply h
    (χ.primitiveCharacter.mul ψ.primitiveCharacter) (n:ℤ)
  rw [h₁, primitiveCharacter_apply_of_isCoprime _ (Nat.isCoprime_iff_coprime.mpr hl)] at h₂
  rw [DirichletCharacter.mul,MulChar.mul_apply,
    changeLevel_eq_cast_of_dvd' _ _ (Nat.isCoprime_iff_coprime.mpr hl),
    changeLevel_eq_cast_of_dvd' _ _ (Nat.isCoprime_iff_coprime.mpr hl)] at h₂
  simpa using h₂

omit [NeZero d] in
theorem primitive_zero_iff (χ : DirichletCharacter ℂ d) (n : ℕ) :
    χ.primitiveCharacter n = 0 ↔ ¬ n.Coprime χ.conductor := by
  rw [← Int.cast_natCast, apply_eq_zero_iff, Nat.isCoprime_iff_coprime]

theorem primitive_translate (χ ψ : DirichletCharacter ℂ d)
    (hx : χ.primitiveCharacter n ≠ 0) :
    (χ * ψ).primitiveCharacter n = χ.primitiveCharacter n * ψ.primitiveCharacter n := by
  have hx' : n.Coprime χ.conductor := by simpa [primitive_zero_iff] using hx
  by_cases hy : n.Coprime ψ.conductor
  · exact primitive_mul_apply χ ψ hx' hy
  · have hxy : ¬ n.Coprime (χ * ψ).conductor := by
      intro he
      have h0 : χ ∈ subgroupOfCoprimeConductor n := hx'
      have h1 : χ*ψ ∈ subgroupOfCoprimeConductor n := he
      have h2 := (subgroupOfCoprimeConductor (R := ℂ) (n := d) n).mul_mem
        ((subgroupOfCoprimeConductor (R := ℂ) (n := d) n).inv_mem h0) h1
      exact hy (by simpa using h2)
    rw [(primitive_zero_iff ψ n).mpr hy, (primitive_zero_iff _ n).mpr hxy, mul_zero]

theorem primitive_nonneg (d n : ℕ) [NeZero d] :
    0 ≤ ∑ χ : DirichletCharacter ℂ d, (χ.primitiveCharacter n).re := by
  by_cases hs : ∀ χ : DirichletCharacter ℂ d, χ.primitiveCharacter n = 0 ∨
      χ.primitiveCharacter n = 1
  · exact sum_nonneg fun χ _ => by rcases hs χ with h|h <;> simp [h]
  push Not at hs
  obtain ⟨ψ,hψ,h1⟩ := hs
  have he : (∑ χ : DirichletCharacter ℂ d, χ.primitiveCharacter n) = 0 := by
    refine eq_zero_of_mul_eq_self_left h1 ?_
    rw [mul_sum]
    simp_rw [← primitive_translate ψ _ hψ]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective ψ)
      (fun χ => (ψ*χ).primitiveCharacter n) (fun χ => χ.primitiveCharacter n) (fun _ => rfl)
  rw [← Complex.re_sum, he]
  simp

def logCoefficient (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / Real.exp (2.43*Real.log n)

def EulerSeries (s : Family N d) : Prop :=
  ∀ χ : DirichletCharacter ℂ d, HasSum (fun n : ℕ =>
    logCoefficient n * (χ.primitiveCharacter n).re) (-(s χ).D)

theorem EulerSeries.sum_nonpos {s : Family N d} (h : EulerSeries s) :
    (∑ χ : DirichletCharacter ℂ d, (s χ).D) ≤ 0 := by
  have hs := hasSum_sum (s := univ)
    (f := fun (χ : DirichletCharacter ℂ d) (n : ℕ) =>
      logCoefficient n * (χ.primitiveCharacter n).re)
    (a := fun χ => -(s χ).D) (fun χ _ => h χ)
  rw [sum_neg_distrib] at hs
  apply neg_nonneg.mp
  rw [← hs.tsum_eq]
  apply tsum_nonneg
  intro n
  rw [← mul_sum]
  exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.exp_pos _).le) (primitive_nonneg _ n)

omit [NeZero d] in
theorem arch_parity {f : ℕ} {χ : DirichletCharacter ℂ f} (s : Spectrum N f χ) :
    s.A ≤ -0.5635 - 0.1165*(χ (-1)).re := by
  rcases χ.even_or_odd with he | ho
  · have he' : χ (-1) = 1 := he
    apply s.parity.trans
    rw [ite_eq_left he,he']
    norm_num
  · have ho' : χ (-1) = -1 := ho
    apply s.parity.trans
    rw [ite_eq_right ho.not_even,ho']
    norm_num

omit [NeZero d] in
theorem primitive_neg (χ : DirichletCharacter ℂ d) :
    χ.primitiveCharacter (-1) = χ (-1) := by
  simpa using χ.primitiveCharacter_apply_of_isCoprime (a := -1) (Int.isCoprime_iff_nat_coprime.mpr (by simp))

omit [NeZero d] in
theorem neg_ne (hd : 2 < d) : (-1 : ZMod d) ≠ 1 := by
  intro he
  have he' : ((2 : ℕ) : ZMod d) = 0 := by
    rw [Nat.cast_ofNat,← one_add_one_eq_two]
    exact neg_eq_iff_add_eq_zero.mp he
  have h := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 d).mp he')
  omega

theorem sum_parity (hd : 2 < d) :
    (∑ χ : DirichletCharacter ℂ d, (χ.primitiveCharacter (-1)).re) = 0 := by
  simp_rw [primitive_neg]
  rw [← Complex.re_sum,sum_characters_eq_zero ℂ (neg_ne hd)]
  simp

theorem sum_delta (d : ℕ) [NeZero d] :
    (∑ χ : DirichletCharacter ℂ d, delta χ.conductor) = 1 := by
  simp only [delta, ← eq_one_iff_conductor_eq_one]
  simp

theorem Family.arch_sum (hd : 2 < d) (s : Family N d) :
    (∑ χ, (s χ).A) ≤ -0.5635 * d.totient := by
  have ha := sum_le_sum (s := univ) fun χ _ => arch_parity (s χ)
  rw [sum_sub_distrib, ← mul_sum, sum_parity hd, sum_const,card_univ,char_card,
    nsmul_eq_mul,mul_zero,sub_zero,mul_comm] at ha
  exact ha

section Average

variable {ι : Type} [Fintype ι] {f : ι → ℕ}
    {ξ : ∀ i, DirichletCharacter ℂ (f i)}

theorem average_bound (s : ∀ i, Spectrum N (f i) (ξ i)) (L : ℝ)
    (T : ι → ℂ)
    (hcount : 58 ≤ Fintype.card ι)
    (hlevel : ∀ i, Real.log (f i) ≤ L)
    (hA : (∑ i, (s i).A) ≤ -0.5635 * Fintype.card ι)
    (hD : (∑ i, (s i).D) ≤ 0.012 * Fintype.card ι)
    (hδ : (∑ i, delta (f i)) ≤ 1)
    (hchange : ∀ i, ‖T i - Q N (ξ i)‖ + residual N (f i) ≤ 0.001 * Real.sqrt N) :
    (∑ i, ‖T i - centerTerm N (f i)‖) ≤
      (Fintype.card ι : ℝ) * (Real.sqrt N * (eta * L - 0.27)) := by
  have hn : (58 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcount
  have h1 : ∀ i, 1.93 * (s i).leading ≤
      L/2 + (s i).A + (s i).D + delta (f i)*(1/2.43 + 1/1.43) := by
    intro i
    rw [Spectrum.leading,mul_div_cancel₀ _ (by norm_num : (1.93:ℝ) ≠ 0)]
    linarith only [hlevel i]
  have h2 := sum_le_sum (s := univ) (fun i _ => h1 i)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← sum_mul, sum_const,card_univ,nsmul_eq_mul] at h2
  have h3 : (∑ i, (s i).leading) ≤
      (Fintype.card ι : ℝ)*(eta*L - 0.271) := by
    unfold eta
    norm_num at h2 hA hD ⊢
    linarith only [h2,hA,hD,hδ,hn]
  have hp : ∀ i, ‖T i - centerTerm N (f i)‖ ≤
      0.001 * Real.sqrt N + Real.sqrt N * (s i).leading := by
    intro i
    have ht := dist_triangle (T i) (Q N (ξ i)) (centerTerm N (f i))
    simp only [dist_eq_norm] at ht
    linarith only [ht,(s i).direct,hchange i]
  apply (sum_le_sum (s := univ) (fun i _ => hp i)).trans
  rw [sum_add_distrib, sum_const,card_univ,nsmul_eq_mul, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (N:ℝ))]

end Average

theorem ap_average (hc : N.Coprime d) (hd : 2 < d) (hφ : 58 ≤ d.totient)
    (w : ℕ → ℝ) (s : Family N d) (hs : EulerSeries s)
    (hw : changeCost N d w + residual N d ≤ 0.001 * Real.sqrt N) :
    |ap N d w - main N ∅ / d.totient| ≤
      Real.sqrt N * (eta * Real.log d - 0.27) := by
  have hlog (χ : DirichletCharacter ℂ d) : Real.log χ.conductor ≤ Real.log d := by
    apply Real.log_le_log
    · exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
    · exact_mod_cast Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
  have ha := average_bound s (Real.log d) (transform (d := d) N w)
    (by rwa [char_card]) hlog (by rw [char_card]; exact s.arch_sum hd)
    (hs.sum_nonpos.trans (by positivity)) (sum_delta d).le (fun χ =>
      le_trans (add_le_add (correction_le N w χ)
        (add_le_add_right (div_le_div_of_nonneg_right
          (add_le_add_left (hlog χ) _) (Real.sqrt_nonneg _)) _)) hw)
  rw [char_card, mul_comm] at ha
  exact (ap_error hc w).trans ((div_le_iff₀
    (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d) : (0:ℝ) < d.totient)).mpr ha)

end SpectralChen.Intervals.Rows.Quadratic

end
end

/- SpectralChen.Samples.GlobalLocalTwist -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic.Local
open Finset DirichletCharacter
open scoped Classical
local instance weiRootsGlobalLocalTwist (m : ℕ) [NeZero m] : HasEnoughRootsOfUnity ℂ m :=
  complex_roots m

variable {p d N : ℕ} {w : ℕ → ℝ} {M ε : ℝ}

def tensor (ψ : DirichletCharacter ℂ p) (χ : DirichletCharacter ℂ d) :
    DirichletCharacter ℂ (p*d) :=
  changeLevel (dvd_mul_right p d) ψ * changeLevel (dvd_mul_left d p) χ

def Support (N d : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ n < N, w n ≠ 0 → n.Coprime d

def Band (N d : ℕ) (w : ℕ → ℝ) (M ε : ℝ) : Prop :=
  ∀ χ : DirichletCharacter ℂ d, ‖transform N w χ - (if χ = 1 then (M:ℂ) else 0)‖ ≤ ε

def off (N p : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ := if p ∣ N-n then 0 else w n

theorem tensor_ne_one [NeZero p] [NeZero d] (hc : p.Coprime d)
    {ψ : DirichletCharacter ℂ p} (hp : ψ ≠ 1) (χ : DirichletCharacter ℂ d) :
    tensor ψ χ ≠ 1 := by
  intro h
  have he := eq_inv_of_mul_eq_one_left h
  change changeLevel (dvd_mul_right p d) ψ = (changeLevel (dvd_mul_left d p) χ)⁻¹ at he
  rw [← map_inv] at he
  have hφ := congrArg DirichletCharacter.conductor he
  rw [conductor_changeLevel,conductor_changeLevel] at hφ
  have hd : ψ.conductor ∣ d := hφ.symm ▸ χ⁻¹.conductor_dvd_level
  have h1 := Nat.dvd_gcd ψ.conductor_dvd_level hd
  rw [hc.gcd_eq_one] at h1
  exact hp (eq_one_iff_conductor_eq_one.mpr (Nat.dvd_one.mp h1))

theorem lift_value (χ : DirichletCharacter ℂ d) {m n : ℕ}
    (h : d ∣ m) (hn : n.Coprime m) : changeLevel h χ n = χ n := by
  simpa using changeLevel_eq_cast_of_dvd' χ h (Nat.isCoprime_iff_coprime.mpr hn)

theorem transform_tensor (hw : Support N (p*d) w)
    (ψ : DirichletCharacter ℂ p) (χ : DirichletCharacter ℂ d) :
    transform N w (tensor ψ χ) =
      ∑ n ∈ range N, ((w n:ℂ) * χ n) * ψ n := by
  refine sum_congr rfl fun n hn => ?_
  by_cases he : w n = 0
  · simp [he]
  have hu := hw n (mem_range.mp hn) he
  rw [tensor,MulChar.mul_apply,lift_value ψ _ hu,lift_value χ _ hu]
  ring

theorem transform_lift (hw : Support N (p*d) w)
    (χ : DirichletCharacter ℂ d) :
    transform N w (tensor (1 : DirichletCharacter ℂ p) χ) = transform N w χ := by
  unfold tensor
  rw [map_one,one_mul]
  apply sum_congr rfl
  intro n hn
  by_cases he : w n = 0
  · simp [he]
  rw [lift_value χ _ (hw n (mem_range.mp hn) he)]

theorem Band.restrict [NeZero p] [NeZero d] (h : Band N (p*d) w M ε)
    (hw : Support N (p*d) w) : Band N d w M ε := by
  intro χ
  have hχ := h (tensor (1:DirichletCharacter ℂ p) χ)
  rw [transform_lift hw, tensor,map_one,one_mul,changeLevel_eq_one_iff] at hχ
  exact hχ

theorem hit_transform [NeZero p] (hw : Support N (p*d) w) (hN : N.Coprime p)
    (χ : DirichletCharacter ℂ d) :
    ∑ ψ : DirichletCharacter ℂ p, ψ (N : ZMod p)⁻¹ * transform N w (tensor ψ χ) =
      (p.totient:ℂ) * (transform N w χ - transform N (off N p w) χ) := by
  have hu := (ZMod.isUnit_iff_coprime N p).mpr hN
  simp only [transform_tensor hw, mul_sum]
  rw [sum_comm]
  unfold transform
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro n hn
  simp_rw [mul_left_comm _ ((w n:ℂ) * χ n)]
  rw [← mul_sum, sum_char_inv_mul_char_eq ℂ hu]
  have hz : (N : ZMod p) = n ↔ p ∣ N-n := by
    rw [eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' (mem_range.mp hn).le]
  by_cases hd : p ∣ N-n <;> simp [hz,off,hd,mul_comm]

theorem constant_mode [NeZero p] (hw : Support N (p*d) w) (hN : N.Coprime p)
    (χ : DirichletCharacter ℂ d) :
    (1 : DirichletCharacter ℂ p) (N : ZMod p)⁻¹ * transform N w (tensor
      (1 : DirichletCharacter ℂ p) χ) = transform N w χ := by
  have hu := (ZMod.isUnit_iff_coprime N p).mpr hN
  have hi : IsUnit (N : ZMod p)⁻¹ := by
    have h : IsUnit ((N:ℤ) : ZMod p) := by simpa using hu
    simpa using ZMod.isUnit_inv h
  rw [MulChar.one_apply hi,one_mul,transform_lift hw]

def other (N : ℕ) (w : ℕ → ℝ) (p : ℕ) [NeZero p] (χ : DirichletCharacter ℂ d) :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1,
    ψ (N : ZMod p)⁻¹ * transform N w (tensor ψ χ)

theorem modes [NeZero p] (hw : Support N (p*d) w) (hN : N.Coprime p)
    (χ : DirichletCharacter ℂ d) :
    other N w p χ + transform N w χ =
      (p.totient:ℂ) * (transform N w χ - transform N (off N p w) χ) := by
  rw [← hit_transform hw hN]
  exact (congrArg (other N w p χ + ·) (constant_mode hw hN χ).symm).trans
    (sum_erase_add _ _ (mem_univ _))

theorem Band.nonprincipal [NeZero p] [NeZero d] (h : Band N (p*d) w M ε)
    (hc : p.Coprime d) (χ : DirichletCharacter ℂ d) :
    ‖other N w p χ‖ ≤ ((p.totient:ℝ)-1)*ε := by
  let S := (univ : Finset (DirichletCharacter ℂ p)).erase 1
  have hp : 0 < p.totient := Nat.totient_pos.mpr (NeZero.pos _)
  have hcard : (S.card:ℝ) = (p.totient:ℝ)-1 := by
    unfold S
    rw [card_erase_of_mem (mem_univ _),card_univ,char_card,Nat.cast_sub hp,Nat.cast_one]
  rw [← hcard,← nsmul_eq_mul,← sum_const]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro ψ hψ
  have hb := h (tensor ψ χ)
  rw [ite_eq_right (tensor_ne_one hc (mem_erase.mp hψ).1 χ), sub_zero] at hb
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans hb

end SpectralChen.Intervals.Rows.Quadratic.Local
end
end

/- SpectralChen.Prime.GlobalWindowDeletion -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic

open Finset ArithmeticFunction
open scoped Classical

variable {N n d : ℕ}

theorem kernel_bounds (hn : n < N) : 0 ≤ kernel N n ∧ kernel N n ≤ 1/4 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hsmall : (n:ℝ)/N ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hn.le)
  unfold kernel
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hsmall),
    by nlinarith only [sq_nonneg ((n : ℝ)/N-1/2)]⟩

theorem von_nonneg (hn : n < N) : 0 ≤ vonWeight N n :=
  mul_nonneg vonMangoldt_nonneg (kernel_bounds hn).1

theorem von_prime (hp : n.Prime) :
    vonWeight N n = weight .quadratic N n := by
  rw [vonWeight,vonMangoldt_apply_prime hp,kernel,weight,mul_assoc]

theorem prime_le (N d : ℕ) : progression N ∅ d ≤ ap N d (vonWeight N) := by
  rw [← ap_prime,ap,ap]
  refine sum_le_sum fun n hn => ?_
  by_cases hd : d ∣ N-n
  · rw [ite_eq_left hd,ite_eq_left hd,primeSample]
    split
    · rename_i ht
      exact (von_prime (mem_rows.mp (mem_filter.mp ht).1).2.1).ge
    · exact von_nonneg (mem_range.mp hn)
  · simp [hd]

def exponentLimit (N : ℕ) := ⌊2*Real.log N⌋₊

theorem chain_divisor (hd : 0 < d) (hn : n < N) (hb : ¬ n.Coprime d)
    (hp : IsPrimePow n) : n ∈ (d^exponentLimit N).divisors := by
  obtain ⟨p,k,hprime,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hp
  have hpd : p ∣ d := by
    by_contra h
    exact hb ((hprime.coprime_iff_not_dvd.mpr h).pow_left k)
  have hL : (1:ℝ)/2 ≤ Real.log p := by
    have hm := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (by exact_mod_cast hprime.two_le : (2:ℝ) ≤ p)
    linarith only [hm,Real.log_two_gt_d9]
  have hN := Real.log_le_log (by exact_mod_cast pow_pos hprime.pos k : (0:ℝ) < (↑(p^k : ℕ) : ℝ))
    (by exact_mod_cast hn.le : (↑(p^k : ℕ) : ℝ) ≤ N)
  rw [Nat.cast_pow,Real.log_pow] at hN
  have hlim : k ≤ exponentLimit N := Nat.le_floor (by
    linarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg k),hN])
  exact Nat.mem_divisors.mpr ⟨dvd_trans (pow_dvd_pow_of_dvd hpd k) (pow_dvd_pow d hlim),
    pow_ne_zero _ hd.ne'⟩

theorem modulus_cost (hd : 0 < d) (N : ℕ) :
    changeCost N d (vonWeight N) ≤ (Real.log N * Real.log d)/2 := by
  let s := (range N).filter (fun n => ¬ n.Coprime d ∧ IsPrimePow n)
  have hs : s ⊆ (d^exponentLimit N).divisors := by
    intro n h
    obtain ⟨hn,hb,hp⟩ := mem_filter.mp h
    exact chain_divisor hd (mem_range.mp hn) hb hp
  calc
    _ ≤ ∑ n ∈ s, Λ n * (1/4) := by
      unfold changeCost s
      rw [sum_filter]
      refine sum_le_sum fun n hn => ?_
      rw [sub_self,abs_zero,zero_add,abs_of_nonneg (von_nonneg (mem_range.mp hn))]
      by_cases hc : n.Coprime d
      · rw [ite_eq_left hc,ite_eq_right (fun h => h.1 hc)]
      · by_cases hp : IsPrimePow n
        · simp only [hc,hp,not_false_eq_true,true_and,ite_false,ite_true,vonWeight]
          exact mul_le_mul_of_nonneg_left (kernel_bounds (mem_range.mp hn)).2 vonMangoldt_nonneg
        · simp [hp,hc,vonWeight,vonMangoldt_eq_zero_iff.mpr hp]
    _ ≤ ∑ n ∈ (d^exponentLimit N).divisors, Λ n * (1/4) :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => mul_nonneg vonMangoldt_nonneg (by norm_num)
    _ = ((exponentLimit N:ℝ) * Real.log d) * (1/4) := by
      rw [← sum_mul, vonMangoldt_sum,Nat.cast_pow,Real.log_pow]
    _ ≤ _ := by
      have he : (exponentLimit N : ℝ) ≤ 2*Real.log N :=
        Nat.floor_le (mul_nonneg (by norm_num) (Real.log_natCast_nonneg N))
      linarith only [mul_le_mul_of_nonneg_right he (Real.log_natCast_nonneg d)]

end SpectralChen.Intervals.Rows.Quadratic

end
end

/- SpectralChen.Prime.GlobalStarChain -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic
open Finset ArithmeticFunction
open scoped Classical

variable {N n p f : ℕ}

def starWeight (N : ℕ) (E : Finset ℕ) (n : ℕ) : ℝ :=
  if n.minFac ∈ E then 0 else vonWeight N n

def starQ (N : ℕ) (E : Finset ℕ) (χ : DirichletCharacter ℂ f) : ℂ :=
  ∑ n ∈ range N, (starWeight N E n : ℂ) * χ n

theorem starWeight_pow (N : ℕ) (E : Finset ℕ) (hp : p.Prime)
    {k : ℕ} (hk : k ≠ 0) :
    starWeight N E (p^k) = if p ∈ E then 0 else vonWeight N (p^k) := by
  rw [starWeight, Nat.pow_minFac hk, hp.minFac_eq]

def chainMass (N p : ℕ) : ℝ :=
  ∑ n ∈ range N, if n.minFac = p then vonWeight N n else 0

private theorem chain_cover (hN : 0 < N) (hp : p.Prime) :
    chainMass N p ≤ ∑ n ∈ (p ^ Nat.log p N).divisors, vonWeight N n := by
  let s := (range N).filter fun n => n.minFac = p ∧ IsPrimePow n
  have hpow := Nat.pow_log_le_self p hN.ne'
  have hs : s ⊆ (p ^ Nat.log p N).divisors := by
    intro n hn
    obtain ⟨hr, hm, hpp⟩ := mem_filter.mp hn
    have he := hpp.minFac_pow_factorization_eq
    rw [hm] at he
    have he' : p ^ n.factorization p ≤ N := he.le.trans (mem_range.mp hr).le
    exact Nat.mem_divisors.mpr ⟨he ▸ (pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt he')),
      pow_ne_zero _ hp.ne_zero⟩
  calc
    _ = ∑ n ∈ s, vonWeight N n := by
      unfold chainMass s
      rw [sum_filter]
      refine sum_congr rfl (fun n _ => ?_)
      by_cases h : IsPrimePow n
      · simp [h]
      · simp [h, vonWeight, vonMangoldt_eq_zero_iff.mpr h]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg hs (fun n hn _ => ?_)
      have hn' := (Nat.le_of_dvd (pow_pos hp.pos _) (Nat.mem_divisors.mp hn).1).trans hpow
      rcases hn'.eq_or_lt with rfl | h
      · simp [vonWeight, kernel, div_self (show (n:ℝ) ≠ 0 by positivity)]
      · exact von_nonneg h

private theorem kernel_cap (N n : ℕ) : kernel N n ≤ 1/4 := by
  unfold kernel
  nlinarith only [sq_nonneg ((n:ℝ)/N-1/2)]

theorem chainMass_log (hN : 0 < N) (hp : p.Prime) :
    chainMass N p ≤ Real.log N / 4 := by
  have hpow := Nat.pow_log_le_self p hN.ne'
  calc
    _ ≤ _ := chain_cover hN hp
    _ ≤ ∑ n ∈ (p ^ Nat.log p N).divisors, Λ n * (1/4) := sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (kernel_cap N n) vonMangoldt_nonneg
    _ ≤ _ := by
      rw [← sum_mul, vonMangoldt_sum]
      have hlog := Real.log_le_log (by exact_mod_cast pow_pos hp.pos (Nat.log p N) :
        (0:ℝ) < (↑(p^Nat.log p N : ℕ) : ℝ)) (by exact_mod_cast hpow :
          (↑(p^Nat.log p N : ℕ) : ℝ) ≤ N)
      linarith only [hlog]

private theorem power_cap (k : ℕ) (hp : p.Prime) :
    Λ (p^k) ≤ Real.log p := by
  by_cases hk : k = 0
  · rw [hk, pow_zero, vonMangoldt_apply_one]
    exact Real.log_natCast_nonneg _
  · rw [vonMangoldt_apply_pow hk, vonMangoldt_apply_prime hp]

theorem chainMass_geometric (hN : 0 < N) (hp : p.Prime) :
    chainMass N p ≤ Real.log p * (1/4 + 1/((p:ℝ)-1)) := by
  let m := Nat.log p N
  have hpow : (p:ℝ)^m ≤ N := by exact_mod_cast Nat.pow_log_le_self p hN.ne'
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hpr : (0:ℝ) < p-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hg : (∑ k ∈ range m, (p:ℝ)^k)/N ≤ 1/((p:ℝ)-1) := by
    rw [div_le_div_iff₀ hn hpr, geom_sum_mul]
    linarith only [hpow]
  have hprev : (∑ k ∈ range m, vonWeight N (p^k)) ≤ Real.log p * (1/((p:ℝ)-1)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (Real.log_natCast_nonneg p))
    rw [div_eq_mul_inv, sum_mul, mul_sum]
    refine sum_le_sum (fun k _ => ?_)
    rw [← div_eq_mul_inv]
    have hk : kernel N (p^k) ≤ (p:ℝ)^k / N := by
      rw [kernel, Nat.cast_pow]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
    exact (mul_le_mul_of_nonneg_left hk vonMangoldt_nonneg).trans
      (mul_le_mul_of_nonneg_right (power_cap k hp) (by positivity))
  have hlast : vonWeight N (p^m) ≤ Real.log p * (1/4) :=
    (mul_le_mul_of_nonneg_left (kernel_cap N (p^m)) vonMangoldt_nonneg).trans
      (mul_le_mul_of_nonneg_right (power_cap m hp) (by norm_num))
  apply le_trans (chain_cover hN hp)
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ, mul_add, add_comm]
  exact add_le_add hlast hprev

theorem starQ_cost (N : ℕ) (E : Finset ℕ) (χ : DirichletCharacter ℂ f) :
    ‖starQ N E χ - Q N χ‖ ≤ ∑ p ∈ E, chainMass N p := by
  unfold starQ Q chainMass
  rw [← sum_sub_distrib, sum_comm (s := E)]
  apply le_trans (norm_sum_le _ _)
  refine sum_le_sum fun n hn => ?_
  rw [sum_ite_eq, starWeight]
  by_cases h : n.minFac ∈ E
  · rw [ite_eq_left h, ite_eq_left h, Complex.ofReal_zero, zero_mul, zero_sub, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (von_nonneg (mem_range.mp hn))]
    exact mul_le_of_le_one_right (von_nonneg (mem_range.mp hn)) (χ.norm_le_one _)
  · simp [h]

theorem starQ_log (hN : 0 < N) {E : Finset ℕ} (hE : ∀ p ∈ E, Nat.Prime p)
    (χ : DirichletCharacter ℂ f) :
    ‖starQ N E χ - Q N χ‖ ≤ E.card * Real.log N / 4 := by
  refine (starQ_cost N E χ).trans ?_
  have h := sum_le_sum (s := E) fun p hp => chainMass_log hN (hE p hp)
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc] at h
  exact h

theorem starQ_geometric (hN : 0 < N) {E : Finset ℕ} (hE : ∀ p ∈ E, Nat.Prime p)
    (χ : DirichletCharacter ℂ f) :
    ‖starQ N E χ - Q N χ‖ ≤ ∑ p ∈ E, Real.log p * (1/4 + 1/((p:ℝ)-1)) :=
  (starQ_cost N E χ).trans (sum_le_sum fun p hp => chainMass_geometric hN (hE p hp))

end SpectralChen.Intervals.Rows.Quadratic
end
end

/- SpectralChen.Prime.GlobalStarBudget -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic
open Finset Real

variable {N q p f : ℕ} {z : ℝ}

def starPrimes (N : ℕ) (z : ℝ) (q : ℕ) : Finset ℕ :=
  ((range (⌊z⌋₊ + 1)).filter Nat.Prime ∪ N.primeFactors) ∪
    ({q} : Finset ℕ).filter Nat.Prime

theorem mem_starPrimes (hn : 0 < N) :
    p ∈ starPrimes N z q ↔ Nat.Prime p ∧ ((p:ℝ) ≤ z ∨ p ∣ N ∨ p = q) := by
  have hiff (hp : Nat.Prime p) : p < ⌊z⌋₊ + 1 ↔ (p:ℝ) ≤ z := by
    rw [Nat.lt_succ_iff]
    constructor
    · intro h
      have hz : 0 ≤ z := by
        by_contra! hz
        rw [Nat.floor_of_nonpos hz.le] at h
        exact hp.pos.not_ge h
      exact (Nat.cast_le.mpr h).trans (Nat.floor_le hz)
    · exact Nat.le_floor
  simp only [starPrimes, mem_union, mem_filter, mem_range, Nat.mem_primeFactors,
    hn.ne', ne_eq, not_false_eq_true, and_true, mem_singleton]
  by_cases hp : Nat.Prime p
  · rw [hiff hp]
    tauto
  · simp [hp]

theorem prime_divisor_count (hn : 0 < N) :
    (N.primeFactors.card : ℝ) ≤ 2*log N := by
  have hprod : (2:ℕ)^N.primeFactors.card ≤ N := calc
    _ = ∏ _p ∈ N.primeFactors, (2:ℕ) := by rw [prod_const]
    _ ≤ ∏ p ∈ N.primeFactors, p := by
      exact prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ N := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)
  have h := log_le_log (by positivity : (0:ℝ) < 2^N.primeFactors.card)
    (by exact_mod_cast hprod : (2:ℝ)^N.primeFactors.card ≤ N)
  rw [log_pow] at h
  linarith only [h, mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by
    linarith only [log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) N.primeFactors.card)]

theorem starPrimes_card (N : ℕ) (z : ℝ) (q : ℕ) :
    (starPrimes N z q).card ≤ ⌊z⌋₊ + N.primeFactors.card + 1 := by
  have h : ((range (⌊z⌋₊ + 1)).filter Nat.Prime).card ≤ ⌊z⌋₊ := by
    have hs : (range (⌊z⌋₊ + 1)).filter Nat.Prime ⊂ range (⌊z⌋₊ + 1) := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      exact Nat.not_prime_zero (mem_filter.mp (h (mem_range.mpr (Nat.succ_pos _)))).2
    simpa using card_lt_card hs
  have h' : (({q} : Finset ℕ).filter Nat.Prime).card ≤ 1 := by
    simpa using card_filter_le ({q} : Finset ℕ) Nat.Prime
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_right h _)) h')

private lemma exp_margin {L : ℝ} (hL : 42 ≤ L) :
    134 * exp (L/5) ≤ 0.001 * exp (L/2) := by
  have h : (134000:ℝ) ≤ exp (3*L/10) := calc
    _ ≤ (2.7:ℝ)^12 := by norm_num
    _ ≤ (exp 1)^12 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp (↑(12:ℕ) * 1) := (exp_nat_mul 1 12).symm
    _ ≤ exp (3*L/10) := exp_le_exp.mpr (by norm_num; linarith)
  rw [show L/2 = 3*L/10 + L/5 by ring, exp_add]
  linarith only [mul_le_mul_of_nonneg_right h (exp_pos (L/5)).le]

private lemma cost_arithmetic {L a b r : ℝ} (hL : 42 ≤ L)
    (ha : a ≤ exp (L/10) + 2*L + 1) (hb : 0 ≤ b) (hb' : b ≤ L/2) (hr : r ≤ 1) :
    a * L / 4 + (1/2 + (b+70) * r) ≤ 0.001 * exp (L/2) := by
  let x := exp (L/10)
  have hx : 1 ≤ x := one_le_exp_iff.mpr (by linarith)
  have hl : L ≤ 10*x := by
    unfold x
    linarith only [add_one_le_exp (L/10)]
  have ha' : a ≤ 23*x := by
    change a ≤ x + 2*L + 1 at ha
    linarith only [ha,hx,hl]
  have hxl : x ≤ x*x := by nlinarith only [hx]
  apply le_trans _ (exp_margin hL)
  rw [show L/5 = L/10+L/10 by ring, exp_add]
  change _ ≤ 134 * (x*x)
  have hc : a * L ≤ 23*x * (10*x) := mul_le_mul ha' hl (by linarith) (by linarith)
  have hd : (b+70) * r ≤ (b+70) * 1 := mul_le_mul_of_nonneg_left hr (by linarith)
  linarith only [hc, hd, hb', hl, hx, hxl]

theorem star_cost_budget [NeZero f] (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10))
    (q : ℕ) (hf : (f:ℝ) ≤ √N) :
    (starPrimes N z q).card * log N / 4 +
      (1/2 + (log f+70) * (N:ℝ)^(-(1/4:ℝ))) ≤ 0.001 * √N := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, log_zero] at hL
    norm_num at hL
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hf' := log_le_log (by exact_mod_cast NeZero.pos f : (0:ℝ) < f) hf
  rw [log_sqrt hn'.le] at hf'
  have hcard : ((starPrimes N z q).card : ℝ) ≤ (⌊z⌋₊:ℝ) + N.primeFactors.card + 1 :=
    by exact_mod_cast starPrimes_card N z q
  have hflo : (⌊z⌋₊:ℝ) ≤ exp (log N/10) :=
    (Nat.cast_le.mpr (Nat.floor_mono hz)).trans (Nat.floor_le (exp_pos _).le)
  have hsq : √(N:ℝ) = exp (log N / 2) := by
    rw [← log_sqrt hn'.le, exp_log (sqrt_pos.2 hn')]
  rw [hsq]
  apply cost_arithmetic hL (by linarith only [hcard,hflo,prime_divisor_count hn])
    (log_natCast_nonneg f) hf'
  rw [rpow_def_of_pos hn']
  exact exp_le_one_iff.mpr (by linarith only [hL])

theorem star_budget [NeZero f] (hL : 42 ≤ log N) (hz : z ≤ exp (log N/10))
    (q : ℕ) (hf : (f:ℝ) ≤ √N) (χ : DirichletCharacter ℂ f) {A : ℝ}
    (h : ‖Q N χ - centerTerm N f‖ ≤ √N * A + (1/2 + (log f+70) * (N:ℝ)^(-(1/4:ℝ)))) :
    ‖starQ N (starPrimes N z q) χ - centerTerm N f‖ ≤ √N * (A + 0.001) := by
  have hn : 0 < N := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, log_zero] at hL
    norm_num at hL
  have he : ∀ p ∈ starPrimes N z q, Nat.Prime p :=
    fun _ hp => ((mem_starPrimes hn).mp hp).1
  rw [← sub_add_sub_cancel _ (Q N χ) (centerTerm N f)]
  apply le_trans (norm_add_le _ _)
  linarith only [h, star_cost_budget hL hz q hf, starQ_log hn he χ]

end SpectralChen.Intervals.Rows.Quadratic
end
end

/- SpectralChen.Prime.GlobalStarSample -/
section
noncomputable section
namespace SpectralChen.Intervals.Rows.Quadratic
open Finset
open scoped Classical

def rough (z : ℝ) (m : ℕ) : Prop := ∀ p ∈ m.primeFactors, z < (p : ℝ)

def starred (N : ℕ) (z : ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ range N, if q ∣ N-n ∧ rough z (N-n)
    then starWeight N (starPrimes N z q) n else 0

end SpectralChen.Intervals.Rows.Quadratic
end
end
